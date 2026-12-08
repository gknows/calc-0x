/*
 * 计算器0x —— uTools 插件，list 模板形态
 *
 * 形态：只有 plugin.json + preload.js，没有 main（HTML），
 * 由 uTools 的「list 模板」渲染搜索结果 —— 在搜索框里输入算式即可直接看到答案，回车复制。
 * 计算内核为自写实现：
 *   - 不使用 eval()，改为词法分析 + 递归下降解析器（更安全、能给出友好报错）
 *   - 不篡改 Number.prototype.toFixed 等内建原型
 *   - 支持 ^ 幂、**、函数 sqrt/sin/log...、π/e、0x/0b/0o 进制、阶乘、千分位输入
 *   - 结果附带千分位与十/十六/二/八进制，并记录最近 30 条历史（utools.db）
 */
(function () {
  'use strict'

  var UT = (typeof utools !== 'undefined' && utools) ? utools : window.utools

  /* ------------------------------------------------------------------ *
   * 1. 常量与函数表
   * ------------------------------------------------------------------ */
  var CONSTS = {
    pi: Math.PI,
    'π': Math.PI,
    tau: Math.PI * 2,
    e: Math.E
  }

  var FUNCS = {
    sqrt: [1, Math.sqrt],
    cbrt: [1, Math.cbrt],
    abs: [1, Math.abs],
    sign: [1, Math.sign],
    floor: [1, Math.floor],
    ceil: [1, Math.ceil],
    round: [1, Math.round],
    trunc: [1, Math.trunc],
    sin: [1, Math.sin],
    cos: [1, Math.cos],
    tan: [1, Math.tan],
    asin: [1, Math.asin],
    acos: [1, Math.acos],
    atan: [1, Math.atan],
    sinh: [1, Math.sinh],
    cosh: [1, Math.cosh],
    tanh: [1, Math.tanh],
    ln: [1, Math.log],
    log: [1, Math.log10],
    log10: [1, Math.log10],
    log2: [1, Math.log2],
    exp: [1, Math.exp],
    deg: [1, function (r) { return r * 180 / Math.PI }],
    rad: [1, function (d) { return d * Math.PI / 180 }],
    pow: [2, Math.pow],
    mod: [2, function (a, b) { return a % b }],
    max: [2, Math.max],
    min: [2, Math.min]
  }

  /* ------------------------------------------------------------------ *
   * 2. 预处理
   * ------------------------------------------------------------------ */
  function normalize(src) {
    var s = String(src)

    s = s.replace(/[×✕✖＊]/g, '*')
    s = s.replace(/[÷／]/g, '/')
    s = s.replace(/[—–－]/g, '-')
    s = s.replace(/[＋]/g, '+')
    s = s.replace(/[％]/g, '%')
    s = s.replace(/[＾]/g, '^')
    s = s.replace(/[（]/g, '(').replace(/[）]/g, ')')
    s = s.replace(/[，]/g, ',')
    s = s.replace(/[．]/g, '.')
    // 全角数字 -> 半角数字
    s = s.replace(/[０-９]/g, function (c) {
      return String.fromCharCode(c.charCodeAt(0) - 0xFEE0)
    })
    // 千分位：1,234,567 -> 1234567（只处理独立的、正好三位的数字片段）
    s = s.replace(/(^|[^\w.])(\d{1,3}(?:,\d{3})+)(?![\d.])/g, function (m, pre, num) {
      return pre + num.replace(/,/g, '')
    })
    // ** 当成幂
    s = s.replace(/\*\*/g, '^')
    return s
  }

  /* ------------------------------------------------------------------ *
   * 3. 词法分析
   * ------------------------------------------------------------------ */
  function tokenize(src) {
    var s = normalize(src)
    var tokens = []
    var i = 0

    while (i < s.length) {
      var c = s[i]

      if (/\s/.test(c)) { i++; continue }

      // 进制字面量：0x1F / 0b1010 / 0o17
      if (c === '0' && /[xXbBoO]/.test(s[i + 1] || '')) {
        var bm = /^0[xX][0-9a-fA-F]+|^0[bB][01]+|^0[oO][0-7]+/.exec(s.slice(i))
        if (!bm) throw new Error('进制数字格式错误')
        var lit = bm[0]
        var base = /^0[xX]/.test(lit) ? 16 : (/^0[bB]/.test(lit) ? 2 : 8)
        tokens.push({ t: 'num', v: parseInt(lit.slice(2), base) })
        i += lit.length
        continue
      }

      // 十进制数字
      if (/[0-9.]/.test(c)) {
        var nm = /^(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?/.exec(s.slice(i))
        if (!nm) throw new Error('数字格式错误')
        if (s[i + nm[0].length] === '.') throw new Error('数字格式错误')
        tokens.push({ t: 'num', v: parseFloat(nm[0]) })
        i += nm[0].length
        continue
      }

      // 标识符 / 常量 / 函数名
      if (/[a-zA-Z_π]/.test(c)) {
        var im = /^[a-zA-Z_][a-zA-Z0-9_]*|^π/.exec(s.slice(i))
        tokens.push({ t: 'id', v: im[0] })
        i += im[0].length
        continue
      }

      if ('+-*/%^(),!'.indexOf(c) >= 0) {
        tokens.push({ t: c })
        i++
        continue
      }

      throw new Error('无法识别的字符「' + c + '」')
    }

    return tokens
  }

  /* ------------------------------------------------------------------ *
   * 4. 语法分析 + 求值（递归下降）
   *    优先级：!  >  ^  >  一元 +/-  >  * / %  >  + -
   * ------------------------------------------------------------------ */
  function factorial(n) {
    if (n < 0 || Math.floor(n) !== n) throw new Error('阶乘只支持非负整数')
    if (n > 170) throw new Error('阶乘超出范围')
    var r = 1
    for (var k = 2; k <= n; k++) r *= k
    return r
  }

  function parse(tokens) {
    var p = 0

    function peek() { return tokens[p] }

    function eat(t) {
      if (tokens[p] && tokens[p].t === t) { p++; return true }
      return false
    }

    function expression() {
      var v = term()
      for (;;) {
        var tk = peek()
        if (!tk || (tk.t !== '+' && tk.t !== '-')) break
        p++
        var r = term()
        v = tk.t === '+' ? v + r : v - r
      }
      return v
    }

    function term() {
      var v = unary()
      for (;;) {
        var tk = peek()
        if (!tk) break
        if (tk.t === '*' || tk.t === '/' || tk.t === '%') {
          p++
          var r = unary()
          if (tk.t === '*') v *= r
          else if (tk.t === '/') v /= r
          else v %= r
        } else if (tk.t === 'num' || tk.t === 'id' || tk.t === '(') {
          // 隐式乘法：2(3+4) / 2pi / 3sqrt(4)
          v *= unary()
        } else {
          break
        }
      }
      return v
    }

    function unary() {
      var tk = peek()
      if (tk && (tk.t === '+' || tk.t === '-')) {
        p++
        var v = unary()
        return tk.t === '-' ? -v : v
      }
      return power()
    }

    function power() {
      var base = postfix()
      if (peek() && peek().t === '^') {
        p++
        var exp = unary() // 允许 2^-3，且右结合
        return Math.pow(base, exp)
      }
      return base
    }

    function postfix() {
      var v = primary()
      while (peek() && peek().t === '!') {
        p++
        v = factorial(v)
      }
      return v
    }

    function primary() {
      var tk = tokens[p]
      if (!tk) throw new Error('算式不完整')

      if (tk.t === 'num') { p++; return tk.v }

      if (tk.t === '(') {
        p++
        var v = expression()
        if (!eat(')')) throw new Error('括号不匹配')
        return v
      }

      if (tk.t === 'id') {
        p++
        var name = tk.v.toLowerCase()
        if (peek() && peek().t === '(') {
          p++
          var args = []
          if (peek() && peek().t !== ')') {
            args.push(expression())
            while (eat(',')) args.push(expression())
          }
          if (!eat(')')) throw new Error('括号不匹配')
          var fn = FUNCS[name]
          if (!fn) throw new Error('未知函数「' + tk.v + '」')
          if (fn[0] !== args.length) throw new Error(tk.v + ' 需要 ' + fn[0] + ' 个参数')
          return fn[1].apply(null, args)
        }
        if (Object.prototype.hasOwnProperty.call(CONSTS, name)) return CONSTS[name]
        throw new Error('未知标识「' + tk.v + '」')
      }

      throw new Error('算式不完整')
    }

    var result = expression()
    if (p < tokens.length) throw new Error('有多余的内容')
    return result
  }

  function calc(input) {
    var text = String(input == null ? '' : input).trim()
    if (!text) throw new Error('请输入算式')
    var v = parse(tokenize(text))
    if (typeof v !== 'number' || v !== v) throw new Error('结果不是一个数')
    if (!isFinite(v)) throw new Error('结果超出范围（除以 0？）')
    return v
  }

  /* ------------------------------------------------------------------ *
   * 5. 格式化
   * ------------------------------------------------------------------ */
  function formatNumber(v) {
    if (Object.is(v, -0)) v = 0
    if (Number.isInteger(v) && Math.abs(v) < 1e21) return String(v)
    // 抹掉 0.1+0.2 这类二进制浮点噪声
    return String(Number(v.toPrecision(12)))
  }

  function withThousands(s) {
    var m = /^(-?)(\d+)(\.\d+)?(e[+-]?\d+)?$/i.exec(s)
    if (!m) return s
    return m[1] + m[2].replace(/\B(?=(\d{3})+(?!\d))/g, ',') + (m[3] || '') + (m[4] || '')
  }

  function basesOf(v) {
    if (!Number.isInteger(v) || Math.abs(v) > Number.MAX_SAFE_INTEGER) return null
    var n = Math.abs(v)
    var sign = v < 0 ? '-' : ''
    // 二进制按 4 位补齐：5 -> 0101，255 -> 11111111
    var bits = n.toString(2)
    var pad = (4 - (bits.length % 4)) % 4
    bits = new Array(pad + 1).join('0') + bits
    return {
      hex: sign + '0x' + n.toString(16).toUpperCase(),
      oct: sign + '0o' + n.toString(8),
      bin: sign + '0b' + bits
    }
  }

  /* ------------------------------------------------------------------ *
   * 6. 历史记录（best-effort，失败不影响计算）
   * ------------------------------------------------------------------ */
  var HISTORY_ID = 'calc0x-history'
  var LEGACY_ID = 'calcplus-history' // 旧名时期的历史，读到就迁移过来
  var history = []
  var historyLoaded = false

  function isThenable(x) { return !!x && typeof x.then === 'function' }

  function getDoc(id) {
    try { return UT.db.get(id) } catch (e) { return null }
  }

  function adopt(doc) {
    if (doc && Array.isArray(doc.list) && doc.list.length) {
      history = doc.list.slice(0, 30)
      return true
    }
    return false
  }

  function loadHistory() {
    if (historyLoaded) return
    historyLoaded = true
    try {
      var doc = getDoc(HISTORY_ID)
      if (isThenable(doc)) {
        doc.then(function (d) {
          if (adopt(d)) return
          var old = getDoc(LEGACY_ID)
          if (isThenable(old)) old.then(adopt)['catch'](function () {})
          else adopt(old)
        })['catch'](function () {})
        return
      }
      if (adopt(doc)) return
      var old = getDoc(LEGACY_ID)
      if (isThenable(old)) old.then(adopt)['catch'](function () {})
      else adopt(old)
    } catch (e) { /* utools.db 不可用时静默降级为会话内历史 */ }
  }

  function saveHistory(entry) {
    history.unshift(entry)
    history = history.slice(0, 30)
    try {
      var doc = UT.db.get(HISTORY_ID)
      if (isThenable(doc)) {
        doc.then(function (d) {
          var data = d ? Object.assign({}, d, { list: history }) : { _id: HISTORY_ID, list: history }
          return UT.db.put(data)
        })['catch'](function () {})
        return
      }
      var data = doc ? Object.assign({}, doc, { list: history }) : { _id: HISTORY_ID, list: history }
      UT.db.put(data)
    } catch (e) { /* ignore */ }
  }

  /* ------------------------------------------------------------------ *
   * 7. 组装列表项
   * ------------------------------------------------------------------ */
  function itemsFor(input, value) {
    var plain = formatNumber(value)
    var base = { expr: String(input), result: plain }
    var items = [
      Object.assign({
        title: plain,
        description: input + ' = ' + plain,
        copy: plain
      }, base)
    ]

    // 十进制、十六进制、二进制、八进制并排显示，每行都能单独选中复制
    var b = basesOf(value)
    if (b) {
      items.push({
        title: b.hex,
        description: '十六进制 · 回车复制',
        copy: b.hex
      })
      items.push({
        title: b.bin,
        description: '二进制 · 回车复制',
        copy: b.bin
      })
      items.push({
        title: b.oct,
        description: '八进制 · 回车复制',
        copy: b.oct
      })
    }

    var pretty = withThousands(plain)
    if (pretty !== plain) {
      items.push({
        title: pretty,
        description: '带千分位 · 回车复制',
        copy: plain
      })
    }

    items.push({
      title: '复制算式和结果',
      description: input + ' = ' + plain,
      copy: input + ' = ' + plain
    })

    return items
  }

  function render(input, callbackSetList) {
    var items
    try {
      items = itemsFor(input, calc(input))
    } catch (e) {
      items = [{
        title: '算不了：' + (e && e.message ? e.message : '未知错误'),
        description: String(input),
        copy: String(input)
      }]
    }
    callbackSetList(items)
  }

  function renderHistory(callbackSetList) {
    loadHistory()
    if (!history.length) {
      callbackSetList([{
        title: '计算器0x',
        description: '直接输入算式，如 2^10、sqrt(2)*3、0xFF+1、1,234+5'
      }])
      return
    }
    var items = history.map(function (h) {
      return {
        title: h.title,
        description: '历史记录 · 回车复制结果',
        copy: h.copy
      }
    })
    items.push({
      title: '清空计算历史',
      description: '删除全部 ' + history.length + ' 条记录',
      action: 'clear-history'
    })
    callbackSetList(items)
  }

  function clearHistory() {
    history = []
    historyLoaded = true
    try {
      UT.db.remove(HISTORY_ID)
      // 旧名时期的记录也一并清掉，避免改名前的历史“复活”
      if (typeof UT.db.get(LEGACY_ID) === 'object') UT.db.remove(LEGACY_ID)
    } catch (e) { /* ignore */ }
  }

  /* ------------------------------------------------------------------ *
   * 8. 对外导出（uTools list 模板约定）
   * ------------------------------------------------------------------ */
  window.exports = {
    calc: {
      mode: 'list',
      args: {
        enter: function (action, callbackSetList) {
          var payload = action && action.payload ? action.payload : ''
          if (action && action.type === 'regex' && payload) {
            render(payload, callbackSetList)
          } else {
            renderHistory(callbackSetList)
          }
        },

        search: function (action, searchWord, callbackSetList) {
          if (!searchWord || !String(searchWord).trim()) {
            renderHistory(callbackSetList)
            return
          }
          render(searchWord, callbackSetList)
        },

        select: function (action, itemData, callbackSetList) {
          if (itemData && itemData.action === 'clear-history') {
            clearHistory()
            // 模板没给 callbackSetList 时退化为关闭面板
            if (typeof callbackSetList === 'function') {
              renderHistory(callbackSetList)
            } else {
              try { window.utools.hideMainWindow() } catch (e) { /* ignore */ }
              try { window.utools.outPlugin() } catch (e) { /* ignore */ }
            }
            return
          }
          var text = itemData && (itemData.copy || itemData.title)
          if (!text) return
          try { UT.copyText(String(text)) } catch (e) { /* ignore */ }
          if (itemData && itemData.expr && itemData.result) {
            saveHistory({
              title: itemData.expr + ' = ' + itemData.result,
              copy: itemData.result
            })
          }
          try { window.utools.hideMainWindow() } catch (e) { /* ignore */ }
          try { window.utools.outPlugin() } catch (e) { /* ignore */ }
        },

        placeholder: '输入算式，如 2^10 或 sqrt(2)*3'
      }
    }
  }

  // 供本地单元测试使用（uTools 环境里无副作用）
  if (typeof module !== 'undefined' && module.exports) {
    module.exports = { calc: calc, formatNumber: formatNumber, itemsFor: itemsFor }
  }
})()
