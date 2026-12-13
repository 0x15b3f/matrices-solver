/* =========================================================
   المصفوفات — حل خطوة بخطوة
   BAS012 · Engineering Mathematics (2)
   تطبيق ثابت: index.html + style.css + app.js — بدون أي مكتبات.
   كل الحساب كسور دقيقة (BigInt) عشان النتايج تطلع زي المذكرة بالظبط.
   ========================================================= */
(function () {
  'use strict';

  /* ===================== 1) كسور دقيقة ===================== */

  function bgcd(a, b) {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b) { const t = a % b; a = b; b = t; }
    return a || 1n;
  }
  function blcm(a, b) {
    if (a === 0n || b === 0n) return 0n;
    return (a / bgcd(a, b)) * b;
  }
  function isqrtBig(n) {
    if (n < 0n) return null;
    if (n < 2n) return n;
    let x = n, y = (x + 1n) / 2n;
    while (y < x) { x = y; y = (x + n / x) / 2n; }
    return x;
  }

  class F {
    constructor(n, d) {
      n = BigInt(n);
      d = (d === undefined || d === null) ? 1n : BigInt(d);
      if (d === 0n) throw new Error('القسمة على صفر');
      if (d < 0n) { n = -n; d = -d; }
      const g = bgcd(n, d);
      this.n = n / g;
      this.d = d / g;
    }
    static z() { return new F(0n); }
    static o() { return new F(1n); }
    isZero() { return this.n === 0n; }
    isNeg() { return this.n < 0n; }
    add(o) { return new F(this.n * o.d + o.n * this.d, this.d * o.d); }
    sub(o) { return new F(this.n * o.d - o.n * this.d, this.d * o.d); }
    mul(o) { return new F(this.n * o.n, this.d * o.d); }
    div(o) {
      if (o.n === 0n) throw new Error('القسمة على صفر');
      return new F(this.n * o.d, this.d * o.n);
    }
    neg() { return new F(-this.n, this.d); }
    abs() { return this.n < 0n ? this.neg() : this; }
    eq(o) { return this.n * o.d === o.n * this.d; }
    cmp(o) { const l = this.n * o.d, r = o.n * this.d; return l < r ? -1 : (l > r ? 1 : 0); }
    num() { return Number(this.n) / Number(this.d); }
    str() { return this.d === 1n ? this.n.toString() : this.n.toString() + '/' + this.d.toString(); }
  }

  const Z = () => F.z();
  const ONE = () => F.o();
  const INT = (k) => new F(BigInt(k));

  /* عرض الرقم بعلامة الطرح الحقيقية */
  function fs(f) { return f.str().replace('-', '\u2212'); }

  /* قبول: 3 ، -2 ، 3/4 ، 1.5 ، ٠٫٥ (أرقام عربية)، وعلامة سالب أي شكل */
  function parseF(raw) {
    let s = String(raw).trim();
    if (!s) throw new Error('empty');
    s = s.replace(/[\u0660-\u0669]/g, (d) => String('\u0660\u0661\u0662\u0663\u0664\u0665\u0666\u0667\u0668\u0669'.indexOf(d)));
    s = s.replace(/[\u2212\u2013\u2014\u2015]/g, '-').replace(/\u066B/g, '.').replace(/\s+/g, '');
    let m;
    if ((m = s.match(/^([+-]?\d+)\/(\d+)$/))) {
      const den = BigInt(m[2]);
      if (den === 0n) throw new Error('zero-den');
      return new F(BigInt(m[1]), den);
    }
    if ((m = s.match(/^([+-]?)(\d*)(?:\.(\d+))?$/))) {
      const whole = m[2] || '';
      const dec = m[3] || '';
      if (whole === '' && dec === '') throw new Error('bad');
      const digits = (whole || '0') + dec;
      const den = 10n ** BigInt(dec.length);
      const num = BigInt(digits);
      return new F(m[1] === '-' ? -num : num, den);
    }
    throw new Error('bad');
  }

  /* ===================== 2) عمليات المصفوفات ===================== */

  function zeros(r, c) {
    const m = [];
    for (let i = 0; i < r; i++) { const row = []; for (let j = 0; j < c; j++) row.push(Z()); m.push(row); }
    return m;
  }
  function clone(m) { return m.map((r) => r.slice()); }
  function ident(n) { const m = zeros(n, n); for (let i = 0; i < n; i++) m[i][i] = ONE(); return m; }
  function dims(m) { return { r: m.length, c: m[0].length }; }

  function madd(a, b) {
    return a.map((row, i) => row.map((x, j) => x.add(b[i][j])));
  }
  function msub(a, b) {
    return a.map((row, i) => row.map((x, j) => x.sub(b[i][j])));
  }
  function mscale(a, k) {
    return a.map((row) => row.map((x) => x.mul(k)));
  }
  function mmul(a, b) {
    const ar = a.length, ac = a[0].length, br = b.length, bc = b[0].length;
    if (ac !== br) throw new Error('رتب المصفوفتين مش متوافقة للضرب');
    const out = zeros(ar, bc);
    for (let i = 0; i < ar; i++) {
      for (let j = 0; j < bc; j++) {
        let s = Z();
        for (let k = 0; k < ac; k++) s = s.add(a[i][k].mul(b[k][j]));
        out[i][j] = s;
      }
    }
    return out;
  }
  function mtrans(a) {
    const out = [];
    for (let j = 0; j < a[0].length; j++) {
      const row = [];
      for (let i = 0; i < a.length; i++) row.push(a[i][j]);
      out.push(row);
    }
    return out;
  }
  function meq(a, b) {
    if (a.length !== b.length || a[0].length !== b[0].length) return false;
    for (let i = 0; i < a.length; i++) for (let j = 0; j < a[0].length; j++) if (!a[i][j].eq(b[i][j])) return false;
    return true;
  }
  function submatrix(a, ri, cj) {
    const out = [];
    for (let i = 0; i < a.length; i++) {
      if (i === ri) continue;
      const row = [];
      for (let j = 0; j < a[0].length; j++) { if (j === cj) continue; row.push(a[i][j]); }
      out.push(row);
    }
    return out;
  }

  function det2(m) { return m[0][0].mul(m[1][1]).sub(m[0][1].mul(m[1][0])); }

  function det(m) {
    const n = m.length;
    if (n === 1) return m[0][0];
    if (n === 2) return det2(m);
    let s = Z();
    for (let j = 0; j < n; j++) {
      if (m[0][j].isZero()) continue;
      const sign = j % 2 === 0 ? 1 : -1;
      const minor = det(submatrix(m, 0, j));
      const term = m[0][j].mul(minor);
      s = sign > 0 ? s.add(term) : s.sub(term);
    }
    return s;
  }

  /* المرافق Cij = (−1)^(i+j) Mij */
  function cofactor(m, i, j) {
    const minor = det(submatrix(m, i, j));
    return (i + j) % 2 === 0 ? minor : minor.neg();
  }
  function cofactorMatrix(m) {
    return m.map((row, i) => row.map((_, j) => cofactor(m, i, j)));
  }
  function adjugate(m) { return mtrans(cofactorMatrix(m)); }
  function inverse(m) {
    const d = det(m);
    if (d.isZero()) return null;
    return mscale(adjugate(m), ONE().div(d));
  }

  /* اختزال جاوس-جوردان (بدون خطوات) — بيرجع الشكل المختزل وأعمدة المحاور */
  function rref(a, pivotCols) {
    const m = clone(a);
    const rows = m.length, cols = m[0].length;
    const pc = (pivotCols === undefined) ? cols : pivotCols;
    const pivots = [];
    let r = 0;
    for (let c = 0; c < pc && r < rows; c++) {
      let p = r;
      while (p < rows && m[p][c].isZero()) p++;
      if (p === rows) continue;
      if (p !== r) { const t = m[p]; m[p] = m[r]; m[r] = t; }
      const pv = m[r][c];
      for (let j = 0; j < cols; j++) m[r][j] = m[r][j].div(pv);
      for (let i = 0; i < rows; i++) {
        if (i === r) continue;
        const f = m[i][c];
        if (f.isZero()) continue;
        for (let j = 0; j < cols; j++) m[i][j] = m[i][j].sub(f.mul(m[r][j]));
      }
      pivots.push(c);
      r++;
    }
    return { R: m, pivots: pivots };
  }
  function rank(m) { return rref(m).pivots.length; }

  /* نفس الاختزال لكن بيسجّل خطوات الصفوف (لطريقة جاوس وجاوس-جوردان) */
  function rowOpText(i, p, f) {
    if (f.eq(ONE())) return 'R' + (i + 1) + ' \u2212 R' + (p + 1);
    if (f.eq(ONE().neg())) return 'R' + (i + 1) + ' + R' + (p + 1);
    return 'R' + (i + 1) + ' \u2212 (' + fs(f) + ')R' + (p + 1);
  }

  function elimSteps(aug, jordan) {
    const a = clone(aug);
    const rows = a.length, cols = a[0].length;
    const lastCol = jordan ? cols : cols - 1;
    const steps = [];
    const pivots = [];
    let r = 0;
    for (let c = 0; c < lastCol && r < rows; c++) {
      let p = r;
      while (p < rows && a[p][c].isZero()) p++;
      if (p === rows) continue;
      if (p !== r) {
        const t = a[p]; a[p] = a[r]; a[r] = t;
        steps.push({ op: 'R' + (r + 1) + ' \u2194 R' + (p + 1), mat: clone(a) });
      }
      const pv = a[r][c];
      if (jordan && !pv.eq(ONE())) {
        for (let j = 0; j < cols; j++) a[r][j] = a[r][j].div(pv);
        steps.push({ op: 'R' + (r + 1) + ' \u00f7 (' + fs(pv) + ')', mat: clone(a) });
      }
      const from = jordan ? 0 : r + 1;
      const ops = [];
      for (let i = from; i < rows; i++) {
        if (i === r) continue;
        const f = a[i][c].div(a[r][c]);
        if (f.isZero()) continue;
        for (let j = 0; j < cols; j++) a[i][j] = a[i][j].sub(f.mul(a[r][j]));
        ops.push(rowOpText(i, r, f));
      }
      if (ops.length) steps.push({ op: ops.join(' \u00b7 '), mat: clone(a) });
      pivots.push(c);
      r++;
    }
    return { mat: a, steps: steps, pivots: pivots };
  }

  /* التعويض من تحت لفوق على مصفوفة مثلثية عليا */
  function backSub(U) {
    const n = U.length;
    const x = new Array(n);
    for (let i = n - 1; i >= 0; i--) {
      let s = U[i][n];
      for (let j = i + 1; j < n; j++) s = s.sub(U[i][j].mul(x[j]));
      if (U[i][i].isZero()) return null;
      x[i] = s.div(U[i][i]);
    }
    return x;
  }

  /* حل النظام بالمعكوس: X = A⁻¹ B */
  function solveByInverse(A, B) {
    const inv = inverse(A);
    if (!inv) return null;
    return mmul(inv, B);
  }

  /* القيم الذاتية */
  function ratSqrt(f) {
    if (f.isNeg()) return null;
    const a = isqrtBig(f.n), b = isqrtBig(f.d);
    if (a !== null && b !== null && a * a === f.n && b * b === f.d) return new F(a, b);
    return null;
  }

  function divisors(n) {
    n = n < 0n ? -n : n;
    const out = [];
    for (let d = 1n; d * d <= n; d++) {
      if (n % d === 0n) { out.push(d); if (d * d !== n) out.push(n / d); }
    }
    return out.sort((x, y) => (x < y ? -1 : x > y ? 1 : 0));
  }

  /* قسمة كثيرة الحدود (معاملات من الأعلى للأدنى) على (x − r) */
  function deflate(coeffs, r) {
    const out = [coeffs[0]];
    for (let i = 1; i < coeffs.length - 1; i++) out.push(coeffs[i].add(out[i - 1].mul(r)));
    return out;
  }

  function polyToInts(coeffs) {
    let L = 1n;
    coeffs.forEach((c) => { L = blcm(L, c.d); });
    return coeffs.map((c) => c.n * (L / c.d));
  }

  /* كل الجذور النسبية لكثيرة حدود بمعاملات كسرية (درجة ≤ 3) */
  function rationalRootsOf(coeffs) {
    const ints = polyToInts(coeffs);
    let lead = ints[0];
    const constant = ints[ints.length - 1];
    if (constant === 0n) return [Z()];
    if ((constant < 0n ? -constant : constant) > 100000n) return [];
    const ps = divisors(constant), qs = divisors(lead);
    const found = [];
    for (const p of ps) {
      for (const q of qs) {
        for (const sgn of [1n, -1n]) {
          const cand = new F(sgn * p, q);
          if (found.some((x) => x.eq(cand))) continue;
          let val = Z();
          for (let i = 0; i < coeffs.length; i++) val = val.mul(cand).add(coeffs[i]);
          if (val.isZero()) found.push(cand);
        }
      }
    }
    return found;
  }

  /* الفضاء الصفري (المتجهات الذاتية) */
  function nullspaceExact(M) {
    const n = M[0].length;
    const res = rref(M);
    const free = [];
    for (let c = 0; c < n; c++) if (res.pivots.indexOf(c) === -1) free.push(c);
    const basis = [];
    for (const fcol of free) {
      const v = new Array(n).fill(null).map(() => Z());
      v[fcol] = ONE();
      res.pivots.forEach((pc, i) => { v[pc] = res.R[i][fcol].neg(); });
      basis.push(scaleToIntegers(v));
    }
    return { basis: basis, R: res.R, pivots: res.pivots, free: free };
  }

  /* تكبير المتجه لأصغر أعداد صحيحة، وأول عنصر غير صفري موجب */
  function scaleToIntegers(v) {
    let L = 1n;
    v.forEach((x) => { L = blcm(L, x.d); });
    let ints = v.map((x) => x.n * (L / x.d));
    let g = 0n;
    ints.forEach((x) => { g = bgcd(g, x); });
    if (g === 0n) g = 1n;
    ints = ints.map((x) => x / g);
    const first = ints.find((x) => x !== 0n);
    if (first !== undefined && first < 0n) ints = ints.map((x) => -x);
    return ints.map((x) => new F(x));
  }

  /* مسار تقريبي لما الجذور مش نسبية */
  function floatNullspace(M) {
    const n = M[0].length;
    const a = M.map((row) => row.map((x) => x.num()));
    const rows = a.length;
    const pivots = [];
    let r = 0;
    for (let c = 0; c < n && r < rows; c++) {
      let p = r, best = Math.abs(a[r][c]);
      for (let i = r + 1; i < rows; i++) if (Math.abs(a[i][c]) > best) { best = Math.abs(a[i][c]); p = i; }
      if (best < 1e-12) continue;
      const t = a[p]; a[p] = a[r]; a[r] = t;
      const pv = a[r][c];
      for (let j = 0; j < n; j++) a[r][j] /= pv;
      for (let i = 0; i < rows; i++) {
        if (i === r) continue;
        const f = a[i][c];
        if (Math.abs(f) < 1e-12) continue;
        for (let j = 0; j < n; j++) a[i][j] -= f * a[r][j];
      }
      pivots.push(c);
      r++;
    }
    const free = [];
    for (let c = 0; c < n; c++) if (pivots.indexOf(c) === -1) free.push(c);
    const basis = free.map((fcol) => {
      const v = new Array(n).fill(0);
      v[fcol] = 1;
      pivots.forEach((pc, i) => { v[pc] = -a[i][fcol]; });
      return v;
    });
    return basis;
  }

  /* جذور عددية لكثيرة حدود (درجة 2 أو 3) بالبحث والتنصيف */
  function numericRoots(coeffs) {
    const c = coeffs.map((x) => x.num());
    const f = (x) => c.reduce((acc, k) => acc * x + k, 0);
    const roots = [];
    const push = (x) => {
      if (!roots.some((y) => Math.abs(y - x) < 1e-6)) roots.push(x);
    };
    if (c.length === 3) {
      const [a, b, d] = c;
      const disc = b * b - 4 * a * d;
      if (disc >= 0) {
        push((-b + Math.sqrt(disc)) / (2 * a));
        push((-b - Math.sqrt(disc)) / (2 * a));
      }
      return roots;
    }
    let prevX = -60, prevY = f(prevX);
    for (let x = -59.9; x <= 60; x += 0.1) {
      const y = f(x);
      if (Math.abs(y) < 1e-9) push(x);
      if (prevY * y < 0) {
        let lo = prevX, hi = x, flo = prevY;
        for (let k = 0; k < 80; k++) {
          const mid = (lo + hi) / 2, fm = f(mid);
          if (flo * fm <= 0) hi = mid; else { lo = mid; flo = fm; }
        }
        push((lo + hi) / 2);
      }
      prevX = x; prevY = y;
    }
    return roots.sort((p, q) => q - p);
  }

  /* ===================== تصدير للاختبار ===================== */
  const MX = {
    F: F, fs: fs, parseF: parseF, zeros: zeros, clone: clone, ident: ident, madd: madd, msub: msub,
    mscale: mscale, mmul: mmul, mtrans: mtrans, meq: meq, submatrix: submatrix, det2: det2, det: det,
    cofactor: cofactor, cofactorMatrix: cofactorMatrix, adjugate: adjugate, inverse: inverse,
    rref: rref, rank: rank, elimSteps: elimSteps, backSub: backSub, solveByInverse: solveByInverse,
    ratSqrt: ratSqrt, rationalRootsOf: rationalRootsOf, deflate: deflate, nullspaceExact: nullspaceExact,
    scaleToIntegers: scaleToIntegers, floatNullspace: floatNullspace, numericRoots: numericRoots,
    rowOpText: rowOpText, eigenSolve: eigenSolve, characteristic: characteristic, fpow: fpow,
    polyTextFromCoeffs: polyTextFromCoeffs, floatNullspaceNum: floatNullspaceNum
  };
  if (typeof window !== 'undefined') window.MX = MX;
  if (typeof module !== 'undefined' && module.exports) module.exports = MX;

  /* لو مفيش صفحة (تشغيل تحت node للاختبار) نوقف هنا */
  if (typeof document === 'undefined' || !document.getElementById('panelHost')) return;

  /* ===================== 3) أدوات العرض ===================== */

  function esc(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  }

  let STEP_N = 0;

  function gridHTML(cells, opts) {
    opts = opts || {};
    const rows = cells.length, cols = cells[0].length;
    let h = '<span class="mat"><table>';
    for (let i = 0; i < rows; i++) {
      h += '<tr>';
      for (let j = 0; j < cols; j++) {
        if (opts.barAt !== undefined && j === opts.barAt) h += '<td class="bar"></td>';
        const hl = opts.hl && opts.hl(i, j);
        h += '<td' + (hl ? ' class="hl"' : '') + '>' + cells[i][j] + '</td>';
      }
      h += '</tr>';
    }
    h += '</table></span>';
    return h;
  }
  function matCells(m) { return m.map((r) => r.map((x) => esc(fs(x)))); }
  function matHTML(m, opts) { return gridHTML(matCells(m), opts || {}); }
  function M(label, m, opts) {
    return '<div class="mrow">' + (label ? '<span class="mlabel">' + label + '</span>' : '') + matHTML(m, opts) + '</div>';
  }
  function MA(label, m) { return M(label, m, { barAt: m[0].length - 1 }); }
  function MV(label, vec) { return M(label, vec.map((x) => [x])); }
  function P(t) { return '<p>' + t + '</p>'; }
  function H(t) { return '<h3>' + t + '</h3>'; }
  function EQ(t) { return '<div class="eq">' + t + '</div>'; }
  function NT(t) { return '<div class="note">' + t + '</div>'; }
  function ANS(k, t) { return '<div class="answer"><span class="k">' + k + '</span>' + t + '</div>'; }
  function ERR(msg) { return '<div class="err"><b>مش عارف أحسب كده</b>' + esc(msg) + '</div>'; }
  function ST(html) { STEP_N++; return '<div class="step"><span class="step-label">خطوة ' + STEP_N + '</span>' + html + '</div>'; }

  const VARS = ['x', 'y', 'z', 'w'];

  /* نص معادلة من صف معاملات + الطرف الأيمن */
  function eqText(coeffs, rhs, vars) {
    let s = '';
    for (let j = 0; j < coeffs.length; j++) {
      const c = coeffs[j];
      if (c.isZero()) continue;
      const a = c.abs();
      const term = a.eq(ONE()) ? vars[j] : fs(a) + vars[j];
      if (!s) s = (c.isNeg() ? '\u2212' : '') + term;
      else s += (c.isNeg() ? ' \u2212 ' : ' + ') + term;
    }
    if (!s) s = '0';
    return s + ' = ' + fs(rhs);
  }

  /* سطر تحقق: نعوّض بالحل في كل معادلة */
  function checkLines(A, x, B, vars) {
    let h = '<ul class="steps-list">';
    for (let i = 0; i < A.length; i++) {
      let s = '', val = Z();
      for (let j = 0; j < A[0].length; j++) {
        const c = A[i][j];
        if (c.isZero()) continue;
        const t = c.mul(x[j]);
        val = val.add(t);
        const term = c.abs().eq(ONE()) ? '(' + fs(x[j]) + ')' : fs(c.abs()) + '(' + fs(x[j]) + ')';
        if (!s) s = (c.isNeg() ? '\u2212' : '') + term;
        else s += (c.isNeg() ? ' \u2212 ' : ' + ') + term;
      }
      if (!s) s = '0';
      const ok = val.eq(B[i][0]);
      h += '<li><span dir="ltr" class="chk-eq">' + s + ' = ' + fs(val) + '</span>' +
        '<span class="chk" dir="rtl">' + (ok ? '\u2713 مطابق لـ ' + fs(B[i][0]) : '\u2717 المفروض ' + fs(B[i][0])) + '</span></li>';
    }
    return h + '</ul>';
  }

  /* ===================== 4) عناصر الإدخال ===================== */

  function el(tag, cls, text) {
    const n = document.createElement(tag);
    if (cls) n.className = cls;
    if (text !== undefined) n.textContent = text;
    return n;
  }
  function makeSelect(options, value) {
    const s = document.createElement('select');
    options.forEach((o) => {
      const op = document.createElement('option');
      op.value = String(o);
      op.textContent = String(o);
      if (String(o) === String(value)) op.selected = true;
      s.appendChild(op);
    });
    return s;
  }
  function btn(label, cls, onClick) {
    const b = el('button', 'btn ' + cls, label);
    b.type = 'button';
    b.addEventListener('click', onClick);
    return b;
  }
  function actionsBar(host, onRun, onDemo, onClear) {
    const bar = el('div', 'actions');
    bar.appendChild(btn('احسب', 'btn-primary', onRun));
    if (onDemo) bar.appendChild(btn('مثال من المذكرة', 'btn-ghost', onDemo));
    if (onClear) bar.appendChild(btn('مسح', 'btn-ghost', onClear));
    host.appendChild(bar);
    return bar;
  }

  /* حقل مصفوفة: شبكة خانات + اختيار الرتبة */
  function matrixField(cfg) {
    cfg = cfg || {};
    const st = {
      rows: cfg.rows || (cfg.defaults ? cfg.defaults.length : 2),
      cols: cfg.cols || (cfg.defaults ? cfg.defaults[0].length : 2)
    };
    const root = el('div', 'field');
    const top = el('div', 'field-top');
    top.appendChild(el('span', 'flabel', cfg.label || ''));
    let rowSel = null, colSel = null;
    if (cfg.rowsOptions || cfg.colsOptions) {
      const box = el('div', 'sizes');
      if (cfg.rowsOptions) {
        rowSel = makeSelect(cfg.rowsOptions, st.rows);
        box.appendChild(document.createTextNode('صفوف '));
        box.appendChild(rowSel);
      }
      if (cfg.colsOptions) {
        colSel = makeSelect(cfg.colsOptions, st.cols);
        box.appendChild(document.createTextNode(' أعمدة '));
        box.appendChild(colSel);
      }
      top.appendChild(box);
    }
    root.appendChild(top);
    const wrap = el('div', 'mat mat-input');
    const grid = el('div', 'grid');
    wrap.appendChild(grid);
    root.appendChild(wrap);

    let values = cfg.defaults ? cfg.defaults.map((r) => r.slice()) : null;

    function render() {
      grid.style.gridTemplateColumns = 'repeat(' + st.cols + ', 66px)';
      grid.innerHTML = '';
      for (let i = 0; i < st.rows; i++) {
        for (let j = 0; j < st.cols; j++) {
          const inp = document.createElement('input');
          inp.type = 'text';
          inp.dir = 'ltr';
          inp.autocomplete = 'off';
          inp.spellcheck = false;
          const v = values && values[i] ? values[i][j] : undefined;
          inp.value = (v === undefined || v === null) ? '' : String(v);
          inp.dataset.i = String(i);
          inp.dataset.j = String(j);
          inp.setAttribute('aria-label', (cfg.label || 'مصفوفة') + ' العنصر ' + (i + 1) + ',' + (j + 1));
          grid.appendChild(inp);
        }
      }
    }
    render();

    if (rowSel) rowSel.addEventListener('change', () => {
      st.rows = +rowSel.value;
      if (cfg.onResize) cfg.onResize({ rows: st.rows, cols: st.cols });
      render();
    });
    if (colSel) colSel.addEventListener('change', () => {
      st.cols = +colSel.value;
      if (cfg.onResize) cfg.onResize({ rows: st.rows, cols: st.cols });
      render();
    });

    function cellAt(i, j) {
      return grid.querySelector('input[data-i="' + i + '"][data-j="' + j + '"]');
    }

    return {
      root: root,
      size() { return { rows: st.rows, cols: st.cols }; },
      setSize(r, c) {
        if (r) { st.rows = r; if (rowSel) rowSel.value = String(r); }
        if (c) { st.cols = c; if (colSel) colSel.value = String(c); }
        render();
      },
      reset() {
        if (!cfg.defaults) return;
        values = cfg.defaults.map((r) => r.slice());
        st.rows = cfg.defaults.length;
        st.cols = cfg.defaults[0].length;
        if (rowSel) rowSel.value = String(st.rows);
        if (colSel) colSel.value = String(st.cols);
        if (cfg.onResize) cfg.onResize({ rows: st.rows, cols: st.cols });
        render();
      },
      clear() {
        values = null;
        grid.querySelectorAll('input').forEach((i) => { i.value = ''; i.classList.remove('bad'); });
      },
      read() {
        const m = [];
        for (let i = 0; i < st.rows; i++) {
          const row = [];
          for (let j = 0; j < st.cols; j++) {
            const inp = cellAt(i, j);
            inp.classList.remove('bad');
            const raw = inp.value;
            if (!raw || !raw.trim()) {
              inp.classList.add('bad');
              throw new Error('الخانة (' + (i + 1) + '،' + (j + 1) + ') في «' + (cfg.label || 'المصفوفة') + '» فاضية. اكتب رقم أو كسر زي 3/4.');
            }
            try { row.push(parseF(raw)); }
            catch (e) {
              inp.classList.add('bad');
              throw new Error('الخانة (' + (i + 1) + '،' + (j + 1) + ') في «' + (cfg.label || 'المصفوفة') + '» فيها «' + raw.trim() + '» وده مش رقم. اكتب عدد صحيح، أو كسر زي 3/4، أو علامة عشرية زي 1.5.');
            }
          }
          m.push(row);
        }
        return m;
      }
    };
  }

  /* حقل رقم واحد (للمعاملات وn) */
  function numberField(label, def, hint) {
    const root = el('div', 'field');
    const top = el('div', 'field-top');
    top.appendChild(el('span', 'flabel', label));
    root.appendChild(top);
    const wrap = el('div', 'mat mat-input');
    const grid = el('div', 'grid');
    grid.style.gridTemplateColumns = 'repeat(1, 84px)';
    const inp = document.createElement('input');
    inp.type = 'text';
    inp.dir = 'ltr';
    inp.value = String(def === undefined ? '' : def);
    inp.setAttribute('aria-label', label);
    grid.appendChild(inp);
    wrap.appendChild(grid);
    root.appendChild(wrap);
    if (hint) root.appendChild(el('p', 'hint', hint));
    return {
      root: root,
      input: inp,
      read() {
        inp.classList.remove('bad');
        if (!inp.value || !inp.value.trim()) { inp.classList.add('bad'); throw new Error('خانة «' + label + '» فاضية.'); }
        try { return parseF(inp.value); }
        catch (e) { inp.classList.add('bad'); throw new Error('«' + label + '» فيها «' + inp.value.trim() + '» وده مش رقم.'); }
      },
      reset() { inp.value = String(def); },
      clear() { inp.value = ''; }
    };
  }

  function fieldRow(host, fields) {
    const row = el('div', 'fields-row');
    fields.forEach((f) => row.appendChild(f.root));
    host.appendChild(row);
    return row;
  }

  /* ===================== 5) المواضيع ===================== */

  const TOPICS = [];

  function topic(def) { TOPICS.push(def); return def; }

  /* ---------- 1) الرتبة والمنقول ---------- */
  topic({
    id: 'order',
    num: 1,
    title: 'الرتبة والمنقول',
    en: 'Order & Transpose',
    desc: 'رتبة المصفوفة (عدد الصفوف × عدد الأعمدة)، المنقول Aᵀ، المصفوفة المتماثلة، وقاعدة (AB)ᵀ = BᵀAᵀ.',
    build(host, out) {
      const A = matrixField({ label: 'المصفوفة A', rowsOptions: [1, 2, 3, 4], colsOptions: [1, 2, 3, 4], defaults: [[3, 1, 2], [4, -1, 0]] });
      const B = matrixField({ label: 'المصفوفة B (اختياري — لتحقق قاعدة (AB)ᵀ = BᵀAᵀ)', rowsOptions: [1, 2, 3, 4], colsOptions: [1, 2, 3, 4], defaults: [[1, 0], [2, 1], [3, 2]] });
      host.appendChild(A.root);
      host.appendChild(B.root);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read();
          const d = dims(a);
          let html = '';
          html += ST(H('رتبة المصفوفة') +
            P('رتبة A هي <b>' + d.r + ' × ' + d.c + '</b>: ' + d.r + ' صف و' + d.c + ' عمود، وعدد عناصرها ' + d.r + ' × ' + d.c + ' = <b>' + (d.r * d.c) + '</b> عنصر.') +
            M('A =', a));

          const at = mtrans(a);
          html += ST(H('المنقول Aᵀ') +
            P('بنبدّل الصفوف بالأعمدة: الصف الأول يبقى العمود الأول، والصف التاني يبقى العمود التاني.') +
            M('A =', a) + M('Aᵀ =', at) +
            P('رتبة المنقول <b>' + dims(at).r + ' × ' + dims(at).c + '</b> — الأعمدة بقت صفوف.'));

          if (d.r === d.c) {
            const sym = meq(a, at);
            html += ST(H('متماثلة ولا لأ؟') +
              M('Aᵀ =', at) +
              (sym
                ? P('Aᵀ = A بالظبط، يعني <b>المصفوفة متماثلة</b> — ده بيحصل لما c<sub>ij</sub> = c<sub>ji</sub> لكل عنصر.')
                : P('Aᵀ ≠ A، يعني <b>المصفوفة مش متماثلة</b>.')));
          } else {
            html += ST(H('متماثلة ولا لأ؟') + P('المصفوفة مش مربعة (' + d.r + ' × ' + d.c + ')، والمتماثلة لازم تكون مربعة الأول.'));
          }

          let b = null;
          try { b = B.read(); } catch (e) { b = null; }
          if (b) {
            if (b.length === d.c) {
              const ab = mmul(a, b);
              const abT = mtrans(ab);
              const btAt = mmul(mtrans(b), mtrans(a));
              html += ST(H('قاعدة منقول الضرب: (AB)ᵀ = BᵀAᵀ') +
                M('A =', a) + M('B =', b) +
                M('AB =', ab) + M('(AB)ᵀ =', abT) +
                M('Bᵀ =', mtrans(b)) + M('Aᵀ =', mtrans(a)) + M('BᵀAᵀ =', btAt) +
                (meq(abT, btAt)
                  ? P('النتيجة واحدة \u2713 — والقاعدة بتقول: منقول الضرب = ضرب المنقولين بالعكس.')
                  : NT('فيه حاجة غلط في الحساب — المفروض (AB)ᵀ = BᵀAᵀ.')));
            } else {
              html += NT('قاعدة (AB)ᵀ = BᵀAᵀ عايزة عدد صفوف B يساوي عدد أعمدة A (' + d.c + ' صف). عدّل رتبة B لو عايز تشوف القاعدة.');
            }
          }
          out.innerHTML = html + ANS('الخلاصة', 'A رتبتها ' + d.r + ' × ' + d.c + '، و Aᵀ رتبتها ' + dims(at).r + ' × ' + dims(at).c +
            (d.r === d.c ? (meq(a, at) ? ' — والمصفوفة متماثلة.' : ' — والمصفوفة مش متماثلة.') : '.'));
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); B.reset(); run(); }, () => { A.clear(); B.clear(); out.innerHTML = ''; });
      host.appendChild(el('p', 'hint', 'الرتبة هنا معناها عدد الصفوف × عدد الأعمدة. لو عايز رتبة بالمعنى التاني (rank) روح لموضوع الاتساق والرتبة.'));
      return { auto: run, demo: () => { A.reset(); B.reset(); run(); } };
    }
  });

  /* ---------- 2) الجمع والطرح والضرب في عدد ---------- */
  topic({
    id: 'addsub',
    num: 2,
    title: 'الجمع والطرح والضرب في عدد',
    en: 'Addition, Subtraction & Scalar',
    desc: 'الجمع والطرح عنصر بعنصر (بشرط تساوي الرتبة)، الضرب في عدد، وتركيبة زي 3A − 2B.',
    build(host, out) {
      const A = matrixField({ label: 'المصفوفة A', rowsOptions: [1, 2, 3], colsOptions: [1, 2, 3], defaults: [[2, 3], [1, -4]] });
      const B = matrixField({
        label: 'المصفوفة B', rows: 2, cols: 2, defaults: [[0, 5], [-2, 3]],
        onResize(s) { B.setSize(s.rows, s.cols); }
      });
      const k1 = numberField('المعامل الأول k₁', 3, 'اللي بنضرب فيه A (زي 3A)');
      const k2 = numberField('المعامل التاني k₂', 2, 'اللي بنضرب فيه B (زي −2B)');
      const rowSelA = A.root.querySelectorAll('select');
      if (rowSelA.length === 2) {
        rowSelA[0].addEventListener('change', () => { const s = A.size(); B.setSize(s.rows, s.cols); });
        rowSelA[1].addEventListener('change', () => { const s = A.size(); B.setSize(s.rows, s.cols); });
      }
      host.appendChild(A.root);
      host.appendChild(B.root);
      fieldRow(host, [k1, k2]);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read(), b = B.read();
          const ka = k1.read(), kb = k2.read();
          if (a.length !== b.length || a[0].length !== b[0].length) {
            throw new Error('الجمع والطرح محتاجين نفس الرتبة. A رتبتها ' + a.length + '×' + a[0].length + ' و B رتبتها ' + b.length + '×' + b[0].length + '.');
          }
          let html = '';
          const sum = madd(a, b), diff = msub(a, b);
          html += ST(H('الشرط') + P('الجمع والطرح بيتم <b>عنصر بعنصر</b>، وبشرط إن الرتبتين متساويتين — والاتنين هنا ' + a.length + ' × ' + a[0].length + ' \u2713') + M('A =', a) + M('B =', b));
          html += ST(H('A + B') + EQ('(A + B)<sub>ij</sub> = a<sub>ij</sub> + b<sub>ij</sub>') +
            P('مثال على أول خانة: ' + fs(a[0][0]) + ' + ' + fs(b[0][0]) + ' = ' + fs(sum[0][0])) + M('A + B =', sum));
          html += ST(H('A − B') + EQ('(A − B)<sub>ij</sub> = a<sub>ij</sub> − b<sub>ij</sub>') + M('A − B =', diff));
          const kA = mscale(a, ka), kB = mscale(b, kb), comb = msub(kA, kB);
          html += ST(H('الضرب في عدد') + P('العدد بيتوزّع على كل عنصر: ' + fs(ka) + 'A يعني كل خانة في A مضروبة في ' + fs(ka) + '.') +
            M(fs(ka) + 'A =', kA) + M(fs(kb) + 'B =', kB));
          html += ST(H('التركيبة ' + fs(ka) + 'A − ' + fs(kb) + 'B') +
            M(fs(ka) + 'A =', kA) + M(fs(kb) + 'B =', kB) + M(fs(ka) + 'A − ' + fs(kb) + 'B =', comb));
          html += ST(H('ملاحظتين من المذكرة') +
            NT('المصفوفة الصفرية O كل عناصرها أصفار، و A + O = A. ومصفوفة الوحدة I قطرها الرئيسي 1 والباقي 0، و A·I = I·A = A.') +
            P('الجمع تبديلي: A + B = B + A. لكن الضرب مش تبديلي زي ما هنشوف في الموضوع اللي بعده.'));
          html += ANS('النتيجة', M('A + B =', sum) + M('A − B =', diff) + M(fs(ka) + 'A − ' + fs(kb) + 'B =', comb));
          out.innerHTML = html;
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); B.reset(); k1.reset(); k2.reset(); run(); }, () => { A.clear(); B.clear(); k1.clear(); k2.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { A.reset(); B.reset(); k1.reset(); k2.reset(); run(); } };
    }
  });

  /* ---------- 3) ضرب المصفوفتين ---------- */
  topic({
    id: 'multiply',
    num: 3,
    title: 'ضرب المصفوفتين',
    en: 'Matrix Multiplication',
    desc: 'ضرب صف في عمود: عنصر × عنصر ونجمع. شرط الرتب، ورتبة الناتج، وإن AB ≠ BA.',
    build(host, out) {
      const A = matrixField({ label: 'المصفوفة A', rowsOptions: [1, 2, 3], colsOptions: [1, 2, 3], defaults: [[1, 0], [2, 5]] });
      const B = matrixField({ label: 'المصفوفة B', rowsOptions: [1, 2, 3], colsOptions: [1, 2, 3], defaults: [[2, 1], [3, 4]] });
      const selsA = A.root.querySelectorAll('select');
      const selsB = B.root.querySelectorAll('select');
      if (selsA.length === 2 && selsB.length === 2) {
        selsA[1].addEventListener('change', () => { B.setSize(A.size().cols, null); });
      }
      host.appendChild(A.root);
      host.appendChild(B.root);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read(), b = B.read();
          const ar = a.length, ac = a[0].length, br = b.length, bc = b[0].length;
          let html = ST(H('شرط الضرب') + M('A =', a) + M('B =', b) +
            P('عدد أعمدة الأولى لازم يساوي عدد صفوف التانية: أعمدة A = <b>' + ac + '</b>، صفوف B = <b>' + br + '</b> ' + (ac === br ? '\u2713' : '\u2717')));
          if (ac !== br) {
            out.innerHTML = html + NT('الضرب مش ممكن بالترتيب ده. لو عايز AB خلّي عدد أعمدة A = عدد صفوف B، ولو عايز BA خلّي عدد أعمدة B = عدد صفوف A.');
            return;
          }
          const cells = [];
          for (let i = 0; i < ar; i++) {
            const row = [];
            for (let j = 0; j < bc; j++) {
              const terms = [], parts = [];
              for (let k = 0; k < ac; k++) {
                terms.push('(' + fs(a[i][k]) + ')(' + fs(b[k][j]) + ')');
                parts.push(fs(a[i][k].mul(b[k][j])));
              }
              const val = a[i].reduce((s, x, k) => s.add(x.mul(b[k][j])), Z());
              row.push('<span class="calc">' + terms.join('+') + '</span><span class="val">' + fs(val) + '</span>');
            }
            cells.push(row);
          }
          const prod = mmul(a, b);
          html += ST(H('رتبة الناتج') + P('الناتج رتبته: صفوف A × أعمدة B = <b>' + ar + ' × ' + bc + '</b>. وكل خانة (i,j) = صف i من A × عمود j من B.')) ;
          html += ST(H('الحساب خانة خانة') + gridHTML(cells) + M('AB =', prod));
          let extra = '';
          if (bc === ar) {
            const ba = mmul(b, a);
            extra = ST(H('نجرب BA كمان') + M('BA =', ba) +
              (meq(prod, ba)
                ? P('هنا AB = BA بالصدفة، بس القاعدة العامة إن الضرب مش تبديلي.')
                : P('<b>AB ≠ BA</b> — نفس الحجم بس الناتج مختلف تمامًا، وده معناه إن ضرب المصفوفات مش تبديلي، فمينفعش تبدّل الترتيب.')));
          }
          out.innerHTML = html + extra + ANS('الناتج AB', M('AB =', prod));
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); B.reset(); run(); }, () => { A.clear(); B.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { A.reset(); B.reset(); run(); } };
    }
  });

  /* ---------- 4) المحددات ---------- */
  function joinSigned(terms) {
    let out = '';
    terms.forEach((t, i) => {
      if (i === 0) out = (t.neg ? '\u2212' : '') + t.s;
      else out += (t.neg ? ' \u2212 ' : ' + ') + t.s;
    });
    return out;
  }

  topic({
    id: 'det',
    num: 4,
    title: 'المحددات',
    en: 'Determinants 2×2 & 3×3',
    desc: 'قاعدة ad − bc للمحدد 2×2، والتوسيع في الصف الأول بإشارات متبادلة + − + للمحدد 3×3، وحالة المصفوفة المثلثية.',
    build(host, out) {
      const A = matrixField({ label: 'المصفوفة A', rowsOptions: [2, 3], colsOptions: [2, 3], defaults: [[1, 2, 3], [0, 1, 4], [5, 6, 0]] });
      const sels = A.root.querySelectorAll('select');
      if (sels.length === 2) {
        sels[0].addEventListener('change', () => { A.setSize(A.size().rows, A.size().rows); });
        sels[1].addEventListener('change', () => { A.setSize(A.size().cols, A.size().cols); });
      }
      host.appendChild(A.root);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read();
          const n = a.length;
          if (a[0].length !== n) throw new Error('المحدد بيتحسب لمصفوفة مربعة بس. اختار نفس عدد الصفوف والأعمدة.');
          let html = ST(H('المطلوب') + P('محدد المصفوفة A.') + M('A =', a));

          if (n === 2) {
            const ad = a[0][0].mul(a[1][1]), bc = a[0][1].mul(a[1][0]);
            const d = ad.sub(bc);
            html += ST(H('قاعدة 2×2: det = ad − bc') +
              EQ('det(A) = (' + fs(a[0][0]) + ')(' + fs(a[1][1]) + ') \u2212 (' + fs(a[0][1]) + ')(' + fs(a[1][0]) + ')') +
              EQ('= ' + fs(ad) + ' \u2212 ' + fs(bc) + ' = <b>' + fs(d) + '</b>') +
              P('القطر الأول ناقص القطر التاني.'));
            html += ANS('المحدد', 'det(A) = <b>' + fs(d) + '</b>' +
              (d.isZero() ? ' — والمحدد = 0 يعني المصفوفة <b>شاذة (singular)</b> وملهاش معكوس.' : ' — المحدد ≠ 0 يعني المصفوفة غير شاذة وليها معكوس.'));
            out.innerHTML = html;
            return;
          }

          /* 3×3 */
          const triangularDown = a[1][0].isZero() && a[2][0].isZero() && a[2][1].isZero();
          const triangularUp = a[0][1].isZero() && a[0][2].isZero() && a[1][2].isZero();
          const d = det(a);

          if (triangularDown || triangularUp) {
            const prod = a[0][0].mul(a[1][1]).mul(a[2][2]);
            html += ST(H('مصفوفة مثلثية') +
              P('كل العناصر ' + (triangularDown ? 'تحت' : 'فوق') + ' القطر أصفار، فالمحدد = حاصل ضرب عناصر القطر بس:') +
              EQ('det(A) = (' + fs(a[0][0]) + ')(' + fs(a[1][1]) + ')(' + fs(a[2][2]) + ') = <b>' + fs(prod) + '</b>') +
              (prod.eq(d) ? '' : NT('التحقق بالتوسيع الكامل بيدي نفس الرقم: ' + fs(d) + ' \u2713')));
          } else {
            let minorsRow = '<div class="mrow">';
            const terms1 = [], terms2 = [], terms3 = [];
            for (let j = 0; j < 3; j++) {
              const sub = submatrix(a, 0, j);
              const mv = det2(sub);
              const coef = a[0][j];
              const signNeg = j % 2 === 1;
              const neg = signNeg !== coef.isNeg();
              const mag = coef.abs();
              minorsRow += '<span class="mlabel">M<sub>1' + (j + 1) + '</sub> =</span>' + matHTML(sub);
              terms1.push({ neg: neg, s: (mag.eq(ONE()) ? '' : fs(mag) + '') + '(' + fs(sub[0][0]) + '\u00b7' + fs(sub[1][1]) + ' \u2212 ' + fs(sub[0][1]) + '\u00b7' + fs(sub[1][0]) + ')' });
              terms2.push({ neg: neg, s: (mag.eq(ONE()) ? '' : fs(mag) + '') + '(' + fs(mv) + ')' });
              const tv = coef.mul(mv);
              terms3.push({ neg: signNeg ? !tv.isNeg() && !tv.isZero() : tv.isNeg(), s: fs(tv.abs()) });
            }
            minorsRow += '</div>';
            html += ST(H('التوسيع في الصف الأول') +
              P('الإشارات بالتبادل + − + على الصف الأول:') +
              EQ('det(A) = a<sub>11</sub>M<sub>11</sub> \u2212 a<sub>12</sub>M<sub>12</sub> + a<sub>13</sub>M<sub>13</sub>') +
              minorsRow +
              EQ('= ' + joinSigned(terms1)) +
              EQ('= ' + joinSigned(terms2)) +
              EQ('= ' + joinSigned(terms3) + ' = <b>' + fs(d) + '</b>') +
              NT('الإشارات بالتبادل: + − + على الصف الأول. لو نسيت الإشارة الناتج يطلع غلط.'));
          }
          html += ANS('المحدد', 'det(A) = <b>' + fs(d) + '</b>' +
            (d.isZero() ? ' — المحدد = 0 يعني المصفوفة <b>شاذة (singular)</b> وملهاش معكوس.' : ' — المحدد ≠ 0 يعني المصفوفة غير شاذة وليها معكوس.'));
          out.innerHTML = html;
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); run(); }, () => { A.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { A.reset(); run(); } };
    }
  });

  /* ---------- 5) المينور والمرافق ---------- */
  topic({
    id: 'minors',
    num: 5,
    title: 'المينور والمرافق',
    en: 'Minors & Cofactors',
    desc: 'المينور Mij = محدد المصفوفة بعد حذف الصف i والعمود j، والمرافق Cij = (−1)^(i+j) Mij، وجدول كامل لمصفوفة 3×3.',
    build(host, out) {
      const A = matrixField({ label: 'المصفوفة A', rowsOptions: [2, 3], colsOptions: [2, 3], defaults: [[-3, 2, 1], [4, 5, 6], [2, -3, 1]] });
      const sels = A.root.querySelectorAll('select');
      if (sels.length === 2) {
        sels[0].addEventListener('change', () => { A.setSize(A.size().rows, A.size().rows); });
        sels[1].addEventListener('change', () => { A.setSize(A.size().cols, A.size().cols); });
      }
      host.appendChild(A.root);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read();
          const n = a.length;
          if (a[0].length !== n) throw new Error('المينور والمرافق بيتحسبوا لمصفوفة مربعة بس. خلّي الصفوف = الأعمدة.');
          let html = ST(H('المطلوب') + P('المينور والمرافق لكل عنصر، ومصفوفة المرافقات.') + M('A =', a));
          html += ST(H('القاعدة') +
            P('المينور M<sub>ij</sub> = محدد المصفوفة اللي بتفضل بعد حذف الصف i والعمود j. والمرافق C<sub>ij</sub> = (−1)<sup>i+j</sup> M<sub>ij</sub>.') +
            P('يعني الإشارات بتمشي بالتبادل: ' + (n === 2 ? '+ − / − +' : '+ − + / − + − / + − +')));

          let rows = '';
          const C = cofactorMatrix(a);
          for (let i = 0; i < n; i++) {
            for (let j = 0; j < n; j++) {
              const sub = submatrix(a, i, j);
              rows += '<tr><td>(' + (i + 1) + ',' + (j + 1) + ')</td><td>' + matHTML(sub) + '</td><td>' + fs(det(sub)) + '</td><td>' + ((i + j) % 2 === 0 ? '+' : '\u2212') + '</td><td>' + fs(C[i][j]) + '</td></tr>';
            }
          }
          html += ST(H('الجدول الكامل') +
            '<table class="minors"><thead><tr><th>العنصر</th><th>المصفوفة بعد الحذف</th><th>المينور M</th><th>الإشارة</th><th>المرافق C</th></tr></thead><tbody>' + rows + '</tbody></table>');
          html += ST(H('مصفوفة المرافقات C') + M('C =', C));

          /* تحقق: المحدد من الصف الأول × مرافقاته */
          let sum = Z(), parts = [], vals = [];
          for (let j = 0; j < n; j++) {
            const t = a[0][j].mul(C[0][j]);
            sum = sum.add(t);
            parts.push((a[0][j].isNeg() ? '\u2212' : (j === 0 ? '' : '+ ')) + fs(a[0][j].abs()) + '\u00b7(' + fs(C[0][j]) + ')');
            vals.push(fs(t));
          }
          html += ST(H('تحقق سريع للمحدد') +
            P('عناصر الصف الأول × مرافقاتها:') +
            EQ(parts.join(' ').replace(/\+\s\u2212/g, '\u2212') + ' = ' + vals.join(' + ').replace(/\+ \u2212/g, '\u2212 ') + ' = <b>' + fs(sum) + '</b>') +
            (sum.eq(det(a)) ? P('وده نفس محدد المصفوفة \u2713') : NT('راجع الإشارات.')));
          html += ANS('مصفوفة المرافقات', M('C =', C) + P('والمحدد = ' + fs(det(a))));
          out.innerHTML = html;
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); run(); }, () => { A.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { A.reset(); run(); } };
    }
  });

  /* ---------- 6) المعكوس ---------- */
  topic({
    id: 'inverse',
    num: 6,
    title: 'المعكوس',
    en: 'Inverse',
    desc: 'معكوس 2×2 بالمعادلة (1/det)·[d −b; −c a]، ومعكوس 3×3 بالمرافق مع التحقق A·A⁻¹ = I.',
    build(host, out) {
      const A = matrixField({ label: 'المصفوفة A', rowsOptions: [2, 3], colsOptions: [2, 3], defaults: [[4, 2], [6, -8]] });
      const sels = A.root.querySelectorAll('select');
      if (sels.length === 2) {
        sels[0].addEventListener('change', () => { A.setSize(A.size().rows, A.size().rows); });
        sels[1].addEventListener('change', () => { A.setSize(A.size().cols, A.size().cols); });
      }
      host.appendChild(A.root);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read();
          const n = a.length;
          if (a[0].length !== n) throw new Error('المعكوس لمصفوفة مربعة بس. خلّي الصفوف = الأعمدة.');
          const d = det(a);
          let html = ST(H('المطلوب') + M('A =', a));
          html += ST(H('المحدد') + (n === 2
            ? EQ('det(A) = (' + fs(a[0][0]) + ')(' + fs(a[1][1]) + ') \u2212 (' + fs(a[0][1]) + ')(' + fs(a[1][0]) + ') = <b>' + fs(d) + '</b>')
            : EQ('det(A) = <b>' + fs(d) + '</b>')));

          if (d.isZero()) {
            out.innerHTML = html + NT('المحدد = 0، يعني المصفوفة <b>شاذة (singular)</b> وملهاش معكوس خالص. مفيش حاجة تتحسب بعد كده.');
            return;
          }

          let inv;
          if (n === 2) {
            const swapped = [[a[1][1], a[0][1].neg()], [a[1][0].neg(), a[0][0]]];
            inv = mscale(swapped, ONE().div(d));
            html += ST(H('قاعدة 2×2') +
              P('بنبدّل القطر (a و d)، ونغيّر إشارة العنصرين التانيين (b و c)، ونقسم على المحدد:') +
              EQ('A<sup>\u22121</sup> = (1/det) \u00b7 [ d  \u2212b ; \u2212c  a ]') +
              M('[ d \u2212b ; \u2212c a ] =', swapped) +
              M('A<sup>\u22121</sup> = (1/' + fs(d) + ') \u00b7', swapped) +
              M('A<sup>\u22121</sup> =', inv));
          } else {
            const C = cofactorMatrix(a);
            const adj = mtrans(C);
            inv = mscale(adj, ONE().div(d));
            html += ST(H('مصفوفة المرافقات C') + M('C =', C));
            html += ST(H('المصفوفة المرافقة adj(A) = Cᵀ') + M('adj(A) =', adj));
            html += ST(H('A⁻¹ = (1/det) · adj(A)') +
              M('A<sup>\u22121</sup> = (1/' + fs(d) + ') \u00b7', adj) +
              M('A<sup>\u22121</sup> =', inv));
          }

          const check = mmul(a, inv);
          html += ST(H('التحقق: A · A⁻¹ = I') + M('A =', a) + M('A<sup>\u22121</sup> =', inv) + M('A \u00b7 A<sup>\u22121</sup> =', check) +
            (meq(check, ident(n)) ? P('طلعت مصفوفة الوحدة \u2713 يعني المعكوس صح.') : NT('المفروض تطلع مصفوفة الوحدة — راجع الحساب.')));
          html += ANS('المعكوس', M('A<sup>\u22121</sup> =', inv));
          out.innerHTML = html;
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); run(); }, () => { A.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { A.reset(); run(); } };
    }
  });

  /* ---------- إدخال نظام معادلات مشترك ---------- */
  function systemFields(host, defA, defB) {
    const A = matrixField({ label: 'مصفوفة المعاملات A', rowsOptions: [2, 3], colsOptions: [2, 3], defaults: defA });
    const B = matrixField({ label: 'عمود الأرقام B', rows: defA.length, cols: 1, defaults: defB });
    const sels = A.root.querySelectorAll('select');
    if (sels.length === 2) {
      const sync = () => { const s = A.size(); B.setSize(s.rows, 1); };
      sels[0].addEventListener('change', sync);
      sels[1].addEventListener('change', sync);
    }
    host.appendChild(A.root);
    host.appendChild(B.root);
    return {
      A: A, B: B,
      reset() { A.reset(); B.reset(); },
      clear() { A.clear(); B.clear(); }
    };
  }

  function readSystem(sys) {
    const a = sys.A.read(), b = sys.B.read();
    if (a.length !== a[0].length) throw new Error('عدد الصفوف لازم يساوي عدد الأعمدة في مصفوفة المعاملات (نظام n × n).');
    if (b.length !== a.length) throw new Error('عمود B لازم يكون فيه ' + a.length + ' رقم — قد عدد المعادلات.');
    return { a: a, b: b };
  }

  function equationsHTML(a, b) {
    const n = a.length;
    const vars = VARS.slice(0, n);
    const items = [];
    for (let i = 0; i < n; i++) items.push('<li><span dir="ltr">' + eqText(a[i], b[i][0], vars) + '</span></li>');
    return '<ul class="steps-list">' + items.join('') + '</ul>';
  }

  function rowOpStep(op, mat) {
    STEP_N++;
    return '<div class="step"><span class="step-label">خطوة ' + STEP_N + '</span>' +
      '<div class="op">' + esc(op) + '</div>' + MA('', mat) + '</div>';
  }

  /* ---------- 7) حل الأنظمة بالمعكوس ---------- */
  topic({
    id: 'byinverse',
    num: 7,
    title: 'حل الأنظمة بالمعكوس',
    en: 'Solving by Inverse',
    desc: 'AX = B ⇒ X = A⁻¹B: بنجيب معكوس مصفوفة المعاملات ونضربه في عمود الأرقام، وبعدها نتحقق في كل معادلة.',
    build(host, out) {
      const sys = systemFields(host, [[4, 7], [2, 6]], [[1], [3]]);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const { a, b } = readSystem(sys);
          const n = a.length;
          const vars = VARS.slice(0, n);
          const d = det(a);
          let html = ST(H('النظام') + equationsHTML(a, b) + P('في صورة مصفوفات: AX = B') +
            M('A =', a) + MV('B =', b.map((r) => r[0])) +
            '<div class="mrow"><span class="mlabel">X =</span>' + gridHTML(vars.map((v) => ['<i>' + v + '</i>'])) + '</div>');
          html += ST(H('المحدد') + (n === 2
            ? EQ('det(A) = (' + fs(a[0][0]) + ')(' + fs(a[1][1]) + ') \u2212 (' + fs(a[0][1]) + ')(' + fs(a[1][0]) + ') = <b>' + fs(d) + '</b>')
            : EQ('det(A) = <b>' + fs(d) + '</b>')));

          if (d.isZero()) {
            out.innerHTML = html + NT('المحدد = 0، يعني A شاذة وملهاش معكوس، فطريقة المعكوس مش هتشتغل. النظام ممكن يكون ملهوش حل أو ليه عدد لا نهائي — جرّب موضوع «الاتساق والرتبة».');
            return;
          }

          let inv;
          if (n === 2) {
            const swapped = [[a[1][1], a[0][1].neg()], [a[1][0].neg(), a[0][0]]];
            inv = mscale(swapped, ONE().div(d));
            html += ST(H('معكوس A') +
              EQ('A<sup>\u22121</sup> = (1/det) \u00b7 [ d  \u2212b ; \u2212c  a ]') +
              M('[ d \u2212b ; \u2212c a ] =', swapped) +
              M('A<sup>\u22121</sup> =', inv));
          } else {
            const C = cofactorMatrix(a);
            const adj = mtrans(C);
            inv = mscale(adj, ONE().div(d));
            html += ST(H('مصفوفة المرافقات C') + M('C =', C));
            html += ST(H('المصفوفة المرافقة adj(A) = Cᵀ') + M('adj(A) =', adj));
            html += ST(H('معكوس A') + M('A<sup>\u22121</sup> = (1/' + fs(d) + ') \u00b7 adj(A) =', inv));
          }

          const X = mmul(inv, b);
          const cells = [];
          for (let i = 0; i < n; i++) {
            const row = [];
            const terms = [];
            for (let k = 0; k < n; k++) terms.push('(' + fs(inv[i][k]) + ')(' + fs(b[k][0]) + ')');
            row.push('<span class="calc">' + terms.join('+') + '</span><span class="val">' + fs(X[i][0]) + '</span>');
            cells.push(row);
          }
          html += ST(H('X = A⁻¹B') + M('A<sup>\u22121</sup> =', inv) + MV('B =', b.map((r) => r[0])) +
            gridHTML(cells) + MV('X =', X.map((r) => r[0])));

          const sol = X.map((r, i) => vars[i] + ' = ' + fs(r[0])).join('، ');
          html += ST(H('التحقق') + P('نعوّض بالحل في كل معادلة:') + checkLines(a, X.map((r) => r[0]), b, vars));
          html += ANS('الحل', '<span dir="ltr">' + sol + '</span>');
          out.innerHTML = html;
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { sys.reset(); run(); }, () => { sys.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { sys.reset(); run(); } };
    }
  });

  /* ---------- 8) جاوس ---------- */
  topic({
    id: 'gauss',
    num: 8,
    title: 'الحل بطريقة جاوس',
    en: 'Gauss Elimination',
    desc: 'المصفوفة الموسعة [A|B]، تصفير تحت القطر بعمليات على الصفوف، وبعدين تعويض من تحت لفوق.',
    build(host, out) {
      const sys = systemFields(host, [[2, 1, 1], [1, -2, 3], [3, 2, -2]], [[11], [8], [5]]);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const { a, b } = readSystem(sys);
          const n = a.length;
          const vars = VARS.slice(0, n);
          const aug = a.map((row, i) => row.concat([b[i][0]]));
          let html = ST(H('النظام') + equationsHTML(a, b));
          html += ST(H('المصفوفة الموسعة [A|B]') + P('عمود الأرقام بنحطه جنب مصفوفة المعاملات.') + MA('[A|B] =', aug));

          const res = elimSteps(aug, false);
          html += ST(H('تصفير تحت القطر') + P('بنستخدم عمليات على الصفوف عشان نخلي كل اللي تحت القطر أصفار.'));
          res.steps.forEach((s) => { html += rowOpStep(s.op, s.mat); });
          html += ST(H('الشكل المثلثي') + MA('[A|B] =', res.mat));

          if (res.pivots.length < n) {
            out.innerHTML = html + NT('مش كل الأعمدة بقت لها محور، يعني المصفوفة شاذة (det = 0). النظام مش ليه حل وحيد — شوف موضوع «الاتساق والرتبة».');
            return;
          }

          const x = backSub(res.mat);
          let subHtml = ST(H('التعويض من تحت لفوق'));
          for (let i = n - 1; i >= 0; i--) {
            const label = i === n - 1 ? 'من الصف الأخير' : 'بالتعويض في الصف ' + (i + 1);
            subHtml += '<p class="cap">' + label + '</p>' +
              EQ(eqText(res.mat[i].slice(i, n), res.mat[i][n], vars.slice(i)) + ' \u21d2 <b>' + vars[i] + ' = ' + fs(x[i]) + '</b>');
          }
          html += subHtml;
          html += ST(H('التحقق') + checkLines(a, x, b, vars));
          html += ANS('الحل', '<span dir="ltr">' + x.map((v, i) => vars[i] + ' = ' + fs(v)).join('، ') + '</span>');
          out.innerHTML = html;
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { sys.reset(); run(); }, () => { sys.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { sys.reset(); run(); } };
    }
  });

  /* ---------- 9) جاوس-جوردان ---------- */
  topic({
    id: 'gaussjordan',
    num: 9,
    title: 'الحل بطريقة جاوس-جوردان',
    en: 'Gauss-Jordan',
    desc: 'تكميل التصفير فوق وتحت القطر لحد ما الجزء الشمال يبقى مصفوفة الوحدة، والحل بيبقى في العمود الأخير من غير تعويض.',
    build(host, out) {
      const sys = systemFields(host, [[1, 2], [3, 4]], [[5], [11]]);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const { a, b } = readSystem(sys);
          const n = a.length;
          const vars = VARS.slice(0, n);
          const aug = a.map((row, i) => row.concat([b[i][0]]));
          let html = ST(H('النظام') + equationsHTML(a, b) + MA('[A|B] =', aug));
          html += ST(H('الفرق عن جاوس') + P('بنصفّر فوق وتحت القطر، لحد ما الجزء الشمال يبقى مصفوفة الوحدة. ساعتها الحل بيبقى في العمود الأخير من غير تعويض.'));

          const res = elimSteps(aug, true);
          res.steps.forEach((s, i) => { html += rowOpStep(s.op, s.mat); });
          html += ST(H('الشكل النهائي') + MA('[A|B] =', res.mat));

          if (res.pivots.length < n) {
            out.innerHTML = html + NT('الجزء الشمال مش بقى مصفوفة الوحدة، يعني المصفوفة شاذة (det = 0) والنظام مش ليه حل وحيد — شوف «الاتساق والرتبة».');
            return;
          }

          const x = [];
          for (let i = 0; i < n; i++) x.push(res.mat[i][n]);
          html += ST(H('قراءة الحل من العمود الأخير') +
            P('العمود الأخير بقى هو الحل: ' + x.map((v, i) => '<b>' + vars[i] + ' = ' + fs(v) + '</b>').join('، ') + '.')) ;
          html += ST(H('التحقق') + checkLines(a, x, b, vars));
          html += ANS('الحل', '<span dir="ltr">' + x.map((v, i) => vars[i] + ' = ' + fs(v)).join('، ') + '</span>');
          out.innerHTML = html;
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { sys.reset(); run(); }, () => { sys.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { sys.reset(); run(); } };
    }
  });

  /* ---------- 10) كرايمر ---------- */
  topic({
    id: 'cramer',
    num: 10,
    title: 'الحل بطريقة كرايمر',
    en: "Cramer's Rule",
    desc: 'x = det(Ax)/det(A) — بنستبدل عمود المتغير بعمود الأرقام، ونقسم على محدد المعاملات.',
    build(host, out) {
      const sys = systemFields(host, [[2, 3], [1, -1]], [[7], [1]]);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const { a, b } = readSystem(sys);
          const n = a.length;
          const vars = VARS.slice(0, n);
          const d = det(a);
          let html = ST(H('النظام') + equationsHTML(a, b) + M('A =', a) + MV('B =', b.map((r) => r[0])));
          html += ST(H('محدد المعاملات det(A)') + EQ('det(A) = <b>' + fs(d) + '</b>'));
          if (d.isZero()) {
            out.innerHTML = html + NT('det(A) = 0، فقاعدة كرايمر مش صالحة (القسمة على صفر). النظام إما ملهوش حل أو ليه عدد لا نهائي — شوف «الاتساق والرتبة».');
            return;
          }

          const sol = [];
          for (let j = 0; j < n; j++) {
            const Aj = a.map((row, i) => row.map((v, k) => (k === j ? b[i][0] : v)));
            const dj = det(Aj);
            sol.push(dj.div(d));
            html += ST(H('محدد ' + vars[j] + ': نستبدل عمود ' + vars[j] + ' بعمود الأرقام') +
              M('A<sub>' + vars[j] + '</sub> =', Aj) +
              EQ('det(A<sub>' + vars[j] + '</sub>) = ' + fs(dj) + ' \u21d2 ' + vars[j] + ' = ' + fs(dj) + ' / ' + fs(d) + ' = <b>' + fs(sol[j]) + '</b>'));
          }
          const x = sol;
          html += ST(H('التحقق') + checkLines(a, x, b, vars));
          html += ANS('الحل', '<span dir="ltr">' + x.map((v, i) => vars[i] + ' = ' + fs(v)).join('، ') + '</span>');
          out.innerHTML = html;
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { sys.reset(); run(); }, () => { sys.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { sys.reset(); run(); } };
    }
  });

  /* ---------- 11) الاتساق والرتبة ---------- */
  topic({
    id: 'consistency',
    num: 11,
    title: 'الاتساق والرتبة',
    en: 'Consistency & Rank',
    desc: 'مقارنة rank(A) بـ rank([A|B]): متساويين وبيعادلوا عدد المجاهيل ⇒ حل وحيد، أقل ⇒ عدد لا نهائي، rank(A) أصغر ⇒ مفيش حل.',
    build(host, out) {
      const A = matrixField({ label: 'مصفوفة المعاملات A', rowsOptions: [1, 2, 3], colsOptions: [1, 2, 3], defaults: [[1, 2, 3], [0, 1, 4], [5, 6, 0]] });
      const B = matrixField({ label: 'عمود الأرقام B', rows: 3, cols: 1, defaults: [[14], [10], [11]] });
      const sels = A.root.querySelectorAll('select');
      if (sels.length === 2) {
        const sync = () => { B.setSize(A.size().rows, 1); };
        sels[0].addEventListener('change', sync);
      }
      host.appendChild(A.root);
      host.appendChild(B.root);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read(), b = B.read();
          const m = a.length, n = a[0].length;
          if (b.length !== m) throw new Error('عمود B لازم يكون فيه ' + m + ' رقم — قد عدد المعادلات.');
          const vars = VARS.slice(0, n);
          const aug = a.map((row, i) => row.concat([b[i][0]]));
          let html = ST(H('النظام') + equationsHTML(a, b));
          html += ST(H('المصفوفة الموسعة [A|B]') + MA('[A|B] =', aug));

          const rr = rref(aug);
          const pivA = rr.pivots.filter((c) => c < n);
          const rankA = pivA.length;
          const rankAug = rr.pivots.length;
          html += ST(H('الاختزال لأبسط صورة') + MA('[A|B] ~', rr.R) +
            P('rank(A) = <b>' + rankA + '</b>، و rank([A|B]) = <b>' + rankAug + '</b>، وعدد المجاهيل n = <b>' + n + '</b>.'));

          if (rankA < rankAug) {
            let badRow = '';
            for (let i = 0; i < rr.R.length; i++) {
              const row = rr.R[i];
              let allZero = true;
              for (let j = 0; j < n; j++) if (!row[j].isZero()) allZero = false;
              if (allZero && !row[n].isZero()) {
                badRow = '<li><span dir="ltr">[ ' + row.map((x) => fs(x)).join('  ') + ' ]</span> ⇒ 0 = ' + fs(row[n]) + ' وده مستحيل</li>';
                break;
              }
            }
            html += ST(H('الحكم: مفيش حل (Inconsistent)') +
              P('rank(A) = ' + rankA + ' أصغر من rank([A|B]) = ' + rankAug + '، يعني فيه صف بقى [0 0 0 | رقم] ومستحيل يتحقق:') +
              (badRow ? '<ul class="steps-list">' + badRow + '</ul>' : ''));
            out.innerHTML = html + ANS('الحكم', 'النظام <b>مفيش ليه حل</b> (inconsistent).');
            return;
          }

          if (rankA === n) {
            const x = new Array(n);
            rr.pivots.forEach((c, i) => { if (c < n) x[c] = rr.R[i][n]; });
            html += ST(H('الحكم: حل وحيد') +
              P('rank(A) = rank([A|B]) = ' + rankA + ' = عدد المجاهيل، يبقى فيه <b>حل وحيد</b>:') +
              P(x.map((v, i) => '<b>' + vars[i] + ' = ' + fs(v) + '</b>').join('، ')));
            html += ST(H('التحقق') + checkLines(a, x, b, vars));
            out.innerHTML = html + ANS('الحكم', '<span dir="ltr">' + x.map((v, i) => vars[i] + ' = ' + fs(v)).join('، ') + '</span>');
            return;
          }

          /* عدد لا نهائي: متغيرات حرة */
          const free = [];
          for (let c = 0; c < n; c++) if (rr.pivots.indexOf(c) === -1) free.push(c);
          const ts = free.map((_, k) => 't' + (free.length > 1 ? (k + 1) : ''));
          let solHtml = '<ul class="steps-list">';
          free.forEach((c, k) => { solHtml += '<li><span dir="ltr">' + vars[c] + ' = ' + ts[k] + '</span> (متغير حر)</li>'; });
          rr.pivots.forEach((pc, i) => {
            if (pc >= n) return;
            let s = fs(rr.R[i][n]);
            free.forEach((fc, k) => {
              const coef = rr.R[i][fc];
              if (coef.isZero()) return;
              const mag = coef.abs().eq(ONE()) ? '' : fs(coef.abs());
              s += (coef.isNeg() ? ' \u2212 ' : ' + ') + mag + ts[k];
            });
            solHtml += '<li><span dir="ltr">' + vars[pc] + ' = ' + s + '</span></li>';
          });
          solHtml += '</ul>';
          html += ST(H('الحكم: عدد لا نهائي من الحلول') +
            P('rank(A) = rank([A|B]) = ' + rankA + ' أصغر من عدد المجاهيل n = ' + n + '، يعني فيه <b>' + free.length + '</b> متغير حر والحل بعدد لا نهائي.') +
            solHtml);
          out.innerHTML = html + ANS('الحكم', 'النظام <b>متسق</b> وفيه عدد لا نهائي من الحلول (متغير حر واحد على الأقل).');
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); B.reset(); run(); }, () => { A.clear(); B.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { A.reset(); B.reset(); run(); } };
    }
  });

  /* ---------- أدوات القيم الذاتية ---------- */
  function polyTextFromCoeffs(coeffs, varname) {
    const d = coeffs.length - 1;
    let s = '';
    coeffs.forEach((c, i) => {
      if (c.isZero()) return;
      const pow = d - i;
      const mag = c.abs();
      let core;
      if (pow === 0) core = fs(mag);
      else {
        const vp = pow === 1 ? varname : varname + '<sup>' + pow + '</sup>';
        core = mag.eq(ONE()) ? vp : fs(mag) + vp;
      }
      if (!s) s = (c.isNeg() ? '\u2212' : '') + core;
      else s += (c.isNeg() ? ' \u2212 ' : ' + ') + core;
    });
    return (s || '0') + ' = 0';
  }

  function characteristic(a) {
    const n = a.length;
    if (n === 2) {
      const tr = a[0][0].add(a[1][1]);
      const dt = det2(a);
      return { n: n, coeffs: [ONE(), tr.neg(), dt], tr: tr, dt: dt };
    }
    const tr = a[0][0].add(a[1][1]).add(a[2][2]);
    const m2 = det2([[a[1][1], a[1][2]], [a[2][1], a[2][2]]])
      .add(det2([[a[0][0], a[0][2]], [a[2][0], a[2][2]]]))
      .add(det2([[a[0][0], a[0][1]], [a[1][0], a[1][1]]]));
    const dt = det(a);
    return { n: n, coeffs: [ONE(), tr.neg(), m2, dt.neg()], tr: tr, dt: dt, m2: m2 };
  }

  /* جذور المعادلة المميزة: نسبية دقيقة لو أمكن، وإلا تقريبية */
  function eigenSolve(a) {
    const ch = characteristic(a);
    const n = a.length;
    const roots = [];
    let cs = ch.coeffs.slice();
    let exact = true;
    while (cs.length > 3) {
      const rs = rationalRootsOf(cs);
      if (!rs.length) { exact = false; break; }
      roots.push(rs[0]);
      cs = deflate(cs, rs[0]);
    }
    if (exact && cs.length === 3) {
      const A2 = cs[0], B2 = cs[1], C2 = cs[2];
      const disc = B2.mul(B2).sub(new F(4n).mul(A2).mul(C2));
      const s = ratSqrt(disc);
      if (s) {
        const two = new F(2n).mul(A2);
        roots.push(B2.neg().add(s).div(two));
        roots.push(B2.neg().sub(s).div(two));
      } else exact = false;
    } else if (exact && cs.length === 2) {
      roots.push(cs[1].neg().div(cs[0]));
    }
    if (!exact) return { ch: ch, exact: false, approx: numericRoots(ch.coeffs), roots: [] };

    const uniq = [];
    roots.forEach((r) => { if (!uniq.some((u) => u.eq(r))) uniq.push(r); });
    const pairs = uniq.map((r) => {
      const M = msub(a, mscale(ident(n), r));
      const ns = nullspaceExact(M);
      return { lam: r, vecs: ns.basis, R: ns.R };
    });
    return { ch: ch, exact: true, roots: roots, uniq: uniq, pairs: pairs };
  }

  function floatNullspaceNum(M) {
    const n = M[0].length;
    const a = M.map((r) => r.slice());
    const rows = a.length;
    const pivots = [];
    let r = 0;
    for (let c = 0; c < n && r < rows; c++) {
      let p = r, best = Math.abs(a[r][c]);
      for (let i = r + 1; i < rows; i++) if (Math.abs(a[i][c]) > best) { best = Math.abs(a[i][c]); p = i; }
      if (best < 1e-10) continue;
      const t = a[p]; a[p] = a[r]; a[r] = t;
      const pv = a[r][c];
      for (let j = 0; j < n; j++) a[r][j] /= pv;
      for (let i = 0; i < rows; i++) {
        if (i === r) continue;
        const f = a[i][c];
        if (Math.abs(f) < 1e-10) continue;
        for (let j = 0; j < n; j++) a[i][j] -= f * a[r][j];
      }
      pivots.push(c);
      r++;
    }
    const free = [];
    for (let c = 0; c < n; c++) if (pivots.indexOf(c) === -1) free.push(c);
    return free.map((fcol) => {
      const v = new Array(n).fill(0);
      v[fcol] = 1;
      pivots.forEach((pc, i) => { v[pc] = -a[i][fcol]; });
      return v;
    });
  }

  function fpow(x, k) { let r = ONE(); for (let i = 0; i < k; i++) r = r.mul(x); return r; }

  function symCells(a, lam) {
    return a.map((row, i) => row.map((x, j) => {
      if (i !== j) return esc(fs(x));
      if (!lam) return x.isZero() ? '\u2212\u03bb' : esc(fs(x)) + ' \u2212 \u03bb';
      const v = x.sub(lam);
      return esc(fs(v));
    }));
  }

  /* ---------- 12) القيم والمتجهات الذاتية ---------- */
  topic({
    id: 'eigen',
    num: 12,
    title: 'القيم والمتجهات الذاتية',
    en: 'Eigenvalues & Eigenvectors',
    desc: 'بنحل det(A − λI) = 0 (المعادلة المميزة)، وبعدها نعوّض كل λ في (A − λI)X = 0 عشان نجيب المتجه.',
    build(host, out) {
      const A = matrixField({ label: 'المصفوفة A', rowsOptions: [2, 3], colsOptions: [2, 3], defaults: [[4, 1], [2, 3]] });
      const sels = A.root.querySelectorAll('select');
      if (sels.length === 2) {
        sels[0].addEventListener('change', () => { A.setSize(A.size().rows, A.size().rows); });
        sels[1].addEventListener('change', () => { A.setSize(A.size().cols, A.size().cols); });
      }
      host.appendChild(A.root);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read();
          const n = a.length;
          if (a[0].length !== n) throw new Error('القيم الذاتية لمصفوفة مربعة بس. خلّي الصفوف = الأعمدة.');
          let html = ST(H('المطلوب') + M('A =', a));
          html += ST(H('المعادلة المميزة det(A − λI) = 0') +
            '<div class="mrow">' + '<span class="mlabel">A \u2212 \u03bbI =</span>' + gridHTML(symCells(a)) + '</div>');
          const es = eigenSolve(a);
          const ch = es.ch;
          html += P('نحسب المحدد:') + EQ('det(A \u2212 \u03bbI) = ' + polyTextFromCoeffs(ch.coeffs, '\u03bb'));

          if (!es.exact) {
            html += ST(H('الجذور') + P('المعادلة مش ليها جذور نسبية بسيطة، فالحل هنا تقريبي:') +
              '<ul class="steps-list">' + es.approx.map((r) => '<li>\u03bb \u2248 <b>' + r.toFixed(3) + '</b></li>').join('') + '</ul>' +
              NT('المذكرة بتغطي الحالات اللي جذورها أعداد صحيحة/نسبية. هنا الحساب تقريبي والمتجهات بتتحسب بالأرقام.'));
            const vecHtml = es.approx.map((r) => {
              const M = a.map((row, i) => row.map((x, j) => x.num() - (i === j ? r : 0)));
              const vs = floatNullspaceNum(M);
              return '<li>\u03bb \u2248 ' + r.toFixed(3) + ': X \u2248 ' + vs.map((v) => '(' + v.map((t) => t.toFixed(3)).join(', ') + ')').join(' أو ') + '</li>';
            }).join('');
            out.innerHTML = html + '<ul class="steps-list">' + vecHtml + '</ul>';
            return;
          }

          html += ST(H('حل المعادلة') + P('الجذور:') +
            '<ul class="steps-list">' + es.uniq.map((r, i) => '<li>\u03bb<sub>' + (i + 1) + '</sub> = <b>' + fs(r) + '</b></li>').join('') + '</ul>');

          es.pairs.forEach((p, idx) => {
            const Ml = msub(a, mscale(ident(n), p.lam));
            let s = H('القيمة \u03bb = ' + fs(p.lam)) + M('A \u2212 ' + fs(p.lam) + 'I =', Ml) +
              P('بنحل <span dir="ltr">(A \u2212 \u03bbI)X = 0</span> — والاختزال بيدي:') + M('~', p.R);
            p.vecs.forEach((v, k) => {
              const check = mmul(a, v.map((x) => [x]));
              const lamV = v.map((x) => [x.mul(p.lam)]);
              s += P('المتجه' + (p.vecs.length > 1 ? ' ' + (k + 1) : '') + ': <b>X = (' + v.map((x) => fs(x)).join('، ') + ')</b>') +
                P('تحقق A·X = ' + fs(p.lam) + 'X: <span dir="ltr">(' + check.map((r) => fs(r[0])).join('، ') + ') = (' +
                  lamV.map((r) => fs(r[0])).join('، ') + ')</span> ' + (meq(check, lamV) ? '\u2713' : '\u2717'));
            });
            html += ST(s);
          });

          let checks = '';
          const sumRoots = es.roots.reduce((s2, r) => s2.add(r), Z());
          checks += '<li>مجموع القيم الذاتية لازم يساوي الأثر (trace): <span dir="ltr">' + fs(sumRoots) + ' = ' + fs(ch.tr) + '</span> ' + (sumRoots.eq(ch.tr) ? '\u2713' : '\u2717') + '</li>';
          const prodRoots = es.roots.reduce((s2, r) => s2.mul(r), ONE());
          checks += '<li>حاصل ضربهم لازم يساوي المحدد (det): <span dir="ltr">' + fs(prodRoots) + ' = ' + fs(ch.dt) + '</span> ' + (prodRoots.eq(ch.dt) ? '\u2713' : '\u2717') + '</li>';
          html += ST(H('تحقق سريع') + '<ul class="steps-list">' + checks + '</ul>');

          const ans = es.pairs.map((p) => '\u03bb = ' + fs(p.lam) + ' \u2192 X = (' + p.vecs[0].map((x) => fs(x)).join('، ') + ')').join(' ، ');
          out.innerHTML = html + ANS('القيم والمتجهات', '<span dir="ltr">' + ans + '</span>');
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); run(); }, () => { A.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { A.reset(); run(); } };
    }
  });

  /* ---------- 13) التقطير و Aⁿ ---------- */
  topic({
    id: 'diagonal',
    num: 13,
    title: 'التقطير و Aⁿ',
    en: 'Diagonalization & Powers',
    desc: 'المتجهات الذاتية أعمدة في P، والقيم الذاتية على قطر D، ونتحقق A = P D P⁻¹، وبعدها Aⁿ = P Dⁿ P⁻¹.',
    build(host, out) {
      const A = matrixField({ label: 'المصفوفة A', rowsOptions: [2, 3], colsOptions: [2, 3], defaults: [[4, 1], [2, 3]] });
      const N = numberField('الأس n لحساب Aⁿ', 4, 'عدد صحيح من 1 لـ 12');
      const sels = A.root.querySelectorAll('select');
      if (sels.length === 2) {
        sels[0].addEventListener('change', () => { A.setSize(A.size().rows, A.size().rows); });
        sels[1].addEventListener('change', () => { A.setSize(A.size().cols, A.size().cols); });
      }
      host.appendChild(A.root);
      host.appendChild(N.root);

      function run() {
        STEP_N = 0;
        out.className = 'result';
        try {
          const a = A.read();
          const n = a.length;
          if (a[0].length !== n) throw new Error('التقطير لمصفوفة مربعة بس. خلّي الصفوف = الأعمدة.');
          const nf = N.read();
          if (nf.d !== 1n) throw new Error('الأس n لازم يكون عدد صحيح.');
          const k = Number(nf.n);
          if (k < 1 || k > 12) throw new Error('خلي الأس n بين 1 و12 عشان الأرقام تفضل معقولة.');

          let html = ST(H('المطلوب') + M('A =', a) + P('نقطّر A ونحسب A<sup>' + k + '</sup>.'));
          const es = eigenSolve(a);
          if (!es.exact) {
            out.innerHTML = html + NT('القيم الذاتية هنا مش أعداد نسبية، والتقطير خطوة بخطوة محتاج جذور نسبية. جرّب مصفوفة بقيم ذاتية صحيحة.');
            return;
          }
          html += ST(H('القيم الذاتية والمتجهات الذاتية') +
            '<ul class="steps-list">' +
            es.pairs.map((p) => '<li>\u03bb = <b>' + fs(p.lam) + '</b> \u2192 X = (' + p.vecs.map((v) => v.map((x) => fs(x)).join('، ')).join(') أو (') + ')</li>').join('') +
            '</ul>');

          const cols = [], diag = [];
          es.pairs.forEach((p) => p.vecs.forEach((v) => { cols.push(v); diag.push(p.lam); }));
          if (cols.length < n) {
            out.innerHTML = html + NT('عدد المتجهات المستقلة (' + cols.length + ') أقل من n = ' + n + '، فالمصفوفة <b>مش قابلة للتقطير</b> (ناقصها متجهات مستقلة).');
            return;
          }
          const Pmat = [];
          for (let i = 0; i < n; i++) Pmat.push(cols.map((v) => v[i]));
          const D = zeros(n, n);
          diag.forEach((l, i) => { D[i][i] = l; });
          const dP = det(Pmat);
          if (dP.isZero()) {
            out.innerHTML = html + NT('المتجهات طلعت مش مستقلة (det(P) = 0)، فالتقطير مش ممكن بالمتجهات دي.');
            return;
          }
          const Pinv = mscale(adjugate(Pmat), ONE().div(dP));

          html += ST(H('بناء P و D') +
            P('المتجهات الذاتية بنحطها <b>أعمدة</b> في P، والقيم الذاتية على <b>قطر</b> D بنفس الترتيب.') +
            M('P =', Pmat) + M('D =', D));

          const recon = mmul(mmul(Pmat, D), Pinv);
          html += ST(H('التحقق A = P D P⁻¹') +
            EQ('det(P) = ' + fs(dP)) +
            M('P<sup>\u22121</sup> =', Pinv) +
            M('P D P<sup>\u22121</sup> =', recon) +
            (meq(recon, a) ? P('طلعت نفس A \u2713 يعني التقطير صح.') : NT('مش مطابقة — راجع ترتيب الأعمدة.')));

          const Dn = zeros(n, n);
          diag.forEach((l, i) => { Dn[i][i] = fpow(l, k); });
          const An = mmul(mmul(Pmat, Dn), Pinv);
          html += ST(H('A<sup>' + k + '</sup> = P D<sup>' + k + '</sup> P⁻¹') +
            P('بدل ما نضرب A في نفسها ' + k + ' مرة، بنرفع القطر بس — نفس الناتج بشغل أقل.') +
            M('D<sup>' + k + '</sup> =', Dn) +
            M('P =', Pmat) + M('P<sup>\u22121</sup> =', Pinv) +
            M('A<sup>' + k + '</sup> =', An));

          let trAn = Z();
          for (let i = 0; i < n; i++) trAn = trAn.add(An[i][i]);
          let trLam = Z();
          diag.forEach((l) => { trLam = trLam.add(fpow(l, k)); });
          html += ST(H('تحقق بالأثر') + P('أثر A<sup>' + k + '</sup> لازم يساوي مجموع القيم الذاتية مرفوعة للأس ' + k + ': ' +
            '<span dir="ltr">' + fs(trAn) + ' = ' + fs(trLam) + '</span> ' + (trAn.eq(trLam) ? '\u2713' : '\u2717')));

          out.innerHTML = html + ANS('A<sup>' + k + '</sup>', M('A<sup>' + k + '</sup> =', An) + M('P =', Pmat) + M('D =', D));
        } catch (e) {
          out.innerHTML = ERR(e.message || 'حصل خطأ في الحساب.');
        }
      }

      actionsBar(host, run, () => { A.reset(); N.reset(); run(); }, () => { A.clear(); N.clear(); out.innerHTML = ''; });
      return { auto: run, demo: () => { A.reset(); N.reset(); run(); } };
    }
  });

  /* ===================== 6) تشغيل الواجهة ===================== */

  const nav = document.getElementById('topics');
  const host = document.getElementById('panelHost');
  let curIndex = 0;

  function renderNav() {
    nav.innerHTML = '';
    TOPICS.forEach((t, i) => {
      const b = el('button', 'topic-btn');
      b.type = 'button';
      b.setAttribute('aria-current', i === curIndex ? 'true' : 'false');
      b.innerHTML = '<span class="n">' + t.num + '</span><span class="t">' + esc(t.title) +
        '<span class="en">' + esc(t.en) + '</span></span>';
      b.addEventListener('click', () => selectTopic(i));
      nav.appendChild(b);
    });
  }

  let curApi = null;

  function selectTopic(i, autoRun) {
    curIndex = i;
    renderNav();
    const t = TOPICS[i];
    host.innerHTML = '';
    const panel = el('section', 'panel');
    const head = el('div', 'panel-head');
    head.innerHTML = '<span class="pnum">' + t.num + '</span><div><h2>' + esc(t.title) +
      '</h2><p class="pen">' + esc(t.en) + '</p></div>';
    const desc = el('p', 'pdesc', t.desc);
    const body = el('div', 'panel-body');
    const out = el('div', 'result');
    const foot = el('div', 'foot-note');
    foot.innerHTML = '<span>مذكرة المصفوفات \u2014 BAS012 \u00b7 Engineering Mathematics (2)</span>' +
      '<span>الحساب كله بالكسور الدقيقة</span>';
    panel.appendChild(head);
    panel.appendChild(desc);
    panel.appendChild(body);
    panel.appendChild(out);
    panel.appendChild(foot);
    panel.addEventListener('keydown', (e) => {
      if (e.key === 'Enter' && e.target && e.target.tagName === 'INPUT') {
        const b = panel.querySelector('.btn-primary');
        if (b) { e.preventDefault(); b.click(); }
      }
    });
    host.appendChild(panel);
    curApi = t.build(body, out);
    if (autoRun && curApi && curApi.auto) curApi.auto();
    try { window.scrollTo({ top: 0, behavior: 'auto' }); } catch (err) { window.scrollTo(0, 0); }
  }

  renderNav();
  let start = 0;
  try {
    const params = new URLSearchParams(window.location.search);
    const tp = params.get('t');
    if (tp) {
      const idx = TOPICS.findIndex((x) => x.id === tp || String(x.num) === tp);
      if (idx >= 0) start = idx;
    }
    selectTopic(start, params.get('demo') === '1');
  } catch (err) {
    selectTopic(0, false);
  }
})();
