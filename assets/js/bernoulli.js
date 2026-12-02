/*
 * Interactive visualisation of the regions of comparability between X and X'
 * with respect to Y under the Csiszár order (Bernoulli case).
 *
 * JavaScript port of BernoulliVisualisation/BernoulliVisualisation.py.
 * The math functions mirror the Python ones one-to-one; keep them in sync.
 *
 * NB: this file is served as-is (no front matter), so it is not affected by
 * the HTML compression of the Jekyll layout.
 */
(function () {
  "use strict";

  /* ------------------------------------------------------------------ */
  /* Math (same names and logic as the Python script)                    */
  /* ------------------------------------------------------------------ */

  var N_POINTS = 500;
  var X = [];
  for (var i = 0; i < N_POINTS; i++) X.push(i / (N_POINTS - 1));

  function clip(v, lo, hi) {
    return Math.min(Math.max(v, lo), hi);
  }

  function admissibleRBounds(p, q) {
    return [Math.max(0.0, p + q - 1.0), Math.min(p, q)];
  }

  function symmetricTransform(p, q, r) {
    return [1.0 - p, q - r];
  }

  function projectOntoDomain(p, q, r) {
    p = clip(p, 0.0, 1.0);
    var b = admissibleRBounds(p, q);
    return [p, clip(r, b[0], b[1])];
  }

  function computeConvexHull(pp, q, rp) {
    var beta = Math.min(q, 1 - q);
    var alphap = Math.min(pp, 1 - pp);
    if (pp === 0.0 || pp === 1.0 || q === 0.0 || q === 1.0) {
      return [[0, 0], [1, q]];
    }
    if (beta <= pp && pp <= 1 - beta) {
      return [[0, 0], [pp, rp], [1, q], [1 - pp, q - rp]];
    }
    var ps = (alphap * (1 - alphap)) / (2 * beta - alphap);
    var eps = pp < beta ? 1 : -1;
    var rs = ps * q + (eps * ps * (pp * q - rp) * beta) / (alphap * (1 - beta));
    if (pp < beta) {
      return [[0, 0], [pp, rp], [1 - ps, q - rs], [1, q], [1 - pp, q - rp], [ps, rs]];
    }
    return [[0, 0], [ps, rs], [pp, rp], [1, q], [1 - ps, q - rs], [1 - pp, q - rp]];
  }

  function s(p, q, r) {
    var beta = Math.min(q, 1 - q);
    return q - ((1 - beta) * (p * q - r)) / (beta * (1 - p));
  }

  function psig(p, pp, q, rp) {
    var beta = Math.min(q, 1 - q);
    var c = 2 * (1 - beta) * (pp * q - rp);
    return q * p - (c * (1 - p)) / (1 - p + (1 - pp) * (1 - 2 * beta));
  }

  function psid(p, pp, q, rp) {
    var beta = Math.min(q, 1 - q);
    var c = 2 * (1 - beta) * (pp * q - rp);
    return q * p - (c * p) / (p + pp * (1 - 2 * beta));
  }

  /* Upper boundary of the C+ region, evaluated on the array ps. */
  function upperBound(ps, pp, q, rp) {
    if (rp >= q * pp) {
      var t = symmetricTransform(pp, q, rp);
      pp = t[0];
      rp = t[1];
    }
    var out = new Array(ps.length);
    var k, p;
    if (pp === 0.0 || pp === 1.0 || q === 0.0 || q === 1.0 || rp === pp * q) {
      for (k = 0; k < ps.length; k++) out[k] = ps[k] * q;
      return out;
    }
    var beta = Math.min(q, 1 - q);
    var sLeft = s(pp, q, rp);
    var sRight = s(1 - pp, q, q - rp);
    for (k = 0; k < ps.length; k++) {
      p = ps[k];
      // In the Python code the "p >= 1 - beta" mask is applied last,
      // so it takes precedence when both masks hold (q = 1/2).
      if (p >= 1 - beta) {
        out[k] = Math.max(
          Math.min(psid(p, pp, q, rp), sRight * (p - 1) + q, ((q - rp) * (p - 1)) / (1 - pp) + q),
          p + q - 1
        );
      } else if (p <= beta) {
        out[k] = Math.max(Math.min(psig(p, pp, q, rp), sLeft * p, (rp * p) / pp), 0);
      } else {
        out[k] = Math.max(
          Math.max(Math.min(((q - rp) * (p - 1)) / (1 - pp) + q, (rp * p) / pp), 0),
          p + q - 1
        );
      }
    }
    return out;
  }

  /* Point A'' (and whether it exists). */
  function aSecond(pp, q, rp) {
    if (q === 0.0 || q === 1.0 || pp === 0.0 || pp === 1.0 || rp === pp * q) return null;
    if (!(pp <= Math.min(q, 1.0 - q) || pp >= Math.max(q, 1.0 - q))) return null;
    var alphap = Math.min(pp, 1.0 - pp);
    var beta = Math.min(q, 1.0 - q);
    var eps = 0;
    if (pp < beta) eps = 1;
    else if (pp > 1.0 - beta) eps = -1;
    var pB = (alphap * (1.0 - alphap)) / (2 * beta - alphap);
    var rB = q * pB + (eps * pB * (q * pp - rp) * beta) / (alphap * (1.0 - beta));
    return [pB, rB];
  }

  var BernoulliMath = {
    X: X,
    admissibleRBounds: admissibleRBounds,
    symmetricTransform: symmetricTransform,
    projectOntoDomain: projectOntoDomain,
    computeConvexHull: computeConvexHull,
    upperBound: upperBound,
    aSecond: aSecond,
  };

  if (typeof window !== "undefined") window.BernoulliMath = BernoulliMath;
  if (typeof document === "undefined") {
    this.BernoulliMath = BernoulliMath; // headless tests
    return;
  }

  /* ------------------------------------------------------------------ */
  /* Drawing (SVG)                                                       */
  /* ------------------------------------------------------------------ */

  var SVG_NS = "http://www.w3.org/2000/svg";
  var LIM_MIN = -0.03, LIM_MAX = 1.03;
  var M = { left: 62, right: 14, top: 12, bottom: 58 };
  var PLOT = 520; // square plot area, equal aspect like ax.set_aspect("equal")
  var W = M.left + PLOT + M.right;
  var H = M.top + PLOT + M.bottom;

  function sx(x) { return M.left + ((x - LIM_MIN) / (LIM_MAX - LIM_MIN)) * PLOT; }
  function sy(y) { return M.top + ((LIM_MAX - y) / (LIM_MAX - LIM_MIN)) * PLOT; }

  function el(name, attrs, parent) {
    var e = document.createElementNS(SVG_NS, name);
    for (var a in attrs) e.setAttribute(a, attrs[a]);
    if (parent) parent.appendChild(e);
    return e;
  }

  function pointsAttr(pts) {
    var out = [];
    for (var k = 0; k < pts.length; k++) {
      out.push(sx(pts[k][0]).toFixed(2) + "," + sy(pts[k][1]).toFixed(2));
    }
    return out.join(" ");
  }

  /* Polygon equivalent to matplotlib's fill_between(xs, y1, y2). */
  function fillBetweenPoints(xs, y1, y2) {
    var pts = [], k;
    for (k = 0; k < xs.length; k++) pts.push([xs[k], y1[k]]);
    for (k = xs.length - 1; k >= 0; k--) pts.push([xs[k], y2[k]]);
    return pts;
  }

  function fmt(v) { return v.toFixed(2); }

  function init(root) {
    var svg = root.querySelector("svg.bernoulli-plot");
    svg.setAttribute("viewBox", "0 0 " + W + " " + H);

    var clipId = "bernoulli-clip";
    var defs = el("defs", {}, svg);
    var cp = el("clipPath", { id: clipId }, defs);
    el("rect", { x: M.left, y: M.top, width: PLOT, height: PLOT }, cp);

    var g = el("g", { "clip-path": "url(#" + clipId + ")" }, svg);
    var poly = function (color) {
      return el("polygon", {
        fill: color, stroke: color, "stroke-width": 1, "stroke-linejoin": "round",
      }, g);
    };

    var full = poly("lightgray");
    full.setAttribute("points", pointsAttr([[0, 0], [1, 0], [1, 1], [0, 1]]));
    var domain = poly("red");
    var hull = poly("green");
    var fillLow = poly("blue");
    var fillHigh = poly("blue");

    var line = function (dash, width) {
      var a = { fill: "none", stroke: "black", "stroke-width": width || 1.5 };
      if (dash) a["stroke-dasharray"] = dash;
      return el("polyline", a, g);
    };
    var upperLine = line(null, 1.5);
    var lowLine = line(null, 1.5);
    var diagLine = line("1.5 2.5", 1);
    var qLine = line("5 3", 1);
    var oneMinusQLine = line("5 3", 1);

    // Axes frame, ticks and labels
    el("rect", {
      x: M.left, y: M.top, width: PLOT, height: PLOT,
      fill: "none", stroke: "black", "stroke-width": 1,
    }, svg);
    for (var t = 0; t <= 5; t++) {
      var v = t / 5;
      el("line", { x1: sx(v), x2: sx(v), y1: M.top + PLOT, y2: M.top + PLOT + 5, stroke: "black" }, svg);
      el("line", { x1: M.left - 5, x2: M.left, y1: sy(v), y2: sy(v), stroke: "black" }, svg);
      el("text", { x: sx(v), y: M.top + PLOT + 20, "text-anchor": "middle", class: "bv-tick" }, svg)
        .textContent = v.toFixed(1);
      el("text", { x: M.left - 9, y: sy(v) + 5, "text-anchor": "end", class: "bv-tick" }, svg)
        .textContent = v.toFixed(1);
    }
    var xl = el("text", { x: M.left + PLOT / 2, y: H - 10, "text-anchor": "middle", class: "bv-axis" }, svg);
    xl.innerHTML = '<tspan font-style="italic">p</tspan> = ℙ(<tspan font-style="italic">X</tspan> = 1)';
    var yl = el("text", {
      x: 0, y: 0, "text-anchor": "middle", class: "bv-axis",
      transform: "translate(16," + (M.top + PLOT / 2) + ") rotate(-90)",
    }, svg);
    yl.innerHTML = '<tspan font-style="italic">r</tspan> = ℙ(<tspan font-style="italic">X</tspan> = <tspan font-style="italic">Y</tspan> = 1)';

    // Points and their labels
    var marker = function () { return el("circle", { r: 5, fill: "black" }, svg); };
    var label = function (html) {
      var tx = el("text", { class: "bv-label" }, svg);
      tx.innerHTML = html;
      return tx;
    };
    var mA = marker(), mAsym = marker(), mB = marker(), mBsym = marker();
    var lA = label('<tspan font-style="italic">A</tspan>′');
    var lAsym = label('<tspan font-style="italic">h</tspan><tspan font-style="italic" baseline-shift="sub" font-size="75%">q</tspan>(<tspan font-style="italic">A</tspan>′)');
    var lB = label('<tspan font-style="italic">A</tspan>″');
    var lBsym = label('<tspan font-style="italic">h</tspan><tspan font-style="italic" baseline-shift="sub" font-size="75%">q</tspan>(<tspan font-style="italic">A</tspan>″)');

    function place(mk, lb, pt) {
      var visible = pt !== null;
      mk.style.display = lb.style.display = visible ? "" : "none";
      if (!visible) return;
      mk.setAttribute("cx", sx(pt[0]));
      mk.setAttribute("cy", sy(pt[1]));
      // matplotlib: xytext=(6, 5) offset points
      lb.setAttribute("x", sx(pt[0]) + 8);
      lb.setAttribute("y", sy(pt[1]) - 7);
    }

    // Sliders
    var inQ = root.querySelector('input[name="q"]');
    var inP = root.querySelector('input[name="p"]');
    var inR = root.querySelector('input[name="r"]');
    var outQ = root.querySelector('output[for="bv-q"]');
    var outP = root.querySelector('output[for="bv-p"]');
    var outR = root.querySelector('output[for="bv-r"]');
    var title = root.querySelector(".bernoulli-title");

    var state = { q: 0.6, p: 0.5, r: 0.2 };
    var pr = projectOntoDomain(state.p, state.q, state.r);
    state.p = pr[0];
    state.r = pr[1];

    var pending = false;
    function scheduleRedraw() {
      if (pending) return;
      pending = true;
      window.requestAnimationFrame(function () {
        pending = false;
        redraw();
      });
    }

    function syncSliders() {
      var b = admissibleRBounds(state.p, state.q);
      var lo = b[0], hi = b[1];
      if (hi - lo < 1e-9) hi = lo + 1e-9;
      state.r = clip(state.r, lo, hi);
      inQ.value = state.q;
      inP.value = state.p;
      inR.min = lo;
      inR.max = hi;
      inR.value = state.r;
      outQ.textContent = state.q.toFixed(3);
      outP.textContent = state.p.toFixed(3);
      outR.textContent = state.r.toFixed(3);
    }

    function setReference(q, p, r) {
      state.q = clip(q, 0.0, 1.0);
      var pr = projectOntoDomain(p, state.q, r);
      state.p = pr[0];
      state.r = pr[1];
      syncSliders();
      scheduleRedraw();
    }

    function redraw() {
      var q = state.q, pp = state.p, rp = state.r, k;

      domain.setAttribute("points", pointsAttr([[0, 0], [1 - q, 0], [1, q], [q, q]]));
      hull.setAttribute("points", pointsAttr(computeConvexHull(pp, q, rp)));

      var yUp = upperBound(X, pp, q, rp);
      var yLow = X.map(function (x) { return Math.max(x + q - 1, 0); });
      fillLow.setAttribute("points", pointsAttr(fillBetweenPoints(X, yUp, yLow)));

      var n = X.length, xSym = new Array(n), yUpSym = new Array(n), yLowSym = new Array(n);
      for (k = 0; k < n; k++) {
        xSym[k] = 1 - X[n - 1 - k];
        yUpSym[k] = q - yUp[n - 1 - k];
        yLowSym[k] = q - yLow[n - 1 - k];
      }
      fillHigh.setAttribute("points", pointsAttr(fillBetweenPoints(xSym, yUpSym, yLowSym)));

      upperLine.setAttribute("points", pointsAttr(X.map(function (x) { return [x, Math.min(x, q)]; })));
      lowLine.setAttribute("points", pointsAttr(X.map(function (x) { return [x, Math.max(0, x + q - 1)]; })));
      diagLine.setAttribute("points", pointsAttr([[0, 0], [1, q]]));
      qLine.setAttribute("points", pointsAttr([[q, 0], [q, 1]]));
      oneMinusQLine.setAttribute("points", pointsAttr([[1 - q, 0], [1 - q, 1]]));

      var A = [pp, rp];
      place(mA, lA, A);
      place(mAsym, lAsym, symmetricTransform(pp, q, rp));
      var B = aSecond(pp, q, rp);
      place(mB, lB, B);
      place(mBsym, lBsym, B ? symmetricTransform(B[0], q, B[1]) : null);

      var b = admissibleRBounds(pp, q);
      title.innerHTML =
        "<i>q</i> = " + fmt(q) +
        " &nbsp;|&nbsp; <i>A</i>′ = (<i>p</i>′, <i>r</i>′) = (" + fmt(pp) + ", " + fmt(rp) + ")" +
        " &nbsp;|&nbsp; <i>r</i>′ ∈ [" + fmt(b[0]) + ", " + fmt(b[1]) + "]";
    }

    inQ.addEventListener("input", function () { setReference(+inQ.value, +inP.value, state.r); });
    inP.addEventListener("input", function () { setReference(+inQ.value, +inP.value, state.r); });
    inR.addEventListener("input", function () {
      state.r = projectOntoDomain(state.p, state.q, +inR.value)[1];
      outR.textContent = state.r.toFixed(3);
      scheduleRedraw();
    });

    // Drag the reference point A' (mouse, pen or touch)
    function toData(evt) {
      var m = svg.getScreenCTM();
      if (!m) return null;
      var pt = svg.createSVGPoint();
      pt.x = evt.clientX;
      pt.y = evt.clientY;
      var u = pt.matrixTransform(m.inverse());
      if (u.x < M.left || u.x > M.left + PLOT || u.y < M.top || u.y > M.top + PLOT) return null;
      return [
        LIM_MIN + ((u.x - M.left) / PLOT) * (LIM_MAX - LIM_MIN),
        LIM_MAX - ((u.y - M.top) / PLOT) * (LIM_MAX - LIM_MIN),
      ];
    }
    var dragging = false;
    svg.addEventListener("pointerdown", function (evt) {
      var d = toData(evt);
      if (!d) return;
      dragging = true;
      svg.setPointerCapture(evt.pointerId);
      evt.preventDefault();
      setReference(state.q, d[0], d[1]);
    });
    svg.addEventListener("pointermove", function (evt) {
      if (!dragging) return;
      var d = toData(evt);
      if (d) setReference(state.q, d[0], d[1]);
    });
    var stop = function () { dragging = false; };
    svg.addEventListener("pointerup", stop);
    svg.addEventListener("pointercancel", stop);

    syncSliders();
    redraw();
  }

  function boot() {
    var roots = document.querySelectorAll(".bernoulli-visualisation");
    for (var k = 0; k < roots.length; k++) init(roots[k]);
  }
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", boot);
  else boot();
}).call(this);
