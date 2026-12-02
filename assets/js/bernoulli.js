/*
 * Interactive comparison of Bernoulli random variables X and X' w.r.t. Y
 * for the Csiszár order (regions C+, C- and non-comparable).
 *
 * JavaScript port of BernoulliVisualisation/BernoulliVisualisation.py.
 * Each math function mirrors the Python function of the same (camelCased)
 * name; keep them in sync when the Python script changes.
 *
 * NB: this file is served as-is (no front matter), so it is not affected by
 * the HTML compression of the Jekyll layout.
 */
(function () {
  "use strict";

  /* ------------------------------------------------------------------ */
  /* Configuration                                                       */
  /* ------------------------------------------------------------------ */

  var N_POINTS = 500;
  var P_GRID = [];
  for (var i = 0; i < N_POINTS; i++) P_GRID.push(i / (N_POINTS - 1));

  var TOL = 1e-9;

  var COLOR_C_PLUS = "blue";
  var COLOR_C_MINUS = "green";
  var COLOR_NON_COMPARABLE = "red";
  var COLOR_OUTSIDE = "lightgray";

  function clip(v, lo, hi) {
    return Math.min(Math.max(v, lo), hi);
  }

  /* ------------------------------------------------------------------ */
  /* Geometry of the admissible domain                                   */
  /* ------------------------------------------------------------------ */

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

  function domainVertices(q) {
    return [[0.0, 0.0], [1.0 - q, 0.0], [1.0, q], [q, q]];
  }

  function lowerBoundary(p, q) {
    return Math.max(p + q - 1.0, 0.0);
  }

  function upperBoundary(p, q) {
    return Math.min(p, q);
  }

  /* ------------------------------------------------------------------ */
  /* Convex hull of a point (region C-)                                  */
  /* ------------------------------------------------------------------ */

  function _secondPoint(p, q, r, sign) {
    var beta = Math.min(q, 1.0 - q);
    var alpha = Math.min(p, 1.0 - p);
    var pSecond = (alpha * (1.0 - alpha)) / (2.0 * beta - alpha);
    var rSecond = pSecond * q + (sign * pSecond * (p * q - r) * beta) / (alpha * (1.0 - beta));
    return [pSecond, rSecond];
  }

  /* Point A'' displayed on the plot, or null if it does not exist. */
  function secondPoint(p, q, r) {
    if (q === 0.0 || q === 1.0 || p === 0.0 || p === 1.0 || r === p * q) return null;
    var beta = Math.min(q, 1.0 - q);
    var sign;
    if (p < beta) sign = 1;
    else if (p > 1.0 - beta) sign = -1;
    else if (p === beta || p === 1.0 - beta) sign = 0;
    else return null;
    return _secondPoint(p, q, r, sign);
  }

  /* Vertices (in order) of the convex hull associated with A = (p, r). */
  function convexHullVertices(p, q, r) {
    if (p === 0.0 || p === 1.0 || q === 0.0 || q === 1.0) {
      return [[0.0, 0.0], [1.0, q]];
    }
    var beta = Math.min(q, 1.0 - q);
    var sym = symmetricTransform(p, q, r);

    if (beta <= p && p <= 1.0 - beta) {
      return [[0.0, 0.0], [p, r], [1.0, q], sym];
    }

    var sign = p < beta ? 1 : -1;
    var second = _secondPoint(p, q, r, sign);
    var secondSym = symmetricTransform(second[0], q, second[1]);

    if (p < beta) {
      return [[0.0, 0.0], [p, r], secondSym, [1.0, q], sym, second];
    }
    return [[0.0, 0.0], second, [p, r], [1.0, q], secondSym, sym];
  }

  /* ------------------------------------------------------------------ */
  /* Region C+                                                           */
  /* ------------------------------------------------------------------ */

  function _s(p, q, r) {
    var beta = Math.min(q, 1.0 - q);
    return q - ((1.0 - beta) * (p * q - r)) / (beta * (1.0 - p));
  }

  function _psiLeft(p, pRef, q, rRef) {
    var beta = Math.min(q, 1.0 - q);
    var c = 2.0 * (1.0 - beta) * (pRef * q - rRef);
    return q * p - (c * (1.0 - p)) / (1.0 - p + (1.0 - pRef) * (1.0 - 2.0 * beta));
  }

  function _psiRight(p, pRef, q, rRef) {
    var beta = Math.min(q, 1.0 - q);
    var c = 2.0 * (1.0 - beta) * (pRef * q - rRef);
    return q * p - (c * p) / (p + pRef * (1.0 - 2.0 * beta));
  }

  /* Upper bound in r of the lower part of C+, evaluated on the array ps. */
  function cPlusUpperBound(ps, pRef, q, rRef) {
    if (rRef >= q * pRef) {
      var t = symmetricTransform(pRef, q, rRef);
      pRef = t[0];
      rRef = t[1];
    }
    var out = new Array(ps.length);
    var k, p;
    if (pRef === 0.0 || pRef === 1.0 || q === 0.0 || q === 1.0 || rRef === pRef * q) {
      for (k = 0; k < ps.length; k++) out[k] = ps[k] * q;
      return out;
    }
    var beta = Math.min(q, 1.0 - q);
    var sLeft = _s(pRef, q, rRef);
    var sRight = _s(1.0 - pRef, q, q - rRef);
    for (k = 0; k < ps.length; k++) {
      p = ps[k];
      // In the Python code the "right" mask is applied after the "left" one,
      // so it takes precedence when both hold (q = 1/2, p = 1/2).
      if (p >= 1.0 - beta) {
        out[k] = Math.max(
          Math.min(
            _psiRight(p, pRef, q, rRef),
            sRight * (p - 1.0) + q,
            ((q - rRef) * (p - 1.0)) / (1.0 - pRef) + q
          ),
          p + q - 1.0
        );
      } else if (p <= beta) {
        out[k] = Math.max(
          Math.min(_psiLeft(p, pRef, q, rRef), sLeft * p, (rRef * p) / pRef),
          0.0
        );
      } else {
        out[k] = Math.max(
          Math.max(Math.min(((q - rRef) * (p - 1.0)) / (1.0 - pRef) + q, (rRef * p) / pRef), 0.0),
          p + q - 1.0
        );
      }
    }
    return out;
  }

  /* True iff A = (p, r) belongs to C+, i.e. A' lies in the convex hull of A. */
  function inCPlus(p, q, r, pRef, rRef, tol) {
    if (tol === undefined) tol = TOL;
    if (q <= 0.0 || q >= 1.0) return false;
    if (Math.abs(pRef * q - rRef) < tol) return true;
    if (r > p * q) {
      var t = symmetricTransform(p, q, r);
      p = t[0];
      r = t[1];
    }
    if (p < tol || p > 1.0 - tol || Math.abs(p * q - r) < tol) return false;

    var v = convexHullVertices(p, q, r);
    var n = v.length, k, area = 0;
    for (k = 0; k < n; k++) {
      var a = v[k], b = v[(k + 1) % n];
      area += a[0] * b[1] - b[0] * a[1];
    }
    var orientation = area > 0 ? 1 : area < 0 ? -1 : 0;
    for (k = 0; k < n; k++) {
      var v0 = v[k], v1 = v[(k + 1) % n];
      var ex = v1[0] - v0[0], ey = v1[1] - v0[1];
      var cross = ex * (rRef - v0[1]) - ey * (pRef - v0[0]);
      if (!(orientation * cross >= -tol * Math.hypot(ex, ey))) return false;
    }
    return true;
  }

  /* Lower part of C+ and its zero-thickness edge (NaN where absent). */
  function cPlusLowerPart(q, pRef, rRef) {
    var rLow = P_GRID.map(function (p) { return lowerBoundary(p, q); });
    var rHigh = cPlusUpperBound(P_GRID, pRef, q, rRef);
    var rEdge = P_GRID.map(function (p, k) {
      var flat = rHigh[k] - rLow[k] < TOL;
      return flat && inCPlus(p, q, rLow[k], pRef, rRef) ? rLow[k] : NaN;
    });
    return { rLow: rLow, rHigh: rHigh, rEdge: rEdge };
  }

  var BernoulliMath = {
    P_GRID: P_GRID,
    admissibleRBounds: admissibleRBounds,
    symmetricTransform: symmetricTransform,
    projectOntoDomain: projectOntoDomain,
    secondPoint: secondPoint,
    convexHullVertices: convexHullVertices,
    cPlusUpperBound: cPlusUpperBound,
    inCPlus: inCPlus,
    cPlusLowerPart: cPlusLowerPart,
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

  /* Path through (xs, ys), broken at NaN values like a matplotlib line. */
  function brokenPath(xs, ys) {
    var d = [], run = [];
    function flush() {
      if (run.length >= 2) d.push("M" + run.join("L"));
      run = [];
    }
    for (var k = 0; k < xs.length; k++) {
      if (isNaN(ys[k])) flush();
      else run.push(sx(xs[k]).toFixed(2) + "," + sy(ys[k]).toFixed(2));
    }
    flush();
    return d.join("");
  }

  /* Polygon equivalent to matplotlib's fill_between(xs, y1, y2). */
  function fillBetweenPoints(xs, y1, y2) {
    var pts = [], k;
    for (k = 0; k < xs.length; k++) pts.push([xs[k], y1[k]]);
    for (k = xs.length - 1; k >= 0; k--) pts.push([xs[k], y2[k]]);
    return pts;
  }

  function reversed(a) { return a.slice().reverse(); }

  /* Marker shapes (centred on 0, 0), roughly matplotlib's "o", "*", "D". */
  var STAR = (function () {
    var pts = [];
    for (var k = 0; k < 10; k++) {
      var rad = k % 2 === 0 ? 8 : 3.4;
      var ang = -Math.PI / 2 + (k * Math.PI) / 5;
      pts.push((rad * Math.cos(ang)).toFixed(2) + "," + (rad * Math.sin(ang)).toFixed(2));
    }
    return pts.join(" ");
  })();
  var DIAMOND = "0,-5.5 5.5,0 0,5.5 -5.5,0";

  function init(root) {
    var svg = root.querySelector("svg.bernoulli-plot");
    svg.setAttribute("viewBox", "0 0 " + W + " " + H);

    var clipId = "bernoulli-clip";
    var defs = el("defs", {}, svg);
    var cp = el("clipPath", { id: clipId }, defs);
    el("rect", { x: M.left, y: M.top, width: PLOT, height: PLOT }, cp);

    // Drawing order matters: each region is painted over the previous one.
    var g = el("g", { "clip-path": "url(#" + clipId + ")" }, svg);
    var poly = function (color) {
      return el("polygon", {
        fill: color, stroke: color, "stroke-width": 1, "stroke-linejoin": "round",
      }, g);
    };

    poly(COLOR_OUTSIDE).setAttribute("points", pointsAttr([[0, 0], [1, 0], [1, 1], [0, 1]]));
    var domainPatch = poly(COLOR_NON_COMPARABLE);
    var cMinusPatch = poly(COLOR_C_MINUS);
    var cPlusLowFill = poly(COLOR_C_PLUS);
    var cPlusHighFill = poly(COLOR_C_PLUS);

    var line = function (dash, width) {
      var a = { fill: "none", stroke: "black", "stroke-width": width };
      if (dash) a["stroke-dasharray"] = dash;
      return el("polyline", a, g);
    };
    var upperBoundaryLine = line(null, 1.5);
    var lowerBoundaryLine = line(null, 1.5);
    var diagonalLine = line("1.5 2.5", 1);
    var qLine = line("5 3", 1);
    var oneMinusQLine = line("5 3", 1);

    // Parts of C+ with zero thickness (e.g. when A' is on the boundary of the
    // domain) lie on the black boundary lines: draw them as blue lines on top.
    var edge = function () {
      return el("path", {
        fill: "none", stroke: COLOR_C_PLUS, "stroke-width": 3.5,
        "stroke-linecap": "butt", "stroke-linejoin": "round",
      }, g);
    };
    var cPlusLowerEdge = edge();
    var cPlusUpperEdge = edge();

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

    // Points: A' (circle), its symmetric (star), A'' and its symmetric (diamonds)
    var refMarker = el("circle", { r: 5, fill: "black" }, svg);
    var refSymMarker = el("polygon", { points: STAR, fill: "black" }, svg);
    var secondMarker = el("polygon", { points: DIAMOND, fill: "black" }, svg);
    var secondSymMarker = el("polygon", { points: DIAMOND, fill: "black" }, svg);
    var refLabel = el("text", { class: "bv-label" }, svg);
    refLabel.innerHTML = '<tspan font-style="italic">A</tspan>′';

    function place(mk, pt) {
      mk.style.display = pt ? "" : "none";
      if (!pt) return;
      if (mk.tagName === "circle") {
        mk.setAttribute("cx", sx(pt[0]));
        mk.setAttribute("cy", sy(pt[1]));
      } else {
        mk.setAttribute("transform", "translate(" + sx(pt[0]).toFixed(2) + "," + sy(pt[1]).toFixed(2) + ")");
      }
    }

    // Sliders
    var inQ = root.querySelector('input[name="q"]');
    var inP = root.querySelector('input[name="p"]');
    var inR = root.querySelector('input[name="r"]');
    var outQ = root.querySelector('output[for="bv-q"]');
    var outP = root.querySelector('output[for="bv-p"]');
    var outR = root.querySelector('output[for="bv-r"]');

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

    function showValues() {
      outQ.textContent = state.q.toFixed(2);
      outP.textContent = state.p.toFixed(2);
      outR.textContent = state.r.toFixed(2);
    }

    // Adapt the range of the r' slider to the admissible bounds.
    function syncSliders() {
      var b = admissibleRBounds(state.p, state.q);
      var lo = b[0], hi = Math.max(b[1], b[0] + TOL);
      state.r = clip(state.r, lo, hi);
      inQ.value = state.q;
      inP.value = state.p;
      inR.min = lo;
      inR.max = hi;
      inR.value = state.r;
      showValues();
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
      var q = state.q, pRef = state.p, rRef = state.r;

      domainPatch.setAttribute("points", pointsAttr(domainVertices(q)));
      cMinusPatch.setAttribute("points", pointsAttr(convexHullVertices(pRef, q, rRef)));

      // The upper part of C+ is the image of the lower part by the symmetric
      // transform (p, r) -> (1 - p, q - r).
      var part = cPlusLowerPart(q, pRef, rRef);
      var pSym = reversed(P_GRID).map(function (p) { return 1.0 - p; });
      var qMinus = function (a) { return reversed(a).map(function (r) { return q - r; }); };
      cPlusLowFill.setAttribute("points", pointsAttr(fillBetweenPoints(P_GRID, part.rHigh, part.rLow)));
      cPlusHighFill.setAttribute("points", pointsAttr(fillBetweenPoints(pSym, qMinus(part.rHigh), qMinus(part.rLow))));
      cPlusLowerEdge.setAttribute("d", brokenPath(P_GRID, part.rEdge));
      cPlusUpperEdge.setAttribute("d", brokenPath(pSym, qMinus(part.rEdge)));

      upperBoundaryLine.setAttribute("points", pointsAttr(P_GRID.map(function (p) { return [p, upperBoundary(p, q)]; })));
      lowerBoundaryLine.setAttribute("points", pointsAttr(P_GRID.map(function (p) { return [p, lowerBoundary(p, q)]; })));
      diagonalLine.setAttribute("points", pointsAttr([[0, 0], [1, q]]));
      qLine.setAttribute("points", pointsAttr([[q, 0], [q, 1]]));
      oneMinusQLine.setAttribute("points", pointsAttr([[1 - q, 0], [1 - q, 1]]));

      place(refMarker, [pRef, rRef]);
      place(refSymMarker, symmetricTransform(pRef, q, rRef));
      var second = secondPoint(pRef, q, rRef);
      place(secondMarker, second);
      place(secondSymMarker, second ? symmetricTransform(second[0], q, second[1]) : null);

      // matplotlib: xytext=(6, 5) offset points
      refLabel.setAttribute("x", sx(pRef) + 8);
      refLabel.setAttribute("y", sy(rRef) - 7);
    }

    // As in the Python script, moving one slider keeps the exact current
    // values of the others (the browser snaps the thumbs to the 0.01 grid).
    inQ.addEventListener("input", function () { setReference(+inQ.value, state.p, state.r); });
    inP.addEventListener("input", function () { setReference(state.q, +inP.value, state.r); });
    inR.addEventListener("input", function () {
      state.r = projectOntoDomain(state.p, state.q, +inR.value)[1];
      showValues();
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
