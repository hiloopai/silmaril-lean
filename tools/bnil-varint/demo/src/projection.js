// Follow the middle import into a new fork. On a phone the score runs downward.
function projectionScene(beat, t, narrow) {
  const emit = beat === 'emit';
  const [start, a, b, middle, c, d, end] = narrow
    ? [20, 54, 91, 119, 155, 205, 239]
    : [95, 191, 395, 500, 605, 809, 905];
  const at = (s, lane = 0) => narrow ? [180 + lane * 118, s] : [s, 165 + lane * 103];
  const fade = (art, alpha) => alpha <= 0 ? '' : group(art, `opacity="${alpha}"`);
  const label = ([x, y], title, detail, color = C.ink) =>
    (title ? txt(x, y, title, narrow ? 20 : 33, color, 'class="serif"') : '') +
    (detail ? txt(x, y + (narrow ? 19 : 28), detail, narrow ? 14 : 19, C.dim, 'class="sans"') : '');

  // A cubic with linear advance and smoothstep across the lanes. Subdivide at p
  // so the bead and the ink it leaves behind coincide even when seeking back.
  function thread(from, to, p) {
    const xy = (u, v) => from.map((x, i) => mix(x, to[i], i === (narrow ? 1 : 0) ? u : v));
    const curve = q => `M${from} C${xy(q/3, 0)} ${xy(2*q/3, q*q)} ${xy(q, ease(q))}`;
    const [x, y] = xy(p, ease(p));
    const bead = (r, fill, alpha) =>
      `<circle cx="${x}" cy="${y}" r="${r}" fill="${fill}" opacity="${alpha}"/>`;
    const pulse = span(p, 0, .16) * (1 - span(p, .84, 1));
    return `<path d="${curve(1)}" stroke="${C.line}" fill="none"/>
      <path d="${curve(p)}" stroke="${C.mint}" opacity=".72" stroke-width="1.65" fill="none"/>` +
      bead(14, C.gold, .08 * pulse) + bead(8, C.gold, .22 * pulse) +
      bead(narrow ? 2.5 : 3.5, C.mint, 1) + bead(4, C.gold, pulse);
  }

  const forms = [['LLIL', 'Low level'], ['MLIL SSA', 'Medium level'], ['HLIL SSA', 'High level']];
  const routes = [['Lean', 'Interpret'], ['Sail', 'Compile & run'], ['LLVM IR', 'Run in VeIR']];
  const move = emit ? span(t, .115, .26) : 0;
  const time = emit ? 1 : t;
  let lift = label(at(start), 'SQLite', 'x86-64');
  let run = '';
  for (let i = 0; i < 3; i++) {
    const k = i - 1;
    const delay = .025 * i;
    const [left, mid, right, dest] = [b, middle, c, end].map(s => at(s, k));
    const fork = at(a);
    if (move < 1) {
      lift += thread(fork, left, span(time, .03 + delay, .26 + delay));
      lift += fade(label(mid, ...forms[i]), span(time, .17 + delay, .29 + delay));
      lift += thread(right, at(d, k), span(time, .34 + delay, .61 + delay));
      lift += fade(label(dest, k ? 'BNIL' : '', 'in Lean', C.mint), span(time, .53 + delay, .66 + delay));
    }
    if (emit) {
      run += thread(fork, left, span(t, .22 + delay, .40 + delay));
      run += fade(label(mid, ...routes[i]), span(t, .34 + delay, .44 + delay));
      run += thread(right, at(d), span(t, .47 + delay, .67));
    }
  }
  const pos = at(mix(end, start, move));
  const bn = label(pos, 'BNIL', '', C.mint) +
    (emit ? fade(label(pos, '', 'MLIL SSA'), span(t, .09, .115)) : '');
  return fade(lift, emit ? 1 - span(t, .01, .09) : 1) +
    fade(bn, span(time, .555, .685)) + (emit ? fade(run, span(t, .26, .30)) +
      fade(label(at(end), 'Compare', 'observations', C.gold), span(t, .60, .72)) : '');
}
