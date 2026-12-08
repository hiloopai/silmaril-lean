const $ = id => document.getElementById(id);
const data = JSON.parse($('evidence').textContent);
const pick = input => data.cases.find(c => !c.direct && c.input === String(input));
const clamp = x => Math.max(0, Math.min(1, x));
const ease = x => clamp(x) ** 2 * (3 - 2 * clamp(x));
const mix = (a, b, t) => a + (b - a) * t;
const span = (x, a, b) => ease((x - a) / (b - a));
const esc = s => String(s).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;');
const hex = (n, w = 2) => BigInt(n).toString(16).toUpperCase().padStart(w, '0');
const C = {};
for (const key of ['ink', 'dim', 'mint', 'gold', 'rose', 'bg', 'line']) {
  C[key] = getComputedStyle(document.documentElement).getPropertyValue('--' + key).trim();
}
const txt = (x, y, text, size = 18, fill = C.ink, extra = '') =>
  `<text x="${x}" y="${y}" text-anchor="middle" font-size="${size}" fill="${fill}" ${extra}>${esc(text)}</text>`;
const group = (art, extra) => `<g ${extra}>${art}</g>`;
const opacity = (art, a) => a <= 0 ? '' : group(art, `opacity="${a}"`);
const path = (d, color = C.line, width = 1, extra = '') =>
  `<path d="${d}" stroke="${color}" stroke-width="${width}" fill="none" ${extra}/>`;
const dot = (x, y, r, fill, extra = '') =>
  `<circle cx="${x}" cy="${y}" r="${r}" fill="${fill}" ${extra}/>`;
const ring = (x, y, r, c) => dot(x, y, r, C.bg, `stroke="${c}" stroke-width="1.5"`);
const sans = 'class="sans"', serif = 'class="serif"';

// Two possible encoders, drawn as a thought experiment before the measured run.
// The curves meet the same byte values in different orders.
function puzzle(t, narrow) {
  const w = narrow ? 360 : 1000, h = narrow ? 290 : 330;
  const x0 = narrow ? 44 : 117, x1 = w - (narrow ? 39 : 111);
  const cy = h / 2, amp = narrow ? 76 : 86;
  let art = '';
  for (const dir of [-1, 1]) {
    const y = cy + dir * amp;
    const x = u => mix(x0, x1, u);
    const cord = j => {
      const a = dir * j * (narrow ? 1.7 : 3.6);
      return `M${x0} ${cy} C${x(.20)} ${cy + a} ${x(.14)} ${y - a} ${x(.34)} ${y}
        C${x(.46)} ${y + a} ${x(.54)} ${y - a} ${x(.66)} ${y}
        S${x(.90)} ${y + a * 1.6} ${x1} ${y}`;
    };
    for (let j = -10; j <= 10; j++) {
      art += opacity(path(cord(j), C.mint, j ? .85 : 2), j ? .25 - .016 * Math.abs(j) : .9);
    }
    // A time arrow floats between the two operations.
    const arrow = narrow ? 5 : 8;
    art += path(`M${x(.5) - arrow} ${y - arrow}l${arrow} ${arrow}l-${arrow} ${arrow}`, C.mint, 2);
    const p = span(t, .08, .84);
    const signal = span(t,.01,.13) * (1 - span(t,.76,.86));
    art += opacity(path(cord(0), C.ink, 4, `pathLength="1" stroke-linecap="round"
        stroke-dasharray=".013 1" stroke-dashoffset="${-p}"`), signal);
    const r = narrow ? 21 : 33;
    for (const [i, u] of [.34, .66].entries()) {
      const value = i === (dir < 0 ? 0 : 1) ? '00' : '81';
      const pulse = Math.max(0, 1 - 8 * Math.abs(u - p));
      art += dot(x(u), y, r + 7 + pulse * 11, C.mint, `opacity="${.06 + pulse * .17}"`) +
        ring(x(u), y, r, C.mint) + txt(x(u), y + (narrow ? 6 : 10), value, narrow ? 19 : 32, C.mint);
    }
    const ty = y + dir * (narrow ? 41 : 58) + (narrow ? 5 : 6);
    art += txt(x(.5), ty, dir < 0 ? 'A · write order' : 'B · write order', narrow ? 14 : 19, C.dim, sans);
    art += dot(x1, y, r + 9, C.bg) + txt(x1, y + (narrow ? 11 : 20), '2', narrow ? 40 : 71, C.gold, serif);
  }
  art += dot(x0, cy, narrow ? 33 : 62, C.bg) +
    txt(x0, cy + (narrow ? 9 : 17), '128', narrow ? 28 : 57, C.ink, serif) +
    txt(x0, cy + (narrow ? 32 : 50), 'input', narrow ? 14 : 19, C.dim, sans) +
    txt(x1, cy + (narrow ? 5 : 6), 'returns', narrow ? 14 : 19, C.dim, sans);
  return art;
}
