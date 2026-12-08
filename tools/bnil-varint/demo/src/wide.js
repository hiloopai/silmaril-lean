// Each mark is a payload position. The two routines partition the same 64
// positions from the right, where the codec's last byte has room for eight.
function wideScene(beat, t, narrow, sample) {
  const next = beat === 'ten';
  const u = next ? t : 0;
  const W = narrow ? 360 : 1000;
  const left = narrow ? 18 : 82;
  const pitch = (W - 2 * left) / 64;
  const h = narrow ? 22 : 27;
  const top = narrow ? 98 : 106;
  const bottom = narrow ? 218 : 242;
  const x = i => left + (i + .5) * pitch;
  const sans = 'class="sans"';
  const show = (markup, a) => a <= 0 ? '' : group(markup, `opacity="${a}"`);
  const rise = span(u, .06, .20);
  const size = narrow ? 30 : 46, head = narrow ? 35 : 44;
  const powerX = W / 2 - (narrow ? 100 : 154);
  const serif = 'class="serif"';
  let svg = txt(powerX, head, '2⁶³', size, C.ink, serif);
  svg += show(txt(powerX + size * 1.4, head, '− 1', size, C.ink, serif), 1 - rise);
  const countX = W / 2 + (narrow ? 59 : 92);
  const caption = bits => txt(countX, head - 4, bits + ' significant bits', narrow ? 16 : 23, C.mint, sans);
  svg += show(caption(63), 1 - rise) + show(caption(64), rise);

  function row(y, measure) {
    const size = narrow ? 16 : 22;
    const label = y - (narrow ? 15 : 18);
    const count = (s, color) => txt(W - left, label, s, size, color, 'style="text-anchor:end"');
    const reveal = span(u, .50, .63);
    svg += txt(left, label, measure ? 'Measure' : 'Encode / decode', size, C.ink, sans + ' style="text-anchor:start"');
    if (measure) {
      svg += show(count(`${next ? Math.ceil(63 / 7) : sample.len} groups`, C.mint), 1 - rise);
      svg += show(count('? groups', C.dim), rise - reveal);
      svg += show(count(`${sample.len} groups`, C.gold), reveal);
    } else {
      svg += count(`${sample.put} / ${sample.get} bytes`, C.mint);
    }

    const fill = measure ? span(u, .38, .51) : span(u, .15, .27);
    // Brackets count capacity in the first row and significant bits in the second.
    const lengths = measure ? [1, ...Array(9).fill(7)] : [...Array(8).fill(7), 8];
    let i = 0;
    for (const k of lengths) {
      const extra = k === 1, emphasis = extra || k === 8;
      const center = extra ? left : x(i + (k - 1) / 2);
      const radius = extra ? (narrow ? 5 : 10) : k * pitch / 2 - (narrow ? 2 : 5);
      const color = extra ? C.gold : emphasis ? C.mint : C.dim;
      const base = y + h + (narrow ? 5 : 8);
      const line = `<path d="M${center - radius} ${base} q0 4 4 4 h${radius * 2 - 8} q4 0 4 -4" fill="none" stroke="${color}" opacity="${emphasis ? 1 : .65}"/>`;
      const number = txt(center, base + (narrow ? 23 : 29), k, narrow ? 14 : 19, color);
      const start = (64 - i - k) * .006 + (measure ? .19 : .09);
      svg += show(line + number, extra ? fill : next ? 1 : span(t, start, start + .12));

      // The first slot is padding at 2⁶³−1. At 2⁶³ it fills in both rows.
      for (let j = 0; j < k; ++j) {
        const start = (63 - i - j) * .006 + (measure ? .1 : 0);
        const drawn = next ? 1 : span(t, start, start + .12);
        const light = i + j ? 1 : fill;
        const width = pitch * .49;
        const position = center + (j - (k - 1) / 2) * pitch * .87;
        const ink = extra ? C.gold : C.mint;
        svg += `<rect x="${position - width / 2}" y="${y + (1 - drawn) * h}" width="${width}" height="${drawn * h}"
          rx="${width / 3}" stroke="${ink}" stroke-opacity="${extra ? light : .5}"
          fill="${ink}" fill-opacity="${light * .88}"/>`;
      }
      i += k;
    }
  }
  row(top, false);
  row(bottom, true);

  // Carry the new leading place from one grouping into the other.
  const travel = span(u, .23, .45);
  if (travel > 0 && travel < 1) {
    const pulse = 4 * travel * (1 - travel);
    const cx = left + .89 * pitch * (1 - travel) - (narrow ? 14 : 43) * pulse;
    const cy = top + (bottom - top) * travel + h / 2;
    svg += show(`<circle cx="${cx}" cy="${cy}" r="${narrow ? 3 : 6}" fill="${C.gold}"/>`, pulse);
  }
  return svg;
}
