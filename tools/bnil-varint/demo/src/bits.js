// The low seven bits stay in the same byte, even when the carry jumps its flag.
function bitScene(beat, t, narrow) {
  const carry = beat === 'seven' ? 0 : beat === 'carry' ? t : 1;
  const flags = beat === 'flags' ? t : 0;
  const split = span(carry, .35, .45);
  const label = span(flags, .07, .24);
  const hex = span(flags, .37, .47), join = span(flags, .55, .69);
  const mid = narrow ? 180 : 500, y = narrow ? 140 : 162;
  const dx = narrow ? 86 : 160, left = mid - dx, right = mid + dx * split;
  const single = narrow ? 38 : 77, paired = narrow ? 19.5 : 37;
  const w = mix(single, paired, split);
  const h = mix(narrow ? 54 : 86, narrow ? 41 : 63, split);
  const font = w * (narrow ? .84 : .72);
  const top = y - h / 2, bottom = y + h / 2;
  const fade = (s, alpha) => alpha <= 0 ? '' : group(s, `opacity="${alpha}"`);
  const sans = 'class="sans"';
  let svg = '';

  // Show the decimal calculation separately from the marks on the tape.
  const plus = span(carry, 0, .08) - span(carry, .46, .54);
  const resolved = span(carry, .52, .58);
  const size = mix(narrow ? 38 : 56, narrow ? 26 : 43, label);
  const line = narrow ? 49 : 59;
  const x = mid - (plus * 1.5 + label * 7) * size * .6;
  svg += fade(txt(x, line, '127', size), 1 - span(carry, .46, .52));
  svg += fade(txt(mid + (1.25 + .45 * (1 - plus)) * size, line, '+1', size, C.mint), plus);
  svg += fade(txt(x, line, '128', size), resolved);
  svg += fade(txt(mid + 1.2 * size, line, '= 1 × 128 + 0', size), span(flags, .24, .34));

  function bit(x, digit, flag, roll = 0) {
    const c = flag ? C.gold : C.mint;
    const gap = w * .11;
    const pulse = 4 * roll * (1 - roll);
    const glyph = (n, offset) => txt(x, y + font * (.35 + offset * .37), n, font, c);
    return `<rect x="${x - (w - gap) / 2}" y="${top}" width="${w - gap}" height="${h}"
      rx="${w * .12}" fill="${c}" fill-opacity="${.08 + pulse * .22}"
      stroke="${c}" stroke-opacity="${flag ? .85 : .44 + pulse * .5}"/>` +
      fade(glyph(digit, roll), 1 - roll) + fade(glyph('0', roll - 1), roll);
  }

  function brace(a, b, c, caption, alpha) {
    if (alpha <= 0) return;
    const cy = bottom + (narrow ? 11 : 16), cx = (a + b) / 2;
    svg += fade(`<path d="M ${a} ${cy - 5} v5 H${cx - 5} l5 5 5 -5 H${b} v-5"
      stroke="${c}" stroke-opacity=".65" fill="none"/>` +
      (caption ? txt(cx, cy + (narrow ? 28 : 39), caption, narrow ? 15 : 23, c, sans) : ''), alpha);
  }

  // Powers of two appear from right to left, then each 1 rolls over in that order.
  const initial = 1 - span(carry, 0, .07);
  for (let i = 0; i < 7; ++i) {
    const x = right + (3.5 - i) * w;
    const at = .08 + i * .044;
    svg += bit(x, '1', false, span(carry, at, at + .038));
    const a = (beat === 'seven' ? span(t, .04 * i, .04 * i + .13) : 1) * initial;
    svg += fade(txt(x, top - 15 - 8 * (1 - a), 2 ** i, narrow ? 15 : 23, C.dim), a);
  }
  svg += bit(right - 3.5 * w, '0', true);
  brace(right - 3.92 * w, right - 3.08 * w, C.gold, 'stop', initial);
  brace(right - 2.9 * w, right + 3.9 * w, C.mint, '7 data bits', initial);

  // The final hop is wider. Its destination is the lowest place of the new byte.
  const landing = span(carry, .442, .54);
  if (carry > .04 && carry < .56) {
    const step = Math.max(0, Math.min(6, (carry - .096) / .044));
    const u = step % 1;
    const px = mix(right + (3.5 - step) * w, left + 3.5 * paired, landing);
    const arc = 4 * (u * (1 - u) + 2 * landing * (1 - landing));
    const py = mix(bottom + (narrow ? 24 : 36) + arc * (narrow ? 15 : 24), y, span(carry, .49, .54));
    const r = mix(narrow ? 15 : 22, font, landing);
    svg += fade(`<circle cx="${px}" cy="${py}" r="${r * (1 - .33 * landing)}" fill="${C.mint}" fill-opacity=".15"/>` +
      txt(px, py + .35 * r, '1', r, C.mint), span(carry, .04, .08) * (1 - span(carry, .51, .56)));
  }
  for (let i = 0; i < 7; ++i) {
    const at = .51 + i * .012;
    svg += fade(bit(left + (3.5 - i) * w, i ? '0' : '1', false), span(carry, at, at + .06));
  }
  const more = span(carry, .56, .68);
  svg += group(fade(bit(left - 3.5 * w, '1', true), more), `transform="translate(0 ${-25 * (1 - more)})"`);

  for (const [cx, flag, payload, byte] of [[left, 'more', '1', '81'], [mid + dx, 'stop', '0', '00']]) {
    const fx = cx - 3.5 * w;
    svg += fade(`<path d="M${fx} ${top - 6} v-12" stroke="${C.gold}"/>` +
      txt(fx, top - 25, flag, narrow ? 15 : 21, C.gold, sans), more);
    brace(cx - 2.9 * w, cx + 3.9 * w, C.mint, payload, label * (1 - span(flags, .29, .36)));

    // Four bits give one hex digit. Slide the two digits together under each byte.
    const digitSize = narrow ? 32 : 44;
    const baseline = mix(bottom + (narrow ? 51 : 66), narrow ? 256 : 300, join);
    for (let i = 0; i < 2 && join < 1; ++i) {
      const side = i ? 1 : -1;
      const center = cx + side * 2 * w;
      brace(center - 1.9 * w, center + 1.9 * w, C.dim, '', hex * (1 - join));
      const px = mix(center, cx + side * .3 * digitSize, join);
      svg += fade(txt(px, baseline, byte[i], digitSize, C.mint), hex);
    }
    if (join === 1) svg += txt(cx, baseline, byte, digitSize, C.mint);
    brace(cx - 3.9 * w, cx + 3.9 * w, C.dim, '', join);
  }
  svg += fade(txt(mid, narrow ? 253 : 295, 'hex', narrow ? 14 : 19, C.dim, sans), hex);
  return svg;
}
