// Memory is sorted by address. The line below it is sorted by time.
function traceScene(beat, t, n) {
  const row = pick(128);
  const mid = n ? 180 : 500, dx = n ? 86 : 160;
  const addrX = addr => mid + dx * (2 * (addr - 0x1000) - 1);
  const ask = beat === 'predict', read = beat === 'reads';
  const rise = ask ? span(t, .01, .32) : 1;
  const widen = read ? span(t, .02, .21) : 0;
  const y = n ? 65 : 72, ty = n ? 190 : 222;
  const r = n ? 20 : 31;
  const start = n ? 27 : 110, step = n ? 75 : 195;
  let art = '';
  if (rise < 1) art += opacity(bitScene('flags', 1, n), 1 - span(t, 0, .08));
  row.bytes.forEach((byte, i) => {
    const x = addrX(0x1000 + i);
    art += opacity(ring(x, y, r + 7, C.mint), rise) + opacity(
      txt(x, y + r + (n ? 32 : 39), '0x' + (1000 + i), n ? 15 : 21, C.dim), ask ? span(t, .28, .39) : 1);
    art += opacity(txt(x, mix(n ? 256 : 300, y + (n ? 10 : 15), rise), hex(byte),
      n ? 32 : 44, C.mint), ask ? span(t, 0, .075) : 1);
  });
  art += opacity(path(`M${start - 10} ${ty}H${2 * mid - start + 10}m-7 -5l7 5-7 5`, C.dim), .6 * rise);
  if (ask) {
    for (const x of [mid - dx, mid + dx]) {
      art += opacity(ring(x, ty, r, C.dim) + txt(x, ty + 9, '?', n ? 25 : 32, C.gold), rise);
    }
    return art + opacity(txt(mid, ty + r + 35, 'write order →', n ? 16 : 21, C.dim, sans), rise);
  }
  let lines = '', marks = '';
  row.events.forEach((event, i) => {
    if (!read && i > 1) return;
    const isResult = event.addr === 0x2000;
    const value = isResult ? row.decoded : hex(event.value);
    const x = i < 2 ? mix(mid + (2 * i - 1) * dx, start + step * i, widen) : start + step * i;
    const from = isResult ? x : addrX(event.addr);
    const delay = read ? .18 + (i - 2) * .18 : .04 + i * .31;
    const p = read && i < 2 ? 1 : span(t, delay, delay + (read ? .17 : .29));

    const y0 = y + r + (n ? 40 : 50), y1 = ty - r;
    // A cubic joins the selected address to the event's ordinal.
    const d = `M${from} ${y0} C${from} ${(y0 + y1) / 2} ${x} ${(y0 + y1) / 2} ${x} ${y1}`;
    if (!isResult) {
      lines += opacity(path(d, C.mint, 2, `pathLength="1" stroke-dasharray="${p} 1"`), .84 - .55 * widen);
      const py = mix(y0, y1, 1.5 * p * (1 - p) + p ** 3);
      lines += opacity(dot(mix(from, x, ease(p)), py, 5, C.gold), Math.sin(p * Math.PI));
    }
    const a = span(p, .64, 1);
    const store = event.op === 'store';
    const radius = isResult ? r + 6 : r;
    marks += opacity((store ? dot(x, ty, radius, C.mint) : ring(x, ty, radius, C.mint)) +
      txt(x, ty + (n ? 6 : 9), value, n ? 17 : 25, store ? C.bg : C.mint) +
      txt(x, ty + r + (n ? 29 : 34), store ? 'write' : 'read', n ? 15 : 21, C.ink, sans) +
      txt(x, ty + r + (n ? 50 : 60), isResult ? '8 bytes' : '#' + (i + 1), n ? 13 : 17, C.dim), a);
    if (isResult) marks += opacity(txt(x, ty - r - 18, '0x2000', n ? 13 : 20, C.dim), a);
  });
  return art + lines + marks;
}

const scratch = e => e.addr >= 0x3ff6 && e.addr < 0x4000;
// This is replay.py's dropped-event negative test. Compare ordinals after the cut.
function altered(sample) {
  const original = sample.events;
  const at = original.map(scratch).lastIndexOf(true);
  const copy = original.filter((_, i) => i !== at);
  const mismatch = original.findIndex((e, i) => {
    const b = copy[i];
    return !b || ['phase', 'op', 'addr', 'width', 'value'].some(key => e[key] !== b[key]);
  });
  return {at, copy, mismatch};
}

function scratchScene(beat, t, n) {
  const row = pick(2n ** 49n), events = row.events;
  const {at, mismatch, copy} = altered(row);
  const drop = beat === 'drop';
  const cut = drop ? span(t, .07, .29) : 0;
  const close = drop ? span(t, .31, .52) : 0;
  const focus = drop ? span(t, .53, .66) : span(t, .31, .61);
  const mid = n ? 180 : 500;
  const pitch = n ? 9.6 : 25;
  const x = i => mid + (i - (events.length - 1) / 2) * pitch;
  const top = n ? 77 : 87, bottom = n ? 162 : 188;
  const mark = (e, px, y, color) => e.op === 'store' ?
    dot(px, y, pitch * .30, color) : ring(px, y, pitch * .30, color);
  let art = txt(mid, n ? 20 : 24, '2⁴⁹  →  ' + row.bytes.map(b => hex(b)).join(' '), n ? 15 : 22, C.ink);
  for (const [index, y] of [top, bottom].entries()) {
    const edited = index && drop;
    const label = index ? edited ? 'Counterfactual copy' : 'Identical copy' : 'Recorded trace';
    art += txt(x(0), y - (n ? 17 : 22), label, n ? 15 : 21, edited ? C.rose : C.dim,
      sans + ' style="text-anchor:start"');
    art += path(`M${x(0)} ${y}H${x(events.length - 1)}`);
    events.forEach((e, i) => {
      const gone = index && i === at ? cut : 0;
      const shift = index && i > at ? close : 0;
      const col = index && i === mismatch + 1 && close === 1 ? C.rose : scratch(e) ? C.gold : C.mint;
      const p = drop ? 1 : span(t, i * .009, i * .009 + .09);
      art += opacity(mark(e, x(i - shift), y - gone * 18, col), (1 - gone) * p);
    });
  }
  const j = x(mismatch);
  const color = drop && close === 1 ? C.rose : C.gold;
  art += opacity(path(`M${j} ${top - 15}V${top + 13}M${j} ${top + (n ? 39 : 49)}V${bottom + 14}`, color, 1.5, 'stroke-dasharray="3 4"') +
    txt(j, top - 23, '#' + (mismatch + 1), n ? 14 : 19, color), drop ? 1 : focus);
  for (const [i, y] of [top, bottom].entries()) {
    const current = i && close === 1 ? copy[mismatch] : events[mismatch];
    const word = current.op === 'store' ? 'write' : 'read';
    const line = word + ' ' + hex(current.value) + ' · 0x' + hex(current.addr);
    art += opacity(txt(mid, y + (n ? 31 : 39), line, n ? 17 : 25, i ? color : C.gold),
      i && drop ? 1 - cut + focus : drop ? 1 : focus);
  }
  art += txt(mid, n ? 248 : 285, `Returns   ${row.put} / ${row.get} / ${row.len}   ·   both reports`, n ? 16 : 22, C.ink, sans);
  return art + txt(mid, n ? 277 : 319, '● write     ○ read     gold = scratch', n ? 13 : 18, C.dim);
}
