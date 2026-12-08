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

// Widen the interval around the last scratch read, keeping all 35 events in view.
// The byte string and three reported returns remain fixed while the copy changes.
function scratchScene(beat, t, n) {
  const row = pick(2n ** 49n), events = row.events;
  const {at, mismatch, copy} = altered(row);
  const drop = beat === 'drop', intro = drop ? 1 : t;
  const cut = drop ? span(t, .06, .22) : 0;
  const close = drop ? span(t, .36, .53) : 0;
  const gap = cut * (1 - close);
  const zoom = span(intro, .50, .69);
  const mid = n ? 180 : 500, top = n ? 77 : 87, bottom = n ? 162 : 188;

  // Separate the familiar 81 and 00 to make room for the six middle bytes.
  const grow = span(intro, .045, .24), lift = span(intro, .22, .34);
  const places = mix(1, row.bytes.length - 1, grow);
  const stride = n ? 27 : mix(64, 42, lift);
  const size = stride * .6;
  const byteY = mix(n ? 142 : 170, n ? 24 : 30, lift);
  const end = mid + (places + 2.7) * stride / 2;
  const left = end - places * stride;
  let art = opacity(txt(left - stride * 2.1, byteY, '128 →', size, C.dim), 1 - span(intro, .03, .08)) +
    opacity(txt(left - stride * 2.1, byteY, '2⁴⁹ →', size, C.ink), span(intro, .21, .26));
  row.bytes.forEach((byte, i) => {
    const offset = row.bytes.length - i - 1;
    const x = i ? end - stride * offset : left;
    const a = i && offset ? span(places - offset, .82, 1) : 1;
    art += opacity(txt(x, byteY, hex(byte), size, offset ? C.ink : C.mint), a);
  });

  const edge = n ? 16 : 75, center = mid + (n ? 25 : 0);
  const spacing = n ? 31 : 62, last = events.length - 1;
  // Stretch just the two intervals around the selected event. Both rows use
  // the same lens so the newly aligned events are compared at one ordinal.
  function x(i) {
    const px = i < at ? mix(edge, center - spacing, i / (at - 1)) :
      i === at ? center : mix(center + spacing, 2 * mid - edge, (i - at - 1) / (last - at - 1));
    return mix(mix(edge, 2 * mid - edge, i / last), px, zoom);
  }
  const j = x(mismatch), radius = n ? 13 : 20;
  const failed = close === 1, color = failed ? C.rose : C.gold;
  for (const [index, y] of [top, bottom].entries()) {
    const edited = index && drop;
    const label = index ? edited ? 'Counterfactual copy' : 'Identical copy' : 'Recorded trace';
    const labelArt = txt(edge, y - (n ? 17 : 22), label, n ? 15 : 21, edited ? C.rose : C.dim,
      sans + ' style="text-anchor:start"');
    const lineEnd = x(last) - (index ? close * (x(last) - x(last - 1)) : 0);
    art += opacity(labelArt + path(`M${edge} ${y}H${lineEnd}`), span(intro, .34, .41));

    // Break the thread only in the counterfactual. Hold the torn edges apart
    // for a moment before the write and all following events slide left.
    if (index && gap > 0) {
      const r = radius * gap;
      const tear = path(`M${j-r} ${y}h${2*r}`, C.bg, 5) +
        [-1, 1].map(dir => path(`M${j + dir*r} ${y - 7}l${-dir*4} 5 ${dir*5} 4 ${-dir*4} 5`, C.rose, 2)).join('');
      art += group(tear, `data-gap="" opacity="${gap}"`);
    }
    events.forEach((e, i) => {
      const gone = index && i === at ? cut : 0;
      const shift = index && i > at ? close : 0;
      const px = mix(x(i), x(i - 1), shift), py = y - gone * radius * 1.6;
      const next = i === at + 1 && index;
      const expand = i === at ? zoom : next ? span(close, .15, .85) : 0;
      const r = mix(n ? 2.35 : 6, radius, expand);
      const col = next && failed ? C.rose : scratch(e) ? C.gold : C.mint;
      const store = e.op === 'store';
      const bead = store ? dot(px, py, r, col) : ring(px, py, r, col);
      const value = txt(px, py + (n ? 4.5 : 6.5), hex(e.value), n ? 13 : 19, store ? C.bg : col);
      const appear = .34 + i * .005;
      art += opacity(bead + opacity(value, span(expand, .7, 1)), (1 - gone) * span(intro, appear, appear + .07));
    });
  }
  art += opacity(txt(j, top - radius - 8, '#' + (mismatch + 1), n ? 14 : 19, color) +
    path(`M${j} ${top + (n ? 43 : 55)}V${bottom - radius - 4}`, color, 1.5, 'stroke-dasharray="3 4"'), zoom);

  // The two zeroes settle first. Then expose the operation and address.
  for (const [i, y] of [top, bottom].entries()) {
    const event = i && failed ? copy[mismatch] : events[mismatch];
    const word = event.op === 'store' ? 'write' : 'read';
    const detail = word + ' ' + hex(event.value);
    const baseline = y + (n ? 34 : 46);
    const address = drop ? span(t, .64, .73) : 0;
    const slide = drop ? span(t, .56, .64) : 0;
    const show = i && drop ? 1 - span(cut, 0, .87) + span(t, .53, .61) : zoom;
    const font = n ? 16 : 23;
    art += opacity(txt(mid - slide * 2.7 * font, baseline, detail, font, i ? color : C.gold), show);
    art += opacity(txt(mid + 2.7 * font, baseline, '· 0x' + hex(event.addr), font, i ? color : C.gold), address);
    if (i) art += opacity(txt(mid, baseline, 'missing read', font, C.rose), span(gap, .89, 1));
  }
  const counts = `Returns   ${row.put} / ${row.get} / ${row.len}   ·   both reports`;
  return art + opacity(txt(mid, n ? 248 : 285, counts, n ? 16 : 22, C.ink, sans) +
    txt(mid, n ? 277 : 319, '● write     ○ read     gold = scratch', n ? 13 : 18, C.dim), span(intro, .27, .37));
}
