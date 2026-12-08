// Unfold one event into the five fields compared by the replay harness.
function contractScene(_, t, n) {
  const sample = pick(128), event = sample.events[1];
  const mid = n ? 180 : 500, y = n ? 73 : 79;
  const pos = i => mid + (i - 2) * (n ? 69 : 165);
  let art = txt(mid, n ? 21 : 25, '128   ·   one agreed trace', n ? 16 : 22, C.dim, sans);
  art += path(`M${pos(0)} ${y}H${pos(4)}`, C.dim);
  sample.events.forEach((e, i) => {
    const x = pos(i), store = e.op === 'store', r = n ? 21 : 31;
    const label = e.width === 1 ? hex(e.value) : e.value;
    if (i === 1) art += dot(x, y, r + 9, C.gold, 'opacity=".25"');
    art += (store ? dot(x, y, r, C.mint) : ring(x, y, r, C.mint)) +
      txt(x, y + (n ? 6 : 9), label, n ? 16 : 24, store ? C.bg : C.mint);
  });
  const fields = [['phase', event.phase], ['operation', event.op], ['address', '0x' + hex(event.addr)],
    ['width', event.width + ' B'], ['value', hex(event.value)]];
  fields.forEach(([key, value], i) => {
    const f = span(t, .02 + .045 * i, .24 + .045 * i);
    const a = pos(1), b = pos(i), top = y + (n ? 20 : 31), bottom = n ? 151 : 181;
    art += opacity(path(`M${a} ${top} C${a} ${top + 33} ${b} ${bottom - 33} ${b} ${bottom}`, C.gold, 1.25) +
      txt(b, bottom + (n ? 21 : 30), key, n ? 13 : 19, C.dim, sans) +
      txt(b, bottom + (n ? 44 : 64), value, n ? 15 : 26, C.gold), f);
  });
  return art + opacity(txt(mid, n ? 249 : 306,
    `encode ${sample.put}   ·   decode ${sample.get}   ·   measure ${sample.len}`, n ? 17 : 24, C.ink, sans), span(t, .43, .62));
}

function proofScene(beat, t, n) {
  const sample = pick(128), e = sample.events[1];
  // Retire all concrete values together before generalizing the equation.
  const concrete = 1 - span(t, .49, .55), general = span(t, .56, .64);
  const mid = n ? 180 : 500, y = n ? 128 : 152;
  const s = n ? 43 : 95, dx = n ? 142 : 345;
  const address = '0x' + hex(e.addr);
  let art = txt(mid, n ? 27 : 35, 'load_store_byte', n ? 19 : 28, C.gold);
  for (let i = -2; i <= 2; i++) {
    const x = mid + i * s;
    art += path(`M${x - s/2} ${y - s/2}h${s}v${s}h-${s}Z`, i ? C.line : C.mint, i ? 1 : 2);
    if (i) art += txt(x, y + 6, '···', n ? 15 : 22, C.dim);
  }
  const glyph = (x, py) => opacity(txt(x, py, hex(e.value), n ? 25 : 40, C.mint), concrete) +
      opacity(txt(x, py, 'b', n ? 32 : 52, C.mint, 'class="serif" font-style="italic"'), general);
  const store = span(t, .06, .22), read = span(t, .26, .45);
  const y0 = y - s / 2 - (n ? 21 : 29), y1 = y + (n ? 9 : 14);
  const trail = (x0, x1, p, a, b) => opacity(
    path(`M${x0} ${a}Q${(x0 + x1) / 2} ${Math.min(a,b) - 56} ${x1} ${b}`, C.mint, 1.5) +
    dot(mix(x0,x1,p), mix(mix(a, Math.min(a,b)-56, p), mix(Math.min(a,b)-56, b,p),p), 5, C.mint), Math.sin(Math.PI*p));
  art += trail(mid - dx, mid, store, y0, y1) + trail(mid, mid + dx, read, y1, y0);
  art += txt(mid - dx, y0, 'write', n ? 17 : 25, C.dim, sans) +
    txt(mid + dx, y0, 'read', n ? 17 : 25, C.dim, sans);
  art += glyph(mid - dx, y1) + opacity(glyph(mid, y1), store);
  art += opacity(txt(mid, y + s / 2 + (n ? 27 : 35), address, n ? 18 : 24, C.dim), concrete) +
    opacity(txt(mid, y + s / 2 + (n ? 27 : 35), 'any address a', n ? 17 : 23, C.dim, sans), general);
  art += opacity(glyph(mid + dx, y1), read);
  const equation = text => txt(mid, n ? 253 : 305, text, n ? 18 : 32, C.ink, serif);
  return art + opacity(equation('write 81   →   read 81'), span(t, .36, .43) * concrete) +
    opacity(equation('read₁(write₁(m, a, b), a) = b'), general);
}

// Each column is one checked case. Its height shows its event count.
function limitScene(_, t, n) {
  const {cases, verification: v} = data;
  const mid = n ? 180 : 500, left = n ? 69 : 180, right = n ? 348 : 932;
  let art = txt(mid, n ? 27 : 35, '37 cases × 3 lifts = ' + v.trials + ' trials', n ? 21 : 33, C.ink, serif);
  art += txt(mid, n ? 51 : 62, 'Events per case   ·   gold = direct helper calls', n ? 14 : 19, C.dim, sans);
  v.tiers.forEach((tier, j) => {
    const y = (n ? 101 : 121) + j * (n ? 58 : 64);
    art += txt(left - (n ? 9 : 22), y, tier.split('_')[0].toUpperCase(), n ? 15 : 22, C.dim, 'style="text-anchor:end"');
    art += path(`M${left - 3} ${y}H${right + 4}`);
    cases.forEach((sample, i) => {
      const x = mix(left, right, i / (cases.length - 1));
      const delay = .05 * j + i * .009;
      const h = sample.events.length * (n ? 1 : 1.25) * span(t, delay, delay + .22);
      art += path(`M${x} ${y}v-${h}`, sample.direct ? C.gold : C.mint, n ? 4 : 10);
    });
  });
  return art + opacity(txt(mid, n ? 258 : 303, v.events.toLocaleString('en-US') +
    ' ordered events compared', n ? 17 : 24, C.mint, sans), span(t, .56, .72));
}

// A separate BNIL example proved in Demo.lean, not an edit to the varint run.
function duplicateScene(_, t, n) {
  const mid = n ? 180 : 500, right = n ? 299 : 827;
  const gap = n ? 58 : 142, r = n ? 19 : 28;
  const readX = n ? 216 : 605;
  let art = txt(mid, n ? 23 : 31, 'oneMoreWrite    ·    0x1000', n ? 16 : 24, C.gold);
  for (let i = 0; i < 3; i++) {
    const y = (n ? 69 : 90) + i * (n ? 78 : 89);
    const reveal = span(t, .02 + i * .24, .16 + i * .24);
    let row = path(`M${readX - 2 * gap - r} ${y}H${right - 50}`, C.line, 2);
    for (let j = 2; j > 0; j--) {
      const gone = j > 2 - i, x = readX - j * gap;
      row += (gone ? opacity(ring(x, y, r, C.dim), .32) : dot(x,y,r,C.mint) +
        txt(x, y + (n ? 6 : 9), '81', n ? 17 : 24, C.bg));
    }
    const color = i === 2 ? C.rose : C.mint;
    row += ring(readX, y, r, color) + txt(readX, y + (n ? 6 : 9), i === 2 ? '?' : '81', n ? 17 : 24, color);
    row += txt(right, y + (n ? 6 : 9), i === 2 ? 'trap' : '129', n ? 23 : 36, i === 2 ? color : C.ink, serif);
    art += opacity(row, reveal);
  }
  for (const [i, label] of ['write', 'write', 'read', 'return'].entries()) {
    art += txt(i === 3 ? right : readX + gap * (i - 2), n ? 274 : 325, label, n ? 14 : 19, C.dim, sans);
  }
  return art;
}
