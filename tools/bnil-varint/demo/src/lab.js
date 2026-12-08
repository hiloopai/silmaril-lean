// The explorer reads one representative record per case, never simulated engine streams.
const order = $('sample');
for (const [i, row] of data.cases.entries()) {
  order.add(new Option(row.input + (row.direct ? ' · helper' : ' · public'), i));
}
const verification = data.verification;
$('provenance').textContent = `${verification.engines.join(', ')} agreed across all ${verification.trials} trials.
  Each case shows one shared record from that replay. This page runs no backends.`;
$('source').innerHTML = `<p>Both excerpts implement a store in the low-level lift.
  Each selects a byte by shifting and truncating. One logical access can write several bytes.</p>
  <h3>Sail</h3><p>The loop marks each byte initialized. Then it logs a single event.</p>
  <pre>${esc(data.snippets.sail)}</pre>
  <h3>LLVM operations for VeIR</h3><p>The first store writes the byte. The second marks it initialized.
  The loop continues before the access is logged.</p><pre>${esc(data.snippets.veir)}</pre>`;

function showRecord() {
  const sample = data.cases[order.value];
  const {at, copy, mismatch} = altered(sample);
  const editing = $('alter').checked;
  $('alter').disabled = at < 0;
  $('result').innerHTML = `<p>Encoded <code>${sample.bytes.map(b => hex(b)).join(' ')}</code>
    <br>Decoded <code>${sample.decoded}</code>
    <br>Returned normally · encode ${sample.put} / decode ${sample.get} / measure ${sample.len}</p>`;
  $('analysis').textContent = editing ?
    `First mismatch at event #${mismatch + 1}. The copy omits the final scratch read. All reported results and final bytes stay fixed.` :
    `${sample.events.length} events in time order. ` + (at < 0 ? 'This case uses no scratch memory.' : 'The original record stays intact.');
  $('analysis').classList.toggle('alert', editing);
  const headings = editing ? ['#', 'Recorded', 'Counterfactual'] : ['#', 'Phase', 'Op', 'Addr', 'Size', 'Value'];
  $('events').classList.toggle('paired', editing);
  $('cols').innerHTML = '<tr>' + headings.map(h => `<th scope="col">${h}</th>`).join('') + '</tr>';
  const format = e => [e.phase, e.op === 'store' ? 'write' : 'read', '0x' + hex(e.addr),
    e.width + ' B', hex(e.value, e.width * 2)];
  $('record').innerHTML = sample.events.map((e, i) => {
    const summary = event => {
      const [phase, op, addr, size, value] = format(event);
      return [phase + ' ' + op, addr + ' ' + size, value].join(phone.matches ? '\n' : ' ');
    };
    const paired = editing ? [summary(e), copy[i] ? summary(copy[i]) : 'End of copy'] : format(e);
    return `<tr class="${editing && i === mismatch ? 'mismatch' : ''}"><th scope="row">${i + 1}</th>` +
      paired.map(col => `<td>${esc(col)}</td>`).join('') + '</tr>';
  }).join('');
}
order.onchange = () => { $('alter').checked = false; showRecord(); };
$('alter').onchange = () => {
  showRecord();
  if ($('alter').checked) document.querySelector('.mismatch').scrollIntoView({block: 'center'});
};
function showSource() {
  explore(128);
  $('programs').open = true;
  $('programs').scrollIntoView();
}
function explore(input, edit = false) {
  order.value = data.cases.indexOf(pick(input));
  $('alter').checked = edit;
  $('programs').open = false;
  showRecord();
  openDialog('lab');
  if (edit) document.querySelector('.mismatch').scrollIntoView({block: 'center'});
}
$('explore').onclick = () => {
  const id = current.id;
  const input = {seven: 127, scratch: 2n ** 49n, drop: 2n ** 49n, nine: 2n ** 63n - 1n, ten: 2n ** 63n}[id];
  explore(input ?? 128, id === 'drop');
};
