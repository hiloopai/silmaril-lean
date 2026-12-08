// Beat durations in seconds. The story is also readable without JavaScript.
const beats = [];
function add(id, seconds, chapter, title, line, description, draw, actions, prompt) {
  const start = beats.length ? beats.at(-1).end : 0;
  beats.push({id, seconds, chapter, title, line, description, draw, actions, prompt, start, end: start + seconds});
}
add('puzzle', 7, 'Question',
  'If two programs return the same number, <br>did they really do the <em>same thing?</em>',
  'Imagine two encoders. Both leave <b>81&nbsp;00</b> in memory. Both report <b>2</b> bytes. Follow the writes from left to right.',
  'Two possible encoders write bytes in opposite orders, 00 then 81 or 81 then 00. Both return 2.',
  (_, t, n) => puzzle(t, n));
add('seven', 9, 'Bits',
  'How much fits in <em>one byte?</em>',
  'SQLite’s <b>varints</b> give small numbers fewer bytes. Seven bits count. The gold bit says whether to keep reading.',
  'Seven data bits of weights 64, 32, 16, 8, 4, 2 and 1 add up to 127. A leading zero means stop.', bitScene);
add('carry', 8, 'Bits',
  'Now add <em>one.</em>',
  'Seven ones make 127. Add one and they all roll to zero. The carry jumps past the gold bit into a new byte.',
  'The low seven bits roll over to zero. The carry becomes a one in the next group. Its leading bit is 1, meaning more follows.', bitScene);
add('flags', 9, 'Bits',
  'Two bytes, <em>one number.</em>',
  'The flags say <b>more</b>, then <b>stop</b>. The data says <b>1 × 128 + 0</b>. Four bits make one hexadecimal digit.',
  'Ignoring the gold flags leaves 1 times 128 plus 0. The bytes 10000001 and 00000000 are written 81 and 00 in hex.', bitScene);
add('predict', 7, 'Order',
  'Which byte was <em>written first?</em>',
  'Here are the final bytes, in address order. Predict the first write in the recorded SQLite run.',
  'At address 0x1000 is 81. At the next address, 0x1001, is 00. Which came first in time?', traceScene,
  () => {
    for (const byte of pick(128).bytes) action(hex(byte) + ' first', () => {
      const correct = BigInt(pick(128).events[0].value) === BigInt(byte);
      reveal('writes');
      $('story').innerHTML = (correct ? 'You got it. ' : 'A twist! ') + current.line;
    });
  });
add('writes', 8, 'Order',
  'The right byte <em>arrives first.</em>',
  'It’s A from our puzzle. The encoder writes <b>00</b> at the higher address, then <b>81</b> at the lower one.',
  'Two crossed paths connect address order, 81 then 00, to time order, 00 then 81. Each store writes one byte.', traceScene);
add('reads', 10, 'Order',
  'Now read it <em>back.</em>',
  'The decoder reads left to right, then writes <b>128</b> in one eight-byte operation. It returns <b>2</b>, the number of bytes it read.',
  'The decoder reads 81 at 0x1000, reads 00 at 0x1001 and writes the decoded number at 0x2000. Five events in all.', traceScene);
add('lift', 10, 'Routes',
  'What exactly are we <em>running?</em>',
  'Binary Ninja describes machine code in its intermediate language, <b>BNIL</b>. We import each of three saved views of SQLite into Lean.',
  'Low, medium and high level exports of the same x86-64 routines each become an executable BNIL program in Lean.', projectionScene);
add('emit', 11, 'Routes',
  'One program, <em>three routes.</em>',
  'Lean interprets the program directly. Two translators project it into Sail source we can compile, and LLVM operations that VeIR can interpret.',
  'Follow the middle import, MLIL SSA. Each of the three imports takes all three routes. We compare what each execution returns and does to memory.', projectionScene,
  () => action('Compare the emitted stores', showSource));
add('contract', 11, 'Routes',
  'What must <em>agree?</em>',
  'Our test rejects traps. It compares returns, decoded number, bytes, write bounds and <b>every event in order</b>. Other contracts might allow reordering.',
  'All routes must return normally. For 128, encode, decode and measure each return 2. Event 2 is an encoder store at 0x1000 of width one and value 81 hex. Measure touches no memory.', contractScene);
add('scratch', 10, 'Test',
  'From 128 to <em>2⁴⁹.</em>',
  'Eight bytes now, still ending in <b>00</b>. The encoder builds them backwards in <b>scratch</b>, its temporary workbench. What if we erase one read?',
  'Move from 128 to 2 to the power 49. Both encodings end in zero. Of 35 events in the larger case, number 25 reads zero from the scratch area. The three routines return 8, 8 and 8.', scratchScene,
  () => action('Erase one read', () => reveal('drop')));
add('drop', 11, 'Test',
  'Even the <em>byte</em> agrees.',
  'One is a read. The other is a write. The final bytes and returns still match, but the copy fails the test at <b>event 25</b>.',
  'Counterfactual copy only. At event 25, a read from 0x3FF6 now faces a write to 0x1007. Reported returns and final bytes still match.', scratchScene,
  () => {
    action('Restore read', () => step(-1));
    action('Compare rows', () => explore(2n ** 49n, true));
  }, {
    until: .53,
    title: 'Erase <em>one read.</em>',
    line: 'Keep the answer fixed. Remove the last scratch read from the <b>copy</b> and let the next event slide into the gap.',
    description: 'In a counterfactual copy, remove event 25. The recorded trace stays intact. What will the comparison find?'
  });
add('nine', 8, 'Boundary',
  'What if we add <em>one?</em>',
  'At 2⁶³ − 1, encode, decode and measure all return <b>9</b>. The next number needs a 64th bit. Which count will change?',
  'Sixty-three significant bits fill nine groups of seven. The ninth SQLite byte has one more place available.',
  (id, t, n) => wideScene(id, t, n, pick(2n ** 63n - 1n)));
add('ten', 11, 'Boundary',
  'Nine, nine… <em>ten?</em>',
  'All three routes agree. Byte nine holds eight data bits, so <b>8 × 7 + 8 = 64</b>. The length routine still counts groups of seven.',
  'At 2 to the power 63, encode and decode still return 9, while measure returns 10. All three execution routes reproduce this split.',
  (id, t, n) => wideScene(id, t, n, pick(2n ** 63n)));
add('proof', 12, 'Proof',
  'Why does the <em>read</em> work?',
  'Lean proves this for <b>any byte</b>. Read the address just written and you get that byte back. Either byte order has only one position.',
  'Lean proves load_store_byte for any memory, address and byte, in either byte order. An immediate one-byte read at the same address succeeds with that value.', proofScene);
add('duplicate', 12, 'Proof',
  'Can we erase a <em>write?</em>',
  'A separate BNIL program writes <b>81 hex</b> (129) twice or once. Only the trace changes. Skip both writes and the uninitialized read traps.',
  'Lean proves these outcomes for every byte in this program. The example shows hex 81, or 129. Both successful runs return 129 and leave 81 in memory.', duplicateScene);
add('limit', 12, 'Proof',
  'How far can we <em>generalize?</em>',
  'The routes agree here. All could share an error in the lift from machine code. Proving that translation preserves behavior in general is still open.',
  'Each bar counts events in one case. At each lift level we checked 34 public inputs and 3 direct helper calls in gold. These finite comparisons do not prove every translation correct.', limitScene,
  () => action('Explore all 37 cases', () => explore(128)));
