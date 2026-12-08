// Beat durations in seconds. The story is also readable without JavaScript.
const beats = [];
function add(id, seconds, chapter, title, line, description, draw, actions) {
  const start = beats.length ? beats.at(-1).end : 0;
  beats.push({id, seconds, chapter, title, line, description, draw, actions, start, end: start + seconds});
}
add('puzzle', 7, 'Question',
  'If two programs return the same number, <br>did they really do the <em>same thing?</em>',
  'Imagine two encoders. Both turn 128 into two bytes. <b>What does the return value leave out?</b>',
  'Two possible encoders write bytes in opposite orders, 00 then 81 or 81 then 00. Both return 2.',
  (_, t, n) => puzzle(t, n));
add('seven', 9, 'Bits',
  'How much fits in <em>one byte?</em>',
  'SQLite packs small numbers into fewer bytes. In this variable-length integer, or <b>varint</b>, one bit tells us when to stop.',
  'Seven data bits of weights 64, 32, 16, 8, 4, 2 and 1 add up to 127. A leading zero means stop.', bitScene);
add('carry', 8, 'Bits',
  'Now add <em>one.</em>',
  'Seven ones make 127. The carry skips the reserved bit and starts a new group on the left.',
  'The low seven bits roll over to zero. The carry becomes a one in the next group. Its leading bit is 1, meaning more follows.', bitScene);
add('flags', 9, 'Bits',
  'Two bytes, <em>one number.</em>',
  'Read the gold bits first. <b>1</b> means another byte follows. <b>0</b> means stop. Pair up the four-bit digits to write each byte in hexadecimal.',
  'Ignoring the gold flags leaves 1 times 128 plus 0. The bytes 10000001 and 00000000 are written 81 and 00 in hex.', bitScene);
add('lift', 10, 'Translation',
  'What exactly are we <em>running?</em>',
  'Binary Ninja describes machine code in its intermediate language, <b>BNIL</b>. We import each of three saved views of SQLite into Lean.',
  'Low, medium and high level exports of the same x86-64 routines each become an executable BNIL program in Lean.', projectionScene);
add('emit', 11, 'Translation',
  'One program, <em>three routes.</em>',
  'Lean interprets the program directly. Two translators project it into Sail source we can compile, and LLVM operations that VeIR can interpret.',
  'Each of the three imports takes all three routes. We compare what each execution returns and does to memory.', projectionScene);
