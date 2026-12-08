const total = beats.at(-1).end;
const phone = matchMedia('(max-width: 700px)');
const reduce = matchMedia('(prefers-reduced-motion: reduce)');
const clock = t => Math.floor(t / 60) + ':' + String(Math.floor(t % 60)).padStart(2, '0');
let position = 0, current, caption, running = false, speed = 1, last, frame, stopAt = total;
const chapters = new Map();
for (const beat of beats) {
  if (chapters.has(beat.chapter)) continue;
  const button = document.createElement('button');
  button.dataset.index = String(chapters.size + 1).padStart(2, '0');
  button.textContent = beat.chapter;
  button.onclick = () => seek(beat.start, true);
  $('chapters').append(button);
  chapters.set(beat.chapter, button);
}

function playLabel() {
  const [text, shape] = running ? ['Pause', 'M6 4h4v16H6zM14 4h4v16h-4z'] :
    position >= total ? ['Replay', 'M5 5v6h6M5 11a8 8 0 1 1 2 7'] : ['Play', 'M6 4l13 8-13 8Z'];
  $('play').innerHTML = `<svg aria-hidden="true" viewBox="0 0 24 24"><path d="${shape}"
    fill="${text === 'Replay' ? 'none' : 'currentColor'}"/></svg>${text}`;
}
function render(force = false) {
  const beat = beats.find(b => position < b.end) || beats.at(-1);
  const changed = beat !== current;
  const t = reduce.matches ? 1 : (position - beat.start) / beat.seconds;
  // Withhold the answer until the next event has slid into the gap.
  const text = beat.prompt && t < beat.prompt.until ? beat.prompt : beat;
  if (text !== caption) {
    caption = text;
    $('title').innerHTML = text.title;
    $('story').innerHTML = text.line;
    $('description').textContent = $('title').textContent + ' ' + text.description;
  }
  if (changed) {
    current = beat;
    $('stage').dataset.beat = beat.id;
    $('label').textContent = chapters.get(beat.chapter).dataset.index + '  /  ' + beat.chapter;
    // A keyboard user should land on the answer, never on the document body.
    if ($('actions').contains(document.activeElement)) $('title').focus({preventScroll: true});
    $('actions').replaceChildren();
    if (beat.actions) beat.actions();
    for (const [name, button] of chapters) button.setAttribute('aria-current', name === beat.chapter ? 'step' : 'false');
    $('prev').disabled = beat === beats[0];
    $('next').disabled = beat === beats.at(-1);
  }
  if (changed || force || !reduce.matches) {
    $('stage').setAttribute('viewBox', phone.matches ? '0 0 360 290' : '0 0 1000 330');
    $('stage').innerHTML = beat.draw(beat.id, t, phone.matches);
  }
  $('time').value = position;
  $('time').style.setProperty('--p', position / total * 100 + '%');
  $('time').setAttribute('aria-valuetext', beat.chapter + ', ' + clock(position) + ' of ' + clock(total));
  $('clock').textContent = clock(position) + ' / ' + clock(total);
}
function pause() {
  cancelAnimationFrame(frame);
  running = false;
  playLabel();
}
function tick(now) {
  position = Math.min(stopAt, position + Math.max(0, now - last) * speed / 1000);
  last = now;
  render();
  if (position >= stopAt) pause();
  else frame = requestAnimationFrame(tick);
}
function toggle() {
  if (running) return pause();
  if (position >= total) position = 0;
  stopAt = total;
  running = true;
  playLabel();
  last = performance.now();
  frame = requestAnimationFrame(tick);
}
// Stepping pauses on a legible keyframe. The scrubber can inspect every in-between.
function seek(time, hold = false) {
  const beat = beats.find(b => time < b.end);
  position = hold && beat && beat !== beats[0] ? time + beat.seconds * .8 : time;
  pause();
  render(true);
}
// Answering a prediction while paused plays just its reveal.
function reveal(id) {
  const beat = beats.find(b => b.id === id);
  const resume = running;
  seek(beat.start, !resume && reduce.matches);
  if (!resume && reduce.matches) return;
  toggle();
  if (!resume) stopAt = beat.start + beat.seconds * .8;
}
function step(delta) {
  const beat = beats[beats.indexOf(current) + delta];
  if (beat) seek(beat.start, true);
}
$('time').max = total;
$('time').oninput = e => seek(e.target.valueAsNumber);
$('play').onclick = toggle;
$('prev').onclick = () => step(-1);
$('next').onclick = () => step(1);
$('speed').onclick = () => {
  const rates = [1, 1.5, 2, .75];
  speed = rates[(rates.indexOf(speed) + 1) % rates.length];
  $('speed').textContent = speed + '×';
};
function openDialog(id) {
  pause();
  $(id).showModal();
  $(id).scrollTop = 0;
}
$('notes').onclick = () => openDialog('guide');
// Leave a prediction on screen for as long as its answers have focus.
$('actions').addEventListener('focusin', () => {
  if (running && current.id === 'predict') pause();
});
document.addEventListener('keydown', event => {
  if (document.querySelector('dialog[open]') || event.altKey || event.ctrlKey || event.metaKey) return;
  const range = event.target === $('time');
  const key = event.key;
  if (key === ' ' && event.target.tagName !== 'BUTTON') toggle();
  else if (range) return;
  else if (key === 'ArrowRight') step(1);
  else if (key === 'ArrowLeft') step(-1);
  else if (key === 'Home' || key === 'End') seek(key === 'Home' ? 0 : total);
  else return;
  event.preventDefault();
});
for (const query of [phone, reduce]) query.addEventListener('change', () => render(true));
document.addEventListener('visibilitychange', () => { last = performance.now(); });
render();
playLabel();

function action(label, handler) {
  const button = document.createElement('button');
  button.textContent = label;
  button.onclick = handler;
  $('actions').append(button);
}
