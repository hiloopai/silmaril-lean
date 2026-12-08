// Run with NODE_PATH=$(npm root -g) node test.cjs when Playwright is global.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { pathToFileURL } = require('node:url');
const { chromium } = require('playwright');

async function rehearse(browser, url, phone) {
  const viewport = phone ? { width: 360, height: 740 } : { width: 1366, height: 768 };
  const page = await browser.newPage({
    viewport, offline: true, hasTouch: phone, isMobile: phone,
    reducedMotion: phone ? 'reduce' : 'no-preference',
  });
  const errors = [];
  page.on('pageerror', error => errors.push(error.message));
  page.on('console', msg => { if (msg.type() === 'error') errors.push(msg.text()); });
  page.on('request', req => { if (req.url() !== url) errors.push(req.url()); });
  page.setDefaultTimeout(5000);
  if (!phone) await page.clock.install();
  await page.goto(url);

  const el = selector => page.locator(selector);
  const press = selector => phone ? el(selector).tap() : el(selector).click();
  const beat = () => el('#stage').getAttribute('data-beat');
  const fits = async label => assert.ok(
    await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth),
    `Horizontal overflow at ${viewport.width}px in ${label}`,
  );
  assert.equal(await beat(), 'puzzle');
  await page.keyboard.press('ArrowRight');
  assert.equal(await beat(), 'seven');
  await press('#prev');
  assert.equal(await beat(), 'puzzle');
  const seen = new Set();
  while (true) {
    const id = await beat();
    assert.ok(id && !seen.has(id), `Next did not advance: ${id}`);
    seen.add(id);
    await fits(id);
    if (id === 'limit') break;
    await press('#next');
  }
  for (const id of ['flags', 'writes', 'lift', 'emit', 'drop', 'ten', 'proof']) assert.ok(seen.has(id), id);

  const time = el('#time');
  await time.click(); // Seek to the midpoint of the slider.
  assert.ok(!['limit', 'puzzle'].includes(await beat()));
  await time.press('End');
  assert.equal(await beat(), 'limit');
  await press('#play');
  await page.waitForFunction(() => document.querySelector('#stage').dataset.beat === 'puzzle'
    && document.querySelector('#time').valueAsNumber > 0);
  await press('#play');
  await time.press('Home');
  assert.equal(await time.inputValue(), '0');

  // Use the lesson action itself. Only normal motion passes through the open gap.
  await press('#chapters button:text-is("Test")');
  const stage = el('#stage');
  const gap = el('#stage [data-gap]');
  assert.equal(await beat(), 'scratch');
  const original = await stage.innerHTML();
  const scratch = await stage.textContent();
  assert.match(scratch, /2⁴⁹.*00/s);
  assert.match(scratch, /8 \/ 8 \/ 8/);
  await press('#actions button:text-is("Erase one read")');
  assert.equal(await beat(), 'drop');
  if (!phone) {
    await page.clock.fastForward(3300); // 30% of the 11-second reveal
    assert.ok(await gap.count(), 'The omitted event leaves a gap before the copy shifts');
    assert.match(await el('#title').textContent(), /Erase one read/);
    assert.doesNotMatch(await stage.textContent(), /0x1007/i);
    await page.clock.fastForward(6000);
  }
  assert.equal(await gap.count(), 0);
  assert.match(await el('#title').textContent(), /Even the byte agrees/);
  const reveal = await stage.textContent();
  for (const mark of [/Counterfactual copy/, /#25/, /read 00.*0x3FF6/i, /write 00.*0x1007/i, /8 \/ 8 \/ 8/]) {
    assert.match(reveal, mark);
  }
  await press('#actions button:text-is("Restore read")');
  assert.equal(await beat(), 'scratch');
  assert.equal(await stage.innerHTML(), original, 'Restore the two identical traces');

  await press('#notes');
  await el('#guide').waitFor();
  const guide = await el('#guide').textContent();
  for (const term of ['BNIL', 'Sail', 'VeIR', 'load_store_byte']) assert.ok(guide.includes(term), term);
  await fits('guide');
  await page.keyboard.press('Escape');
  await press('#explore');
  await el('#lab').waitFor();
  const data = JSON.parse(await el('#evidence').textContent());
  assert.deepEqual(data, JSON.parse(fs.readFileSync(path.join(__dirname, 'evidence.json'), 'utf8')));
  assert.equal(data.cases.length, 37);
  // replay.negative_test selects the first eight-byte case.
  assert.equal(data.cases.find(c => c.put === 8).input, String(2n ** 49n));
  assert.equal(data.cases.filter(c => c.direct).length, 3);
  assert.equal(await el('#sample option').count(), 37);
  let checkedDrop = false, checkedMax = false;
  for (const [i, sample] of data.cases.entries()) {
    await el('#sample').selectOption(String(i));
    assert.equal(await el('#record tr').count(), sample.events.length, sample.input);
    if (sample.input === '18446744073709551615') {
      const shown = (await el('#result').textContent()).replace(/[,\s]/g, '');
      assert.ok(shown.includes(sample.input), 'Full unsigned 64-bit result');
      checkedMax = true;
    }
    const at = sample.events.findLastIndex(e => e.op === 'load' && e.addr >= 0x3ff6 && e.addr < 0x4000);
    assert.equal(await el('#alter').isEnabled(), at !== -1);
    if (sample.input === String(2n ** 49n) && !sample.direct) {
      assert.equal(at + 1, 25);
      assert.deepEqual(sample.events.slice(at, at + 2), [
        { phase: 'encode', op: 'load', addr: 0x3ff6, width: 1, value: '0' },
        { phase: 'encode', op: 'store', addr: 0x1007, width: 1, value: '0' },
      ]);
      const before = await el('#record').textContent();
      const result = await el('#result').textContent();
      await el('#alter').check();
      const mismatch = el('#record tr.mismatch');
      assert.equal(await mismatch.count(), 1);
      assert.equal(await mismatch.evaluate(row => row.sectionRowIndex), at);
      assert.match(await mismatch.textContent(), /3FF6.*1007/is);
      assert.equal(await el('#result').textContent(), result);
      await fits('counterfactual');
      await el('#alter').uncheck();
      assert.equal(await el('#record').textContent(), before);
      checkedDrop = true;
    }
    await fits(sample.input);
  }
  assert.ok(checkedDrop && checkedMax);
  await page.keyboard.press('Escape');
  assert.equal(await el('#lab').isVisible(), false);
  assert.deepEqual(errors, []);
  await page.close();
  console.log(`Offline ${viewport.width}px: ${seen.size} beats, 37 cases, scratch mismatch and reset passed`);
}

// Cross the automatic reveal time with an answer focused. Only Enter should
// advance the lesson, even on a small screen with the controls below the art.
async function predict(browser, url) {
  const page = await browser.newPage({ viewport: {width: 320, height: 568}, offline: true });
  await page.clock.install();
  await page.goto(url);
  const el = id => page.locator('#' + id);
  assert.ok(await el('play').evaluate(b => b.getBoundingClientRect().bottom <= innerHeight));
  await page.getByText('Order', {exact: true}).click();
  assert.equal(await el('stage').getAttribute('data-beat'), 'predict');
  await el('play').click();
  await el('explore').focus();
  await page.keyboard.press('Tab');
  assert.equal(await el('play').textContent(), 'Play');
  await page.clock.fastForward(8000);
  assert.equal(await page.evaluate(() => document.activeElement.textContent), '81 first');
  await page.keyboard.press('Tab');
  await page.keyboard.press('Enter');
  assert.equal(await page.evaluate(() => document.activeElement.id), 'title');
  assert.equal(await el('stage').getAttribute('data-beat'), 'writes');
  assert.match(await el('story').textContent(), /You got it/);
  await page.clock.fastForward(8000);
  assert.equal(await el('play').textContent(), 'Play');
  await page.close();
  console.log('Keyboard prediction, focus and reveal passed');
}

async function main() {
  const browser = await chromium.launch(process.env.CHROME ? { executablePath: process.env.CHROME } : { channel: 'chromium' });
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'bnil-'));
  try {
    const file = path.join(dir, 'index.html');
    fs.copyFileSync(path.join(__dirname, 'index.html'), file);
    const url = pathToFileURL(file).href;
    for (const phone of [false, true]) await rehearse(browser, url, phone);
    await predict(browser, url);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
    await browser.close();
  }
}

main().catch(error => { console.error(error); process.exitCode = 1; });
