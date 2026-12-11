const { chromium } = require('playwright')
const assert = require('node:assert/strict')
const { execFileSync } = require('node:child_process')

async function run() {
  const browser = await chromium.launch({channel:'chromium'})
  try {
    for (const width of [1280, 390]) {
      const p = await browser.newPage({viewport:{width, height:800}})
      p.setDefaultTimeout(8000)
      await p.goto('http://127.0.0.1:5173')
      const row = p.locator('article').first()
      const name = await row.locator('.title').textContent()
      assert(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth))
      await row.locator(".title").waitFor()
      if (process.env.SHOTS) await p.screenshot({path:process.env.SHOTS + '/' + width + '.png'})
      await row.locator('.title').click()
      await p.waitForSelector('.mark')
      const path = await p.locator('#path').textContent()
      const rev = await p.locator('#revision').textContent()
      const lines = execFileSync('git', ['show', rev + ':' + path], {encoding:'utf8'})
        .replace(/\n$/, '').split('\n')
      assert.deepEqual(await p.locator('dialog .line').allTextContents(), lines)
      assert.deepEqual(await row.locator('.line').allTextContents(),
        await p.locator('.mark').allTextContents())
      await p.click('#close')
      await row.locator('.vote').click()
      await p.reload()
      await p.click('#saved')
      assert.equal(await row.locator('.title').textContent(), name)
      await row.locator('.vote').click()
      await p.click('#feed')
      await row.waitFor()
      for (let i = 0; i < 3; i++) {
        const count = await p.locator('article').count()
        await p.evaluate(() => scrollTo(0, document.body.scrollHeight))
        await p.waitForFunction(n => document.querySelectorAll('article').length > n, count)
      }
      const paths = await p.locator('.meta button:first-child').allTextContents()
      assert.equal(new Set(paths).size, paths.length)
      await p.click('#shuffle')
      await row.waitFor()
      assert.notDeepEqual(await p.locator('.meta button:first-child').allTextContents(), paths.slice(0,10))
      for (const url of ['/.git/config', '/source/HEAD', '/source/' + '0'.repeat(40)])
        assert.equal((await p.request.get(new URL(url,p.url()).href)).status(),404)
      console.log(width, paths.length, path, name)
    }
  } finally {
    await browser.close()
  }
}
run()
