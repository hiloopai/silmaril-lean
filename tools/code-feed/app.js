const $ = selector => document.querySelector(selector)
const main = $('main'), more = $('#more'), dialog = $('dialog')
const bookmarks = new Set(JSON.parse(localStorage.getItem('silmaril-saved') || '[]'))
let stream, view

async function get(url, optional = false) {
  const response = await fetch(url)
  if (optional && response.status === 404) return null
  if (!response.ok) throw Error(response.status)
  return response.json()
}

function element(tag, cls, text = '') {
  const node = document.createElement(tag)
  node.className = cls
  node.textContent = text
  return node
}

function paint(pre, lines, start, selected) {
  const code = element('code', '')
  const tokens = /(--.*|\/-.*)|("(?:\\.|[^"\\])*"|\b\d+\b)|(\b(?:def|structure|theorem|lemma|class|abbrev|inductive|private|public|noncomputable|where|deriving|match|with|if|then|else|let|do|return|by|fun|have|exact|intro|cases|simp|rw)\b|:=|=>|→|∀)|\b[A-Z]\w*/g
  lines.forEach((line, i) => {
    const n = start + i
    const row = element('span', 'line')
    row.dataset.n = n
    if (selected && n >= selected.start && n < selected.start + selected.lines.length)
      row.classList.add('mark')
    let offset = 0
    for (const m of line.matchAll(tokens)) {
      row.append(line.slice(offset, m.index),
        element('span', m[1] ? 'comment' : m[2] ? 'literal' : m[3] ? 'kw' : 'type', m[0]))
      offset = m.index + m[0].length
    }
    row.append(line.slice(offset))
    code.append(row)
  })
  pre.replaceChildren(code)
}

async function openSource(item) {
  const pre = $('dialog pre')
  $('#path').textContent = item.path
  dialog.showModal()
  pre.textContent = ' Loading source…'
  const request = dialog.request = {}
  try {
    const lines = await get('/source/' + item.id)
    if (!dialog.open || request !== dialog.request) return
    paint(pre, lines, 1, item)
    pre.scrollLeft = 0
    pre.scrollTop = pre.querySelector('.mark').offsetTop - pre.offsetTop - pre.clientHeight / 4
  } catch {
    if (request === dialog.request) pre.textContent = ' Could not load source. Close and try again.'
  }
}
$('#close').onclick = () => dialog.close()

function count() {
  $('#saved').textContent = 'saved (' + bookmarks.size + ')'
}

function card(item, rank) {
  const article = element('article', '')
  const section = element('section', '')
  const vote = element('button', 'vote', '▲')
  const save = element('button', '')
  function update() {
    const on = bookmarks.has(item.id)
    vote.setAttribute('aria-pressed', on)
    vote.title = on ? 'Remove from saved' : 'Save snippet'
    vote.setAttribute('aria-label', vote.title)
    save.textContent = on ? 'unsave' : 'save'
  }
  article.refresh = update
  update()
  save.onclick = vote.onclick = () => {
    if (!bookmarks.delete(item.id)) bookmarks.add(item.id)
    localStorage.setItem('silmaril-saved', JSON.stringify([...bookmarks]))
    count()
    update()
    if (view !== stream) showSaved()
  }
  const title = element('button', 'title', item.name)
  const meta = element('div', 'meta')
  const source = element('button', '', 'view source')
  const path = element('button', '', item.path)
  title.onclick = path.onclick = source.onclick = () => openSource(item)
  meta.append(path, ' | lines ' + item.start + '–' + (item.start + item.lines.length - 1),
    ' | ', source, ' | ', save)
  const pre = element('pre', '')
  pre.tabIndex = 0
  paint(pre, item.lines, item.start)
  section.append(title, element('span', 'kind', ' (' + item.kind + ')'), meta, pre)
  article.append(element('span', 'rank', rank + '.'), vote, section)
  return article
}

function status() {
  more.disabled = view.busy || view.next === null
  more.textContent = view.busy ? 'Loading…' : view.error ? 'Load failed · retry'
    : view.next !== null ? 'More' : view === stream ? 'End of feed · shuffle to start again'
    : bookmarks.size ? 'End of saved snippets' : 'Use ▲ or save to keep a snippet here.'
}

async function loadMore() {
  const page = view
  if (page.busy || page.next === null) return
  page.busy = true
  page.error = false
  status()
  try {
    let items, next
    if (page.ids) {
      const ids = page.ids.slice(page.next, page.next + 10)
      items = await Promise.all(ids.map(id => get('/item/' + id, true)))
      items.forEach((item, i) => {
        if (!item) bookmarks.delete(ids[i])
      })
      localStorage.setItem('silmaril-saved', JSON.stringify([...bookmarks]))
      count()
      next = page.next + 10 < page.ids.length ? page.next + 10 : null
    } else {
      const data = await get('/feed/' + page.seed + '/' + page.next)
      $('#revision').textContent = data.revision
      items = data.items
      next = data.next
    }
    for (const item of items.filter(Boolean))
      page.list.append(card(item, page.list.childElementCount + 1))
    page.next = next
  } catch {
    page.error = true
  }
  page.busy = false
  if (page === view) {
    status()
    requestAnimationFrame(check)
  }
}

function check() {
  if (!view.error && more.getBoundingClientRect().top <= innerHeight + 600) loadMore()
}

function show(page) {
  if (view) view.y = scrollY
  view = page
  main.replaceChildren(page.list)
  if (page === stream) for (const row of page.list.children) row.refresh()
  $('#feed').setAttribute('aria-current', page === stream)
  $('#saved').setAttribute('aria-current', page !== stream)
  status()
  scrollTo(0, page.y || 0)
  check()
}

function fresh(seed) {
  stream = {seed, next:0, list:element('div', '')}
  show(stream)
}

function showSaved() {
  show({ids:[...bookmarks].reverse(), next:0, list:element('div', '')})
}

$('#saved').onclick = showSaved
$('#feed').onclick = () => show(stream)
$('#home').onclick = () => { show(stream); scrollTo(0, 0) }
$('#shuffle').onclick = () => fresh(Math.floor(Math.random() * 1e9))
more.onclick = loadMore
count()
fresh(1)
window.addEventListener("scroll", check, {passive:true})
window.addEventListener("resize", check)
new ResizeObserver(check).observe(main)
