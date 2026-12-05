// ---------- start ----------
// Every view has registered itself by now (explore.rs bundles main.js last).
wireAxiomDetails();
wireNavigation();
if (typeof wireReactiveShell === "function") wireReactiveShell();
if ($("#help-btn") && typeof openHelpDialog === "function") {
  $("#help-btn").addEventListener("click", () => openHelpDialog());
}
renderNav();
const firstViewport = ExplorerShards.paint();
// Give a local sidecar its rendering opportunity before starting a competing WASM download.
// A missing or slow sidecar must never hold up opening the reader's database.
window.addEventListener("DOMContentLoaded", async () => {
  await Promise.race([firstViewport.then(shown => shown &&
    new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)))), sleep(150)]);
  await loadRuntime();
  if (openTok) return;
  boot().catch(e => { $("#main").innerHTML = `<p class="err">${esc(e.stack || e)}</p>`; });
}, { once: true });
