// The theme mode, as admin.hiloop and otto keep it: "system" follows the viewer's
// `prefers-color-scheme`, "light" and "dark" pin one. explore.html applies the stored mode before
// the first paint (so a chosen mode never flashes the other); this keeps `<html>` in step after.
// `<html>` carries the resolved theme twice: the `light`/`dark` class (workspace-theme.css's
// selector) and `data-theme` (the view runtime's); either sets `color-scheme`, which resolves every
// `light-dark()` token.
import { computed, effect, signal } from "@preact/signals";

export type ThemeMode = "system" | "light" | "dark";
export const THEME_KEY = "silmaril-explore-theme";
const CANVAS = { light: "#f4f4f3", dark: "#0d0d0e" } as const;

const root = document.documentElement;
const stored = root.dataset.themeMode;
export const themeMode = signal<ThemeMode>(stored === "light" || stored === "dark" ? stored : "system");
const media = matchMedia("(prefers-color-scheme: dark)");
const systemDark = signal(media.matches);
media.addEventListener("change", (e) => { systemDark.value = e.matches; });

/** The theme on screen. */
export const theme = computed<"light" | "dark">(() =>
  themeMode.value === "system" ? (systemDark.value ? "dark" : "light") : themeMode.value);

let first = true;
effect(() => {
  const t = theme.value, mode = themeMode.value;
  root.classList.toggle("dark", t === "dark");
  root.classList.toggle("light", t === "light");
  root.dataset.theme = t;
  root.dataset.themeMode = mode;
  // The browser's own chrome: the page's canvas, the viewer's or the chosen mode's.
  for (const m of document.querySelectorAll<HTMLMetaElement>('meta[name="theme-color"]')) {
    const scheme = mode === "system" ? (/dark/.test(m.media) ? "dark" : "light") : t;
    m.content = CANVAS[scheme];
  }
  // Views that draw for a theme (graph canvases) redraw on this.
  if (!first) window.dispatchEvent(new CustomEvent("explore:theme", { detail: t }));
  first = false;
});

export function setThemeMode(mode: ThemeMode) {
  themeMode.value = mode;
  try {
    if (mode === "system") localStorage.removeItem(THEME_KEY);
    else localStorage.setItem(THEME_KEY, mode);
  } catch { /* private mode: the choice lasts for this page */ }
}
