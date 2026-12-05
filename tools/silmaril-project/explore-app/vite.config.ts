// The Explorer shell. `npm run build` writes dist/ (committed): app.js, app.css and the fonts, with
// fixed names, which explore.rs embeds and `sil project explore` writes to explore-assets/.
// The build is deterministic (pinned packages, package-lock.json); CI rebuilds and diffs dist/.
import { defineConfig } from "vite";
import tailwindcss from "@tailwindcss/vite";

export default defineConfig({
  plugins: [tailwindcss()],
  base: "./",
  oxc: { jsx: { runtime: "automatic", importSource: "preact" } },
  build: {
    outDir: "dist",
    emptyOutDir: true,
    target: "es2022",
    minify: true,
    cssMinify: true,
    sourcemap: false,
    reportCompressedSize: false,
    modulePreload: false,
    assetsInlineLimit: 0,
    rollupOptions: {
      input: "src/main.tsx",
      output: {
        entryFileNames: "app.js",
        chunkFileNames: "app-[name].js",
        assetFileNames: (info) => (info.names?.[0] ?? "").endsWith(".css") ? "app.css" : "[name][extname]",
      },
    },
  },
});
