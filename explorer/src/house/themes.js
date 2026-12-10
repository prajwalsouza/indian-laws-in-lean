// Look and reading preferences: themes, their colour palettes, the font picker, text size and line spacing,
// and the two Settings pages that edit them. Colours live in theme-tokens.css and palettes.css; this file only
// names them. Preferences stay in this browser.
//
// Use:  const look = createLook({ storeKey: "app", defaultTheme: "matte", el, icon, redraw });
//       SETTINGS = [{ id: "appearance", draw: look.appearancePage }, { id: "text", draw: look.textPage }, ...]
// Apply the saved look in <head> before the page draws (see index.html), so there is no flash.

export const THEMES = [
  { id: "matte", name: "Matte Black", mode: "dark", about: "Soft black, quiet greys." },
  { id: "pitch", name: "Pitch Black", mode: "dark", about: "True black, for dark rooms and OLED screens." },
  { id: "minimal", name: "Clean Minimalist", mode: "light", about: "Warm paper, one ink, one accent." },
  { id: "blackboard", name: "Blackboard", mode: "light", about: "Hand-drawn outlines on dotted paper. Playful." },
  { id: "neumorphism", name: "Neumorphism", mode: "light", about: "One soft colour; depth from light and shadow." },
  { id: "textbook-light", name: "Textbook Light", mode: "light", about: "Apricot pastels on cream. Literata headings, Nunito text." },
  { id: "textbook-dark", name: "Textbook Dark", mode: "dark", about: "The same apricot book, by lamplight." },
  { id: "sage", name: "Sage", mode: "light", about: "Trace’s pastel paper: sage and cream, Raleway headings, Nunito text." },
  { id: "book", name: "Book", mode: "light", about: "Calm, warm paper and a bookish serif." },
  { id: "whiteboard", name: "Whiteboard", mode: "light", about: "Marker lines on a white board." },
  { id: "magazine", name: "Magazine", mode: "light", about: "Opinionated editorial: huge headlines, heavy rules." },
  { id: "field-guide", name: "Field Guide", mode: "light", about: "A quiet nature book: white paper and stone-olive titles." },
  { id: "field-guide-night", name: "Field Guide Night", mode: "dark", about: "The same field guide, read by a campfire." },
  { id: "rubric", name: "Rubric", mode: "light", about: "An early printed book in two inks: ivory and red." },
  { id: "terminal", name: "Terminal", mode: "dark", about: "A phosphor screen: monospace and a blinking cursor." },
  { id: "blueprint", name: "Blueprint", mode: "dark", about: "A technical drawing: white lines on a blue grid." },
  { id: "lab-notebook", name: "Lab Notebook", mode: "light", about: "Squared paper and handwritten headings in blue ink." },
  { id: "case-file", name: "Case File", mode: "light", about: "A typed report in a manila folder, with a red stamp." },
];

// Colour palettes per theme; the first ('') is the theme's own. The colours are [data-palette] rules in palettes.css.
export const PALETTES = {
  sage: [["", "Sage"], ["white", "White"], ["mist", "Mist"], ["clay", "Clay"], ["lavender", "Lavender"], ["rose", "Rose"]],
  matte: [["", "Lavender"], ["sage", "Sage"], ["sky", "Sky"], ["rose", "Rose"], ["copper", "Copper"]],
  pitch: [["", "Lavender"], ["sage", "Sage"], ["sky", "Sky"], ["rose", "Rose"], ["copper", "Copper"]],
  minimal: [["", "Lavender"], ["sage", "Sage"], ["sky", "Sky"], ["rose", "Rose"]],
  blackboard: [["", "Dotted"], ["graph", "Graph"], ["manila", "Manila"], ["eraser", "Eraser"], ["slate", "Slate"]],
  neumorphism: [["", "Lavender"], ["sage", "Sage"], ["sky", "Sky"], ["rose", "Rose"], ["dark", "Dark"]],
  "textbook-light": [["", "Apricot"], ["parchment", "Parchment"], ["kraft", "Kraft"], ["sepia", "Sepia"], ["celadon", "Celadon"]],
  "textbook-dark": [["", "Lamplight"], ["walnut", "Walnut"], ["ink", "Ink"], ["forest", "Forest"]],
  book: [["", "Calm"], ["paper", "Paper"], ["quiet", "Quiet"], ["night", "Night"]],
  whiteboard: [["", "Marker"], ["grid", "Grid"], ["sticky", "Sticky note"], ["glass", "Glass board"]],
  magazine: [["", "Violet"], ["newsprint", "Newsprint"], ["ochre", "Ochre"], ["noir", "Noir"]],
  "field-guide": [["", "Stone"], ["lichen", "Lichen"], ["twig", "Twig"], ["mist", "Mist"]],
  "field-guide-night": [["", "Night"], ["moss", "Moss"], ["dusk", "Dusk"]],
  rubric: [["", "Vermilion"], ["illuminated", "Illuminated"], ["lapis", "Lapis"], ["vellum", "Vellum"], ["candle", "Candlelight"]],
  terminal: [["", "Phosphor"], ["amber", "Amber"], ["mono", "Mono"], ["printout", "Printout"]],
  blueprint: [["", "Blueprint"], ["cyanotype", "Cyanotype"], ["night", "Night"], ["whiteprint", "Whiteprint"]],
  "lab-notebook": [["", "Grid"], ["ruled", "Ruled"], ["dot", "Dot grid"], ["carbon", "Carbon copy"]],
  "case-file": [["", "Manila"], ["kraft", "Kraft"], ["bluefolder", "Blue folder"], ["noir", "Noir"]],
};

// The reader's own face, laid over whatever the theme uses. '' keeps the theme's fonts.
// [id, name, CSS family, Google Fonts query or null, what it is for]
export const FONTS = [
  ["", "Theme font", null, null, "Each theme’s own faces, as designed"],
  ["gentium", "Gentium Book Plus", "'Gentium Book Plus',Charter,Georgia,serif", "family=Gentium+Book+Plus:ital,wght@0,400;0,700;1,400", "Serif · calm and open, for long reading"],
  ["libertinus", "Libertinus Serif", "'Libertinus Serif','Linux Libertine',Georgia,serif", "family=Libertinus+Serif:ital,wght@0,400;0,600;0,700;1,400", "Serif · scholarly, at home beside maths"],
  ["vollkorn", "Vollkorn", "'Vollkorn',Georgia,serif", "family=Vollkorn:ital,wght@0,400;0,600;1,400", "Serif · sturdy and warm"],
  ["literata", "Literata", "'Literata',Georgia,serif", "family=Literata:ital,opsz,wght@0,7..72,400;0,7..72,600;1,7..72,400", "Serif · drawn for reading on screens"],
  ["baskerville", "Libre Baskerville", "'Libre Baskerville',Baskerville,Georgia,serif", "family=Libre+Baskerville:ital,wght@0,400;0,700;1,400", "Serif · classic, crisp contrast"],
  ["garamond", "EB Garamond", "'EB Garamond',Garamond,Georgia,serif", "family=EB+Garamond:ital,wght@0,400;0,600;1,400", "Serif · old-style and elegant"],
  ["atkinson", "Atkinson Hyperlegible", "'Atkinson Hyperlegible',system-ui,sans-serif", "family=Atkinson+Hyperlegible:ital,wght@0,400;0,700;1,400", "Sans · made for low-vision readers"],
  ["poppins", "Poppins", "'Poppins',system-ui,sans-serif", "family=Poppins:wght@400;500;600", "Sans · the house face"],
  ["system", "System", "system-ui,-apple-system,BlinkMacSystemFont,'Segoe UI',sans-serif", null, "Sans · your device’s own"],
];

const DEFAULTS = { font: "", size: "m", lh: "comfortable", palettes: {} };

export function createLook({ storeKey, defaultTheme = "matte", el, icon, redraw }) {
  const KEY = `${storeKey}.look`;
  const root = document.documentElement;
  let prefs;
  try { prefs = { ...DEFAULTS, theme: defaultTheme, ...JSON.parse(localStorage.getItem(KEY) || "{}") }; }
  catch { prefs = { ...DEFAULTS, theme: defaultTheme }; }

  const theme = () => THEMES.find((t) => t.id === prefs.theme) || THEMES.find((t) => t.id === defaultTheme) || THEMES[0];
  const paletteOf = (id) => {
    const v = (prefs.palettes || {})[id] || "";
    return (PALETTES[id] || []).some(([p]) => p === v) ? v : "";
  };
  const loadFont = (key, query) => {
    if (!query || document.getElementById("font-" + key)) return;
    const l = document.createElement("link");
    l.id = "font-" + key; l.rel = "stylesheet";
    l.href = `https://fonts.googleapis.com/css2?${query}&display=swap`;
    document.head.append(l);
  };

  function apply() {
    root.dataset.theme = theme().id;
    const pal = paletteOf(theme().id);
    if (pal) root.dataset.palette = pal; else delete root.dataset.palette;
    const font = FONTS.find(([id]) => id && id === prefs.font);
    if (font) { root.dataset.font = font[0]; root.style.setProperty("--font-user", font[2]); loadFont(font[0], font[3]); }
    else { delete root.dataset.font; root.style.removeProperty("--font-user"); }
    root.dataset.size = prefs.size;
    root.dataset.lh = prefs.lh;
  }
  function set(key, value) {
    prefs[key] = value;
    try { localStorage.setItem(KEY, JSON.stringify(prefs)); } catch {}
    apply();
    redraw();
  }
  const setPalette = (id, palette) => set("palettes", { ...prefs.palettes, [id]: palette });

  /* ---------- controls shared by settings pages ---------- */
  const row = (title, note, control) => el("div", { class: "pref" }, el("b", {}, title), control, el("small", {}, note));
  const seg = (label, value, options, onpick) => el("div", { class: "seg ctl", role: "group", "aria-label": label },
    options.map(([v, text]) => el("button", { type: "button", "aria-pressed": String(value === v), "data-key": `${label}:${v}`, onclick: () => onpick(v) }, text)));

  /* ---------- Appearance: themes, then the palette circles of the chosen one ---------- */
  function appearancePage() {
    const now = theme().id;
    return [
      el("h2", { html: icon("palette") }, el("span", { class: "t" }, "Appearance")),
      el("p", { class: "lede" }, `${THEMES.length} themes, one layout. Pick a theme, then one of its colour palettes.`),
      palettes(),
      el("div", { class: "themes", role: "radiogroup", "aria-label": "Theme" }, THEMES.map((t) =>
        el("button", { class: "th" + (t.id === now ? " on" : ""), type: "button", role: "radio", "aria-checked": String(t.id === now), "data-key": `theme:${t.id}`, onclick: () => set("theme", t.id) },
          el("div", { class: "prev", "data-theme": t.id, "data-palette": paletteOf(t.id) || null, "aria-hidden": "true" },
            el("div", { class: "ps" }, el("i", { class: "a" }), el("i", {}), el("i", {})),
            el("div", { class: "pm" }, el("i", { class: "h" }), el("i", {}), el("i", { style: "width:70%" }), el("i", { class: "a", style: "width:25%" }))),
          el("div", { class: "meta", html: icon(t.mode === "dark" ? "moon" : "sun") }, el("b", {}, t.name), t.id === now ? el("span", { class: "chk", html: icon("check") }) : null),
          el("small", {}, t.about)))),
    ];
  }
  function palettes() {
    const id = theme().id, list = PALETTES[id] || [], current = paletteOf(id);
    if (list.length < 2) return null;
    return el("div", { class: "palettes" },
      el("h3", {}, `${theme().name} palettes`),
      el("div", { class: "pal-row", role: "radiogroup", "aria-label": "Colour palette" }, list.map(([p, name]) =>
        el("button", { class: "pal" + (p === current ? " on" : ""), type: "button", role: "radio", "aria-checked": String(p === current), "data-key": `palette:${p}`, onclick: () => setPalette(id, p) },
          el("span", { class: "pal-dot", "data-theme": id, "data-palette": p || null, "aria-hidden": "true" },
            [1, 2, 3, 4, 5].map(() => el("b", {}))),
          el("small", {}, name)))));
  }

  /* ---------- Text: font, size, line spacing ---------- */
  function textPage() {
    const cur = FONTS.find(([id]) => id === prefs.font) || FONTS[0];
    return [
      el("h2", { html: icon("pen") }, el("span", { class: "t" }, "Text")),
      el("p", { class: "lede" }, "The typeface and how text sits on the page. Only this browser’s view changes."),
      el("div", { class: "prefs" },
        row("Font", "Your own typeface over the theme’s. Code keeps its monospace.",
          el("button", { type: "button", class: "font-trigger ctl", "aria-haspopup": "dialog", "data-key": "font", style: cur[2] ? `font-family:${cur[2]}` : null, onclick: openFontSheet },
            el("span", {}, cur[1]), el("span", { html: icon("chevron-right") }))),
        row("Text size", "Size of the reading text.", seg("Text size", prefs.size, [["s", "Small"], ["m", "Medium"], ["l", "Large"], ["xl", "Larger"]], (v) => set("size", v))),
        row("Line spacing", "Space between lines.", seg("Line spacing", prefs.lh, [["compact", "Compact"], ["comfortable", "Comfortable"], ["airy", "Airy"]], (v) => set("lh", v)))),
    ];
  }
  // A full-screen sheet of large samples, each set in its own face. Escape, the cross or the backdrop close it.
  function openFontSheet() {
    FONTS.forEach(([id, , , q]) => loadFont(id, q));
    const sheet = el("dialog", { class: "font-sheet", "aria-label": "Choose a font" });
    const pick = (id) => { sheet.close(); set("font", id); document.querySelector('[data-key="font"]')?.focus(); };
    sheet.append(
      el("div", { class: "font-head" }, el("h2", {}, "Font"),
        el("button", { type: "button", class: "icob", "aria-label": "Close", onclick: () => sheet.close(), html: icon("circle-xmark") })),
      el("div", { class: "font-grid", role: "radiogroup", "aria-label": "Fonts" }, FONTS.map(([id, name, family, , about]) =>
        el("button", { type: "button", role: "radio", class: "font-card" + (prefs.font === id ? " on" : ""), "aria-checked": String(prefs.font === id), onclick: () => pick(id) },
          el("span", { class: "aa", style: family ? `font-family:${family}` : null }, "Aa"),
          el("b", {}, name), el("small", {}, about)))));
    sheet.addEventListener("click", (e) => { if (e.target === sheet) sheet.close(); });
    sheet.addEventListener("close", () => sheet.remove());
    document.body.append(sheet);
    sheet.showModal();
  }

  apply();
  return { apply, appearancePage, textPage, row, seg, theme, palette: () => paletteOf(theme().id), get prefs() { return prefs; } };
}
