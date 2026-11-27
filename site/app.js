import { Board } from "./game.js";
import * as Sprite from "./sprites.js";

const REPO = "Vilin97/proof-paddock";
const LEAN4WEB_PROJECT = "mathlib-stable";
const S = Sprite.S;
const $ = (id) => document.getElementById(id);

const base = new URL(".", location.href);
const state = {
  level: null,
  board: null,
  walls: new Set(),
  submitted: false,
  showOptimal: false,
  showRoutes: false,
  leafIndex: 0,
  dates: [],
};

// ------------------------------------------------------------------ dates

const pad = (n) => String(n).padStart(2, "0");
const localDate = (d = new Date()) => `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`;
const prettyDate = (s) =>
  new Date(s + "T12:00:00").toLocaleDateString(undefined, { weekday: "long", month: "long", day: "numeric", year: "numeric" });

function tickCountdown() {
  const now = new Date();
  const next = new Date(now.getFullYear(), now.getMonth(), now.getDate() + 1);
  const s = Math.max(0, Math.floor((next - now) / 1000));
  $("next-in").textContent = `Next puzzle in ${Math.floor(s / 3600)}h ${pad(Math.floor((s % 3600) / 60))}m`;
}

// ------------------------------------------------------------------ storage

const key = () => `proof-paddock:${state.level.date}`;
function save() {
  localStorage.setItem(key(), JSON.stringify({
    walls: [...state.walls], submitted: state.submitted,
    score: state.submitted ? state.board.evaluate(state.walls).score : null,
  }));
}
function load() {
  try { return JSON.parse(localStorage.getItem(key()) || "null"); } catch { return null; }
}

// ------------------------------------------------------------------ rendering

const cx = (i) => (i % state.board.w) * S;
const cy = (i) => Math.floor(i / state.board.w) * S;
const at = (i, inner) => `<g transform="translate(${cx(i)} ${cy(i)})">${inner}</g>`;

function staticLayer() {
  const b = state.board;
  let out = "";
  for (let i = 0; i < b.n; i++) {
    const x = cx(i), y = cy(i), t = b.tiles[i];
    if (t.kind === "water") {
      out += `<rect x="${x}" y="${y}" width="${S}" height="${S}" fill="var(--water)"/>`;
      if ((i * 7 + Math.floor(i / b.w)) % 3 === 0) {
        out += `<path d="M${x + 8} ${y + 22} q4 -4 8 0 t8 0" stroke="#fff" stroke-width="1.6" fill="none" opacity=".35" stroke-linecap="round"/>`;
      }
      continue;
    }
    const light = ((i % b.w) + Math.floor(i / b.w)) % 2 === 0;
    out += `<rect x="${x}" y="${y}" width="${S}" height="${S}" fill="var(${light ? "--grass-a" : "--grass-b"})"/>`;
    if (t.kind === "grass" && (i * 31) % 5 === 0) out += at(i, Sprite.tuft(i));
  }
  // Sandy shorelines where land meets water.
  for (let i = 0; i < b.n; i++) {
    if (b.tiles[i].kind === "water") continue;
    const x = cx(i), y = cy(i), c = i % b.w, r = Math.floor(i / b.w);
    const water = (dc, dr) => {
      const a = c + dc, d = r + dr;
      return a >= 0 && a < b.w && d >= 0 && d < b.h && b.tiles[d * b.w + a].kind === "water";
    };
    const line = (x1, y1, x2, y2) =>
      `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="var(--shore)" stroke-width="3.5" stroke-linecap="round"/>`;
    if (water(0, -1)) out += line(x + 1, y + 1.5, x + S - 1, y + 1.5);
    if (water(0, 1)) out += line(x + 1, y + S - 1.5, x + S - 1, y + S - 1.5);
    if (water(-1, 0)) out += line(x + 1.5, y + 1, x + 1.5, y + S - 1);
    if (water(1, 0)) out += line(x + S - 1.5, y + 1, x + S - 1.5, y + S - 1);
  }
  return out;
}

function spriteLayer() {
  const b = state.board;
  let out = "";
  b.tiles.forEach((t, i) => {
    if (t.kind === "cherry") out += at(i, Sprite.cherry());
    else if (t.kind === "apple") out += at(i, Sprite.apple());
    else if (t.kind === "bee") out += at(i, Sprite.bee());
    else if (t.kind === "portal") out += at(i, Sprite.portal(t.label));
  });
  return out;
}

function center(i) { return [cx(i) + S / 2, cy(i) + S / 2]; }

function regionLayer(ev) {
  const b = state.board;
  let out = "";
  const fill = ev.enclosed ? "var(--region)" : "var(--escape)";
  const op = ev.enclosed ? 0.62 : 0.16;
  for (const i of ev.region) {
    out += `<rect x="${cx(i)}" y="${cy(i)}" width="${S}" height="${S}" fill="${fill}" opacity="${op}"/>`;
  }
  if (ev.enclosed) {
    // Outline the paddock.
    for (const i of ev.region) {
      const x = cx(i), y = cy(i), c = i % b.w, r = Math.floor(i / b.w);
      const inside = (dc, dr) => ev.region.has((r + dr) * b.w + (c + dc)) && c + dc >= 0 && c + dc < b.w;
      const seg = (x1, y1, x2, y2) =>
        `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="#b07d00" stroke-width="2" stroke-linecap="round"/>`;
      if (!inside(0, -1)) out += seg(x, y, x + S, y);
      if (!inside(0, 1)) out += seg(x, y + S, x + S, y + S);
      if (!inside(-1, 0)) out += seg(x, y, x, y + S);
      if (!inside(1, 0)) out += seg(x + S, y, x + S, y + S);
    }
  } else if (ev.escape) {
    const pts = ev.escape.map(center).map((p) => p.join(",")).join(" ");
    out += `<polyline points="${pts}" fill="none" stroke="var(--escape)" stroke-width="3.2"
              stroke-dasharray="2 7" stroke-linecap="round" stroke-linejoin="round" opacity=".9"/>`;
    const [ex, ey] = center(ev.escape[ev.escape.length - 1]);
    out += `<circle cx="${ex}" cy="${ey}" r="7" fill="none" stroke="var(--escape)" stroke-width="2.5"/>`;
  }
  return out;
}

function wallLayer() {
  let out = "";
  for (const i of state.walls) out += `<g class="placed">${at(i, Sprite.wall())}</g>`;
  if (state.showOptimal) {
    for (const i of state.level.solution) if (!state.walls.has(i)) out += at(i, Sprite.ghostWall("optimal"));
  }
  return out;
}

// ---- certificate drawing

function leaves(tree, M = [], F = [], acc = []) {
  if (tree.kind === "leaf") acc.push({ leaf: tree, M, F });
  else if (tree.kind === "over") acc.push({ over: true, M, F });
  else {
    leaves(tree.wall, [...M, tree.pivot], F, acc);
    leaves(tree.open, M, [...F, tree.pivot], acc);
  }
  return acc;
}

function routeLayer() {
  const all = leaves(state.level.certificate);
  const sel = all[state.leafIndex];
  if (!sel || !sel.leaf) return "";
  const b = state.board;
  const flow = new Map();
  const src = new Map();
  const snk = new Map();
  for (const r of sel.leaf.routes) {
    const cells = r.cells;
    src.set(cells[0], (src.get(cells[0]) || 0) + r.amount);
    const last = cells[cells.length - 1];
    snk.set(last, (snk.get(last) || 0) + r.amount);
    for (let k = 0; k + 1 < cells.length; k++) {
      const e = `${cells[k]}>${cells[k + 1]}`;
      flow.set(e, (flow.get(e) || 0) + r.amount);
    }
  }
  const max = Math.max(1, ...flow.values(), ...src.values());
  const width = (a) => 1.6 + 8 * Math.sqrt(a / max);
  let out = "";
  for (const i of sel.M) out += at(i, Sprite.wall());
  for (const i of sel.F) {
    out += `<rect x="${cx(i) + 6}" y="${cy(i) + 6}" width="${S - 12}" height="${S - 12}" rx="6" fill="none"
             stroke="#1d6fb8" stroke-width="2.5" stroke-dasharray="4 3"/>`;
  }
  for (const [e, a] of flow) {
    const [u, v] = e.split(">").map(Number);
    const [x1, y1] = center(u), [x2, y2] = center(v);
    const adjacent = b.nbrs[u].includes(v) && (Math.abs(u - v) === 1 || Math.abs(u - v) === b.w);
    out += `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="var(--route)" stroke-width="${width(a)}"
              stroke-linecap="round" opacity=".62" ${adjacent ? "" : 'stroke-dasharray="3 5"'}/>`;
  }
  for (const [i, a] of src) {
    const [x, y] = center(i);
    out += `<circle cx="${x}" cy="${y}" r="${1.5 + width(a) / 2}" fill="#fff" stroke="var(--route)" stroke-width="1.6"/>`;
  }
  for (const [i, a] of snk) {
    const [x, y] = center(i);
    const r = 2.5 + width(a) / 1.6;
    out += `<rect x="${x - r}" y="${y - r}" width="${2 * r}" height="${2 * r}" fill="var(--route)" opacity=".85"
             transform="rotate(45 ${x} ${y})"/>`;
  }
  return out;
}

function interactiveLayer() {
  const b = state.board;
  let out = "";
  for (let i = 0; i < b.n; i++) {
    const buildable = b.isGrass(i) && !state.submitted;
    out += `<rect class="cell${buildable ? " buildable" : ""}" data-i="${i}" x="${cx(i)}" y="${cy(i)}"
               width="${S}" height="${S}" fill="transparent"/>`;
    if (buildable && !state.walls.has(i)) out += `<g class="hover">${at(i, Sprite.ghostWall())}</g>`;
  }
  return out;
}

function draw() {
  const b = state.board;
  const svg = $("board");
  const ev = b.evaluate(state.walls);
  svg.setAttribute("viewBox", `0 0 ${b.w * S} ${b.h * S}`);
  svg.innerHTML = `
    <g>${state.staticSvg}</g>
    <g>${regionLayer(ev)}</g>
    <g>${state.spriteSvg}</g>
    <g>${at(b.horse, Sprite.horse())}</g>
    <g>${wallLayer()}</g>
    <g>${state.showRoutes ? routeLayer() : ""}</g>
    <g>${interactiveLayer()}</g>`;
  updatePanel(ev);
}

// ------------------------------------------------------------------ panel

function updatePanel(ev) {
  const b = state.board;
  $("walls-used").textContent = `${state.walls.size} / ${b.budget}`;
  $("score").textContent = ev.enclosed ? ev.score : "–";
  const st = $("status");
  st.className = "status";
  if (state.submitted) {
    st.textContent = "Submitted. Today's board is locked.";
  } else if (ev.enclosed) {
    st.textContent = `The horse is fenced in with ${ev.region.size} cells. Submit, or keep improving.`;
    st.classList.add("ok");
  } else if (state.walls.size === 0) {
    st.textContent = "Click grass to build a wall. Fence the horse away from the edge of the board.";
  } else {
    st.textContent = state.walls.size >= b.budget
      ? "Out of walls, and the horse can still escape along the dotted path."
      : "The horse can still escape along the dotted path.";
    st.classList.add("bad");
  }
  $("submit").disabled = state.submitted || !ev.enclosed;
  $("reset").disabled = state.submitted;
  if (state.submitted) showResult(ev);
}

function showResult(ev) {
  const opt = state.level.optimum;
  const mine = ev.score;
  $("result").hidden = false;
  $("proof").hidden = false;
  const pct = Math.max(0, Math.round((100 * mine) / opt));
  $("result-head").textContent = mine >= opt ? `Perfect: ${mine} / ${opt}` : `You scored ${mine} / ${opt}`;
  $("meter-fill").style.width = `${Math.min(100, pct)}%`;
  $("result-text").textContent = mine >= opt
    ? "You found an optimal fence. Lean proves nobody can do better."
    : `The best possible score is ${opt}, and Lean proves nobody can do better. You got ${pct}% of it.`;
  $("opt-inline").textContent = opt;
  renderExplainer();
}

// ------------------------------------------------------------------ proof explainer

function frac(num, den) {
  const v = num / den;
  if (Number.isInteger(v)) return String(v);
  return `${num}/${den} ≈ ${(Math.round(v * 100) / 100).toString()}`;
}

function cellName(i) {
  return `row ${Math.floor(i / state.board.w) + 1}, column ${(i % state.board.w) + 1}`;
}

function renderExplainer() {
  const L = state.level;
  const b = state.board;
  const all = leaves(L.certificate);
  const sel = all[Math.min(state.leafIndex, all.length - 1)];
  let html = "";
  if (all.length > 1) {
    html += `<p class="small">This proof splits into <strong>${all.length} cases</strong> by deciding a few cells
      (wall or not). Each case gets its own bound. Pick one to see its routes:</p><div class="cases">`;
    all.forEach((c, k) => {
      html += `<button class="chip${k === state.leafIndex ? " on" : ""}" data-leaf="${k}">Case ${k + 1}</button>`;
    });
    html += "</div>";
    const desc = [];
    if (sel.M.length) desc.push(`walls forced at ${sel.M.map(cellName).join("; ")}`);
    if (sel.F.length) desc.push(`no wall at ${sel.F.map(cellName).join("; ")} (dashed blue)`);
    html += `<p class="small muted">Case ${state.leafIndex + 1}: ${desc.join(", and ") || "no cells decided"}.</p>`;
  }
  if (sel.over) {
    html += `<p>This case forces more walls than the budget allows, so it has no legal fences at all.</p>`;
  } else {
    const { num, den, routes } = sel.leaf;
    const M = new Set(sel.M);
    let P = 0;
    for (const i of b.reach(M)) P += Math.max(0, b.points(i));
    const k = b.budget - sel.M.length;
    const total = routes.reduce((s, r) => s + r.amount, 0);
    const boundNum = den * P + num * k - total;
    const bound = Math.floor(boundNum / den);
    const lam = frac(num, den);
    const flowStr = Number.isInteger(total / den) ? String(total / den) : (total / den).toFixed(2);
    html += `
      <p class="small">Turn on <em>Show the proof's escape routes</em>. Purple lines are weighted routes that
      start at valuable cells or the horse (white dots) and end at the board's edge or at a bee (purple diamonds).
      Thicker lines carry more.</p>
      <p class="small">Any fence has to pay for every route somewhere:
      the route starts outside the paddock (that cell's value is lost), ends at a bee inside it (its penalty is paid),
      or crosses a wall. The certificate never pushes more than <strong>λ = ${lam}</strong> through any one grass cell.</p>
      <div class="eq">
        <span class="num">${P}</span><span>positive value the horse could reach</span>
        <span class="num">+ ${lam} × ${k}</span><span>λ × walls you may build</span>
        <span class="num">− ${flowStr}</span><span>total route flow</span>
        <span class="num total">≤ ${(boundNum / den).toFixed(den === 1 ? 0 : 2).replace(/\.00$/, "")}</span>
        <span class="total">upper bound on <em>any</em> fence's score${all.length > 1 ? " in this case" : ""}</span>
      </div>
      <p class="small">Scores are whole numbers, so no fence scores more than <strong>${bound}</strong>.
      The fence shown under <em>Show an optimal fence</em> scores exactly ${L.optimum}, so ${L.optimum} is the maximum.
      Lean checks all of this: every route step, every capacity, and the arithmetic.</p>`;
  }
  $("cert-explainer").innerHTML = html;
  $("cert-explainer").querySelectorAll("[data-leaf]").forEach((el) =>
    el.addEventListener("click", () => {
      state.leafIndex = Number(el.dataset.leaf);
      state.showRoutes = true;
      $("show-routes").checked = true;
      renderExplainer();
      draw();
    }),
  );
}

// ------------------------------------------------------------------ links

function setLinks() {
  const L = state.level;
  const proofUrl = new URL(`proofs/${L.date}.lean`, base).href;
  const lean4web = `https://live.lean-lang.org/#project=${LEAN4WEB_PROJECT}&url=${encodeURIComponent(proofUrl)}`;
  $("lean-link").href = lean4web;
  $("lean-link-2").href = lean4web;
  const mod = L.leanModule.split(".").pop();
  $("source-link").href = `https://github.com/${REPO}/blob/main/lean/Daily/${mod}.lean`;
  $("ci-link").href = L.verifiedRun || `https://github.com/${REPO}/actions/workflows/daily.yml`;
  $("repo-link").href = `https://github.com/${REPO}`;
}

// ------------------------------------------------------------------ events

function onBoardClick(e) {
  const el = e.target.closest(".cell.buildable");
  if (!el || state.submitted) return;
  const i = Number(el.dataset.i);
  if (state.walls.has(i)) state.walls.delete(i);
  else if (state.walls.size < state.board.budget) state.walls.add(i);
  else return toast(`You only have ${state.board.budget} walls. Click a wall to pick it back up.`);
  save();
  draw();
}

function toast(msg) {
  const t = $("toast");
  t.textContent = msg;
  t.hidden = false;
  clearTimeout(toast.timer);
  toast.timer = setTimeout(() => (t.hidden = true), 2600);
}

function shareText() {
  const ev = state.board.evaluate(state.walls);
  const opt = state.level.optimum;
  const pct = Math.round((100 * ev.score) / opt);
  const bar = "🟩".repeat(Math.round(pct / 10)) + "⬜".repeat(10 - Math.round(pct / 10));
  return `Proof Paddock ${state.level.date}\n🐴 ${ev.score} / ${opt} (${pct}%)\n${bar}\nOptimum proved in Lean ✅\n${base.href}`;
}

function wire() {
  $("board").addEventListener("click", onBoardClick);
  $("reset").addEventListener("click", () => { state.walls.clear(); save(); draw(); });
  $("submit").addEventListener("click", () => {
    state.submitted = true;
    save();
    draw();
    $("result").scrollIntoView({ behavior: "smooth", block: "nearest" });
  });
  $("show-optimal").addEventListener("change", (e) => { state.showOptimal = e.target.checked; draw(); });
  $("show-routes").addEventListener("change", (e) => { state.showRoutes = e.target.checked; draw(); });
  $("share").addEventListener("click", async () => {
    try { await navigator.clipboard.writeText(shareText()); toast("Result copied."); }
    catch { toast("Couldn't copy. Your browser blocked clipboard access."); }
  });
  document.querySelectorAll("[data-open]").forEach((el) =>
    el.addEventListener("click", () => {
      if (el.dataset.open === "archive") renderArchive();
      $(el.dataset.open).showModal();
    }),
  );
}

function renderArchive() {
  const today = localDate();
  const list = state.dates.filter((d) => d.date <= today).reverse();
  $("archive-list").innerHTML = list.map((d) => {
    let s = `${d.width}×${d.height}, ${d.budget} walls`;
    try {
      const saved = JSON.parse(localStorage.getItem(`proof-paddock:${d.date}`) || "null");
      if (saved?.submitted) s = `✓ ${saved.score} / ${d.optimum}`;
    } catch {}
    return `<a href="?date=${d.date}" class="${d.date === today ? "today" : ""}">${d.date}<span class="s">${s}</span></a>`;
  }).join("");
}

// ------------------------------------------------------------------ boot

async function boot() {
  for (const el of document.querySelectorAll("[data-sprite]")) {
    const name = el.dataset.sprite;
    el.innerHTML = name === "portal" ? Sprite.portal(1) : Sprite[name]();
  }
  $("brand-horse").innerHTML = Sprite.horse();
  wire();
  tickCountdown();
  setInterval(tickCountdown, 30_000);

  state.dates = await fetch(new URL("levels/index.json", base)).then((r) => r.json());
  const today = localDate();
  const wanted = new URLSearchParams(location.search).get("date");
  const available = state.dates.map((d) => d.date).filter((d) => d <= today);
  let date = wanted && available.includes(wanted) ? wanted : available.includes(today) ? today : available.at(-1);
  if (!date) {
    $("level-date").textContent = "No puzzle yet. Check back soon.";
    return;
  }
  state.level = await fetch(new URL(`levels/${date}.json`, base)).then((r) => r.json());
  state.board = new Board(state.level.rows, state.level.budget);
  $("level-kind").textContent = date === today ? "Today's puzzle" : "From the archive";
  $("level-date").textContent = prettyDate(date);
  const saved = load();
  if (saved) {
    state.walls = new Set(saved.walls.filter((i) => state.board.isGrass(i)).slice(0, state.board.budget));
    state.submitted = !!saved.submitted;
  }
  state.staticSvg = staticLayer();
  state.spriteSvg = spriteLayer();
  setLinks();
  draw();
  if (!localStorage.getItem("proof-paddock:seen-howto")) {
    localStorage.setItem("proof-paddock:seen-howto", "1");
    $("howto").showModal();
  }
}

boot();
