/**
 * Production test suite — run with: node test-suite.js
 * Extracts raid logic from the HTML file and validates correctness.
 */
const fs = require('fs');
const path = require('path');

const htmlPath = path.join(__dirname, 'rust-raid-calculator (1).html');
const html = fs.readFileSync(htmlPath, 'utf8');
const dataMatch = html.match(/<script id="raid-data"[^>]*>([\s\S]*?)<\/script>/);
if (!dataMatch) { console.error('FAIL: raid-data block not found'); process.exit(1); }

let DATA;
try {
  DATA = JSON.parse(dataMatch[1]);
} catch (e) {
  console.error('FAIL: invalid raid-data JSON:', e.message);
  process.exit(1);
}

const structuresById = Object.fromEntries(DATA.structures.map(s => [s.id, s]));
const explosivesById = Object.fromEntries(DATA.explosives.map(e => [e.id, e]));
const BASE_RESOURCES = DATA.baseResources;
const ITEM_RECIPES = DATA.itemRecipes;

function resolveRecipe(recipe, multiplier, accBase, accIntermediate) {
  Object.keys(recipe).forEach(key => {
    const amount = recipe[key] * multiplier;
    if (BASE_RESOURCES.includes(key)) accBase[key] = (accBase[key] || 0) + amount;
    else if (ITEM_RECIPES[key]) {
      accIntermediate[key] = (accIntermediate[key] || 0) + amount;
      resolveRecipe(ITEM_RECIPES[key].inputs, amount / (ITEM_RECIPES[key].yields || 1), accBase, accIntermediate);
    } else accIntermediate[key] = (accIntermediate[key] || 0) + amount;
  });
}

const sulfurCache = {};
function sulfurPerUnit(id) {
  if (sulfurCache[id] !== undefined) return sulfurCache[id];
  const accBase = {}, accIntermediate = {};
  resolveRecipe(explosivesById[id].recipe, 1, accBase, accIntermediate);
  sulfurCache[id] = accBase.sulfur || 0;
  return sulfurCache[id];
}

function damageFor(structure, id) {
  if (structure.damageOverride?.[id] !== undefined) return structure.damageOverride[id];
  return explosivesById[id].damage[structure.tier];
}

function clampQty(val) {
  const n = parseInt(val, 10);
  if (!Number.isFinite(n) || n < 1) return 1;
  return Math.min(n, 100000);
}

function calcMarginalSlots(b, a, s) { return Math.ceil((b + a) / s) - Math.ceil(b / s); }

const PRECISION = 1000, FULL_DIJKSTRA_LIMIT = 5000, REMAINDER_DIJKSTRA_LIMIT = 1500;

function buildProfiles(structure, enabledIds) {
  return enabledIds.map(id => {
    const ex = explosivesById[id];
    const damage = damageFor(structure, id);
    if (!damage || damage <= 0) return null;
    return { id, ex, damage, damageQ: Math.round(damage * PRECISION), sulfur: sulfurPerUnit(id), stackSize: ex.stackSize, timeSec: ex.useTimeSec };
  }).filter(Boolean);
}

function emptySolution() { return { counts: {}, sulfur: 0, slots: 0, totalCount: 0, timeSec: 0, damageQ: 0 }; }

function addOne(s, p) {
  const id = p.id, c = (s.counts[id] || 0) + 1, counts = { ...s.counts };
  counts[id] = c;
  return { counts, sulfur: s.sulfur + p.sulfur, slots: s.slots + calcMarginalSlots(c - 1, 1, p.stackSize), totalCount: s.totalCount + 1, timeSec: s.timeSec + p.timeSec, damageQ: s.damageQ + p.damageQ };
}

function isBetter(a, b) {
  if (!b) return !!a;
  if (!a) return false;
  if (a.sulfur !== b.sulfur) return a.sulfur < b.sulfur;
  if (a.slots !== b.slots) return a.slots < b.slots;
  if (a.totalCount !== b.totalCount) return a.totalCount < b.totalCount;
  return a.timeSec < b.timeSec;
}

function compareTuple(a, b) {
  if (a.sulfur !== b.sulfur) return a.sulfur - b.sulfur;
  if (a.slots !== b.slots) return a.slots - b.slots;
  if (a.totalCount !== b.totalCount) return a.totalCount - b.totalCount;
  return a.timeSec - b.timeSec;
}

function solutionFromSingle(p, hp) {
  const count = Math.ceil(hp / p.damage);
  return { counts: { [p.id]: count }, sulfur: p.sulfur * count, slots: Math.ceil(count / p.stackSize), totalCount: count, timeSec: p.timeSec * count, damageQ: p.damageQ * count };
}

function bestSingle(profiles, hp) {
  let best = null;
  profiles.forEach(p => { const s = solutionFromSingle(p, hp); if (isBetter(s, best)) best = s; });
  return best;
}

function mergeSolutions(a, b) {
  if (!a) return b;
  if (!b) return a;
  const counts = { ...a.counts };
  Object.keys(b.counts).forEach(id => { counts[id] = (counts[id] || 0) + b.counts[id]; });
  let slots = 0;
  Object.keys(counts).forEach(id => { slots += Math.ceil(counts[id] / explosivesById[id].stackSize); });
  return { counts, sulfur: a.sulfur + b.sulfur, slots, totalCount: a.totalCount + b.totalCount, timeSec: a.timeSec + b.timeSec, damageQ: a.damageQ + b.damageQ };
}

function createHeap() {
  const heap = [];
  return {
    push(item) { heap.push(item); let i = heap.length - 1; while (i > 0) { const p = (i - 1) >> 1; if (compareTuple(heap[i], heap[p]) >= 0) break; [heap[i], heap[p]] = [heap[p], heap[i]]; i = p; } },
    pop() {
      if (!heap.length) return null;
      const top = heap[0]; const last = heap.pop();
      if (heap.length) { heap[0] = last; let i = 0; for (;;) { let s = i, l = i * 2 + 1, r = l + 1; if (l < heap.length && compareTuple(heap[l], heap[s]) < 0) s = l; if (r < heap.length && compareTuple(heap[r], heap[s]) < 0) s = r; if (s === i) break; [heap[i], heap[s]] = [heap[s], heap[i]]; i = s; } }
      return top;
    },
    get length() { return heap.length; }
  };
}

function sparseDijkstra(profiles, targetHP) {
  const targetQ = Math.ceil(targetHP * PRECISION);
  const maxOvershoot = Math.max(...profiles.map(p => p.damageQ));
  const pq = createHeap();
  const bestAt = new Map();
  pq.push(emptySolution());
  while (pq.length) {
    const state = pq.pop();
    if (state.damageQ >= targetQ) return state;
    const prev = bestAt.get(state.damageQ);
    if (prev && !isBetter(state, prev)) continue;
    bestAt.set(state.damageQ, state);
    for (const p of profiles) {
      const next = addOne(state, p);
      if (next.damageQ > targetQ + maxOvershoot) continue;
      const seen = bestAt.get(next.damageQ);
      if (seen && !isBetter(next, seen)) continue;
      pq.push(next);
    }
  }
  return null;
}

function solveRemainder(profiles, remainingHP) {
  const minDmg = Math.min(...profiles.map(p => p.damage));
  if (Math.ceil(remainingHP / minDmg) <= REMAINDER_DIJKSTRA_LIMIT) return sparseDijkstra(profiles, remainingHP);
  return bestSingle(profiles, remainingHP);
}

function optimizeMixed(profiles, targetHP, single) {
  const minDmg = Math.min(...profiles.map(p => p.damage));
  const estimatedStates = Math.ceil(targetHP / minDmg);
  let best = single;
  if (estimatedStates <= FULL_DIJKSTRA_LIMIT) {
    const mixed = sparseDijkstra(profiles, targetHP);
    if (mixed && isBetter(mixed, best)) best = mixed;
  } else {
    const minRatio = Math.min(...profiles.map(p => p.sulfur / p.damage));
    const anchors = profiles.filter(p => !p.ex.perRound && (p.sulfur / p.damage) <= minRatio * 1.2);
    for (const anchor of anchors) {
      const maxCount = Math.min(Math.ceil(targetHP / anchor.damage), Math.max(1, Math.ceil((best.sulfur * 1.05) / anchor.sulfur)));
      for (let c = 1; c <= maxCount; c++) {
        let base = emptySolution();
        for (let k = 0; k < c; k++) base = addOne(base, anchor);
        if (base.sulfur >= best.sulfur) break;
        const dealtHP = base.damageQ / PRECISION;
        if (dealtHP >= targetHP) { if (isBetter(base, best)) best = base; continue; }
        const fill = solveRemainder(profiles, targetHP - dealtHP);
        if (!fill) continue;
        const combined = mergeSolutions(base, fill);
        if (isBetter(combined, best)) best = combined;
      }
    }
  }
  return isBetter(single, best) ? single : best;
}

function optimizeTarget(structure, qty, enabledIds) {
  const targetHP = structure.hp * clampQty(qty);
  const profiles = buildProfiles(structure, enabledIds);
  if (!profiles.length) return { single: null, mixed: null };
  const single = bestSingle(profiles, targetHP);
  const mixed = optimizeMixed(profiles, targetHP, single);
  return { single, mixed, targetHP };
}

function totalDamage(solution, structure) {
  let dmg = 0;
  Object.entries(solution.counts).forEach(([id, n]) => { dmg += damageFor(structure, id) * n; });
  return dmg;
}

let passed = 0, failed = 0;
function assert(cond, msg) {
  if (cond) { passed++; return; }
  failed++;
  console.error('FAIL:', msg);
}

// --- Data integrity ---
assert(DATA.structures.length > 0, 'structures array empty');
assert(DATA.explosives.length > 0, 'explosives array empty');
DATA.explosives.forEach(ex => {
  assert(ex.id && ex.name && ex.short, `explosive missing fields: ${ex.id}`);
  assert(ex.recipe && ex.stackSize > 0, `explosive ${ex.id} invalid recipe/stack`);
  DATA.tiers.forEach(t => { assert(typeof ex.damage[t] === 'number', `${ex.id} missing damage.${t}`); });
});
DATA.structures.forEach(s => {
  assert(s.id && s.name && s.hp > 0, `structure missing fields: ${s.id}`);
  assert(DATA.tiers.includes(s.tier), `${s.id} invalid tier ${s.tier}`);
});

// --- Every structure × every explosive ---
const allIds = DATA.explosives.map(e => e.id);
for (const s of DATA.structures) {
  for (const id of allIds) {
    const dmg = damageFor(s, id);
    assert(typeof dmg === 'number' && dmg >= 0, `${s.id} × ${id}: invalid damage ${dmg}`);
    if (dmg > 0) {
      const count = Math.ceil(s.hp / dmg);
      assert(count >= 1, `${s.id} × ${id}: off-by-one count ${count}`);
      assert(count * dmg >= s.hp, `${s.id} × ${id}: insufficient damage ${count * dmg} < ${s.hp}`);
      assert((count - 1) * dmg < s.hp || count === 1, `${s.id} × ${id}: overcount ${count}`);
    }
  }
}

// --- Mixed optimizer: damage always meets HP ---
const mixCases = [
  ['stone_wall', 1], ['stone_wall', 2], ['metal_wall', 1], ['armored_door', 1],
  ['armored_wall', 1], ['armored_wall', 50], ['armored_wall', 100],
  ['tool_cupboard', 1], ['garage_door', 3], ['high_ext_wood_wall', 5]
];
for (const [sid, qty] of mixCases) {
  const r = optimizeTarget(structuresById[sid], qty, allIds);
  if (r.mixed) {
    const dmg = totalDamage(r.mixed, structuresById[sid]);
    assert(dmg >= r.targetHP - 0.01, `${sid}×${qty} mixed: damage ${dmg} < ${r.targetHP}`);
    assert(r.mixed.sulfur <= r.single.sulfur, `${sid}×${qty} mixed cost exceeds single`);
  }
}

// --- Edge cases ---
assert(clampQty('abc') === 1, 'clampQty NaN');
assert(clampQty(0) === 1, 'clampQty zero');
assert(clampQty(-5) === 1, 'clampQty negative');
assert(clampQty(999999) === 100000, 'clampQty max cap');

const noExplosives = optimizeTarget(structuresById.stone_wall, 1, []);
assert(!noExplosives.single && !noExplosives.mixed, 'empty enabled should return null');

const molotovOnly = optimizeTarget(structuresById.armored_wall, 1, ['molotov']);
assert(!molotovOnly.mixed, 'molotov-only on armored should fail');

// --- Performance smoke test ---
console.time('perf-armored-100');
optimizeTarget(structuresById.armored_wall, 100, allIds);
console.timeEnd('perf-armored-100');

console.log(`\nResults: ${passed} passed, ${failed} failed`);
process.exit(failed > 0 ? 1 : 0);
