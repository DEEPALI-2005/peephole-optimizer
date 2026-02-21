import { useState, useEffect, useRef } from "react";

// ===================== CONSTANTS =====================
const C = {
  bg: '#080c10', panel: '#0d1117', border: '#1c2333', green: '#39d353',
  cyan: '#58a6ff', yellow: '#e3b341', red: '#f85149', purple: '#bc8cff',
  text: '#c9d1d9', dim: '#484f58', dimmer: '#21262d', accent: '#1f6feb',
};

const SAMPLE = `t1 = 3 + 4
t2 = t1 * 1
t3 = t2 + 0
a = t3
if a > 10 goto L1
t4 = a * 0
b = t4
goto L2
L1:
t5 = a * 2
b = t5
L2:
c = b
return c`;

// ===================== PARSER =====================
function parseTAC(input) {
  return input.split('\n').map(l => l.trim()).filter(Boolean).map((line, idx) => {
    if (/^[A-Za-z_]\w*:$/.test(line))
      return { id: idx, type: 'label', raw: line, label: line.slice(0, -1) };
    if (/^goto\s+\w+$/.test(line))
      return { id: idx, type: 'goto', raw: line, target: line.split(/\s+/)[1] };
    const ifM = line.match(/^if\s+(.+)\s+goto\s+(\w+)$/);
    if (ifM) return { id: idx, type: 'if', raw: line, cond: ifM[1], target: ifM[2] };
    if (/^return(\s+\S+)?$/.test(line))
      return { id: idx, type: 'return', raw: line };
    const asgn = line.match(/^(\w+)\s*=\s*(.+)$/);
    if (asgn) {
      const lhs = asgn[1], rhs = asgn[2].trim();
      const bin = rhs.match(/^(\S+)\s*([+\-*/])\s*(\S+)$/);
      if (bin) return { id: idx, type: 'assign', raw: line, lhs, rhs, op: bin[2], src1: bin[1], src2: bin[3], isBin: true };
      return { id: idx, type: 'assign', raw: line, lhs, rhs, src1: rhs, isBin: false };
    }
    return { id: idx, type: 'other', raw: line };
  });
}

// ===================== BASIC BLOCKS =====================
function buildBlocks(instructions) {
  if (!instructions.length) return [];
  const leaders = new Set([0]);
  const labelMap = {};
  instructions.forEach((inst, i) => { if (inst.type === 'label') labelMap[inst.label] = i; });
  instructions.forEach((inst, i) => {
    if (inst.type === 'goto' || inst.type === 'if') {
      if (i + 1 < instructions.length) leaders.add(i + 1);
      if (labelMap[inst.target] !== undefined) leaders.add(labelMap[inst.target]);
    }
    if (inst.type === 'label') leaders.add(i);
  });
  const lArr = [...leaders].sort((a, b) => a - b);
  const blocks = lArr.map((start, bi) => {
    const end = bi + 1 < lArr.length ? lArr[bi + 1] - 1 : instructions.length - 1;
    return { id: bi, name: `B${bi + 1}`, instructions: instructions.slice(start, end + 1), startIdx: start, endIdx: end, successors: [], predecessors: [] };
  });
  const addEdge = (f, t) => {
    if (!blocks[f].successors.includes(t)) blocks[f].successors.push(t);
    if (!blocks[t].predecessors.includes(f)) blocks[t].predecessors.push(f);
  };
  blocks.forEach((b, bi) => {
    const last = b.instructions[b.instructions.length - 1];
    if (!last) return;
    if (last.type === 'goto') {
      const ti = labelMap[last.target]; const tb = blocks.findIndex(b => b.startIdx === ti);
      if (tb >= 0) addEdge(bi, tb);
    } else if (last.type === 'if') {
      if (bi + 1 < blocks.length) addEdge(bi, bi + 1);
      const ti = labelMap[last.target]; const tb = blocks.findIndex(b => b.startIdx === ti);
      if (tb >= 0 && tb !== bi + 1) addEdge(bi, tb);
    } else if (last.type !== 'return') {
      if (bi + 1 < blocks.length) addEdge(bi, bi + 1);
    }
  });
  return blocks;
}

// ===================== PEEPHOLE =====================
const isNum = s => s !== undefined && s !== '' && !isNaN(Number(s));
function makeRaw(inst) {
  if (inst.type !== 'assign') return inst.raw;
  return inst.isBin ? `${inst.lhs} = ${inst.src1} ${inst.op} ${inst.src2}` : `${inst.lhs} = ${inst.src1}`;
}

function peephole(insts) {
  const steps = [];
  let curr = insts.map(i => ({ ...i }));
  let changed = true;
  while (changed) {
    changed = false;
    const next = [];
    let i = 0;
    while (i < curr.length) {
      const inst = { ...curr[i] };
      if (inst.type === 'assign' && inst.isBin) {
        const n1 = isNum(inst.src1) ? +inst.src1 : null;
        const n2 = isNum(inst.src2) ? +inst.src2 : null;
        // Constant Folding
        if (n1 !== null && n2 !== null) {
          let r;
          if (inst.op === '+') r = n1 + n2;
          else if (inst.op === '-') r = n1 - n2;
          else if (inst.op === '*') r = n1 * n2;
          else if (inst.op === '/' && n2 !== 0) r = n1 / n2;
          if (r !== undefined) {
            steps.push({ type: 'Constant Folding', before: inst.raw, after: `${inst.lhs} = ${r}`, rule: `${n1} ${inst.op} ${n2} = ${r}`, color: C.cyan });
            const ni = { ...inst, src1: String(r), isBin: false, op: undefined, src2: undefined };
            ni.raw = makeRaw(ni); next.push(ni); changed = true; i++; continue;
          }
        }
        // Algebraic
        const alg = (cond, result, src, rule) => {
          if (!cond) return false;
          steps.push({ type: 'Algebraic Simplification', before: inst.raw, after: `${inst.lhs} = ${result}`, rule, color: C.green });
          const ni = { ...inst, src1: result, isBin: false, op: undefined, src2: undefined };
          ni.raw = makeRaw(ni); next.push(ni); changed = true; return true;
        };
        let done = false;
        if (inst.op === '+' && inst.src2 === '0') done = alg(true, inst.src1, inst.src1, 'x + 0 = x');
        if (!done && inst.op === '+' && inst.src1 === '0') done = alg(true, inst.src2, inst.src2, '0 + x = x');
        if (!done && inst.op === '*' && inst.src2 === '1') done = alg(true, inst.src1, inst.src1, 'x * 1 = x');
        if (!done && inst.op === '*' && inst.src1 === '1') done = alg(true, inst.src2, inst.src2, '1 * x = x');
        if (!done && inst.op === '*' && (inst.src2 === '0' || inst.src1 === '0')) done = alg(true, '0', '0', 'x * 0 = 0');
        if (!done && inst.op === '-' && inst.src2 === '0') done = alg(true, inst.src1, inst.src1, 'x - 0 = x');
        if (!done && inst.op === '-' && inst.src1 === inst.src2) done = alg(true, '0', '0', 'x - x = 0');
        if (!done && inst.op === '/' && inst.src2 === '1') done = alg(true, inst.src1, inst.src1, 'x / 1 = x');
        // Strength reduction
        if (!done && inst.op === '*' && inst.src2 === '2') {
          steps.push({ type: 'Strength Reduction', before: inst.raw, after: `${inst.lhs} = ${inst.src1} + ${inst.src1}`, rule: 'x * 2 → x + x  (mul→add)', color: C.yellow });
          const ni = { ...inst, src2: inst.src1, op: '+' }; ni.raw = makeRaw(ni);
          next.push(ni); changed = true; done = true;
        }
        if (done) { i++; continue; }
      }
      // Dead code: x = ... ; x = ... (x not used between)
      if (inst.type === 'assign' && i + 1 < curr.length) {
        const nxt = curr[i + 1];
        if (nxt.type === 'assign' && nxt.lhs === inst.lhs && nxt.src1 !== inst.lhs && nxt.src2 !== inst.lhs) {
          steps.push({ type: 'Dead Code Elimination', before: inst.raw, after: '⌫ removed', rule: `${inst.lhs} overwritten before use`, color: C.red });
          changed = true; i++; continue;
        }
      }
      // Redundant copy: a=b; b=a → a=b
      if (inst.type === 'assign' && !inst.isBin && i + 1 < curr.length) {
        const nxt = curr[i + 1];
        if (nxt.type === 'assign' && !nxt.isBin && nxt.lhs === inst.src1 && nxt.src1 === inst.lhs) {
          steps.push({ type: 'Copy Propagation', before: `${inst.raw} ; ${nxt.raw}`, after: inst.raw, rule: 'a=b; b=a → a=b', color: C.purple });
          next.push(inst); changed = true; i += 2; continue;
        }
      }
      next.push(inst); i++;
    }
    curr = next;
  }
  return { steps, optimized: curr };
}

// ===================== DAG =====================
function buildDAG(instructions) {
  const nodeMap = new Map(); const edges = []; const varToId = new Map(); let nid = 0;
  const getLeaf = (val) => {
    if (varToId.has(val)) return varToId.get(val);
    const id = nid++;
    nodeMap.set(id, { id, label: val, isLeaf: true, aliases: [val] });
    varToId.set(val, id); return id;
  };
  instructions.forEach(inst => {
    if (inst.type !== 'assign') return;
    if (inst.isBin) {
      const s1 = getLeaf(inst.src1), s2 = getLeaf(inst.src2), id = nid++;
      nodeMap.set(id, { id, label: inst.op, isLeaf: false, aliases: [inst.lhs] });
      edges.push({ from: id, to: s1 }, { from: id, to: s2 });
      varToId.set(inst.lhs, id);
    } else {
      const s1 = getLeaf(inst.src1);
      const node = nodeMap.get(s1);
      if (node && !node.aliases.includes(inst.lhs)) node.aliases.push(inst.lhs);
      varToId.set(inst.lhs, s1);
    }
  });
  return { nodes: [...nodeMap.values()], edges };
}

// ===================== FLOW GRAPH SVG =====================
function FlowSVG({ blocks }) {
  const BW = 170, BH = 75, HGAP = 60, VGAP = 85;
  const cols = Math.min(blocks.length <= 2 ? 1 : 2, blocks.length);
  const pos = blocks.map((b, i) => ({
    x: 20 + (i % cols) * (BW + HGAP),
    y: 20 + Math.floor(i / cols) * (BH + VGAP),
    ...b
  }));
  const W = cols * (BW + HGAP) + 20;
  const H = Math.ceil(blocks.length / cols) * (BH + VGAP) + 30;
  const mkPath = (f, t) => {
    const fx = f.x + BW / 2, fy = f.y + BH, tx = t.x + BW / 2, ty = t.y;
    if (Math.abs(fx - tx) < 5 && ty > fy) return `M${fx},${fy} L${tx},${ty}`;
    const my = (fy + ty) / 2;
    return `M${fx},${fy} C${fx},${fy + 25} ${tx},${ty - 25} ${tx},${ty}`;
  };
  const edges = [];
  pos.forEach(b => b.successors.forEach(sid => {
    const t = pos.find(p => p.id === sid);
    if (t) edges.push({ f: b, t, back: t.y < b.y });
  }));
  return (
    <svg width={W} height={H} style={{ overflow: 'visible' }}>
      <defs>
        <marker id="arr" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0,8 3,0 6" fill={C.green} />
        </marker>
        <marker id="arrb" markerWidth="8" markerHeight="6" refX="7" refY="3" orient="auto">
          <polygon points="0 0,8 3,0 6" fill={C.yellow} />
        </marker>
        <filter id="glow"><feGaussianBlur stdDeviation="2" result="blur"/><feComposite in="SourceGraphic" in2="blur" operator="over"/></filter>
      </defs>
      {edges.map((e, i) => (
        <path key={i} d={mkPath(e.f, e.t)} fill="none"
          stroke={e.back ? C.yellow : C.green} strokeWidth="1.5"
          strokeDasharray={e.back ? '5,3' : 'none'}
          markerEnd={e.back ? 'url(#arrb)' : 'url(#arr)'} opacity="0.8" />
      ))}
      {pos.map(b => (
        <g key={b.id}>
          <rect x={b.x} y={b.y} width={BW} height={BH} rx={6}
            fill={C.panel} stroke={b.predecessors.length === 0 ? C.green : b.successors.length === 0 ? C.red : C.border}
            strokeWidth={b.predecessors.length === 0 || b.successors.length === 0 ? 2 : 1} />
          <text x={b.x + BW / 2} y={b.y + 16} textAnchor="middle"
            fill={C.green} fontSize="11" fontFamily="'Courier New',monospace" fontWeight="bold" letterSpacing="2">
            {b.name}
          </text>
          <line x1={b.x + 10} y1={b.y + 22} x2={b.x + BW - 10} y2={b.y + 22} stroke={C.border} />
          {b.instructions.slice(0, 3).map((inst, ii) => (
            <text key={ii} x={b.x + 8} y={b.y + 34 + ii * 12}
              fill={inst.type === 'label' ? C.yellow : inst.type === 'if' || inst.type === 'goto' ? C.cyan : C.dim}
              fontSize="8.5" fontFamily="'Courier New',monospace">
              {inst.raw.slice(0, 24)}{inst.raw.length > 24 ? '…' : ''}
            </text>
          ))}
          {b.instructions.length > 3 && (
            <text x={b.x + 8} y={b.y + 68} fill={C.dimmer} fontSize="8" fontFamily="monospace">
              +{b.instructions.length - 3} more…
            </text>
          )}
        </g>
      ))}
    </svg>
  );
}

// ===================== DAG SVG =====================
function DagSVG({ dag }) {
  const { nodes, edges } = dag;
  if (!nodes.length) return <p style={{ color: C.dim, fontSize: 12, fontFamily: 'monospace' }}>No assignments in block</p>;
  const depth = {};
  const getDepth = (id) => {
    if (depth[id] !== undefined) return depth[id];
    const children = edges.filter(e => e.from === id).map(e => e.to);
    if (!children.length) { depth[id] = 0; return 0; }
    depth[id] = 1 + Math.max(...children.map(getDepth));
    return depth[id];
  };
  nodes.forEach(n => getDepth(n.id));
  const maxD = Math.max(0, ...Object.values(depth));
  const byLayer = {};
  nodes.forEach(n => {
    const l = maxD - depth[n.id];
    if (!byLayer[l]) byLayer[l] = [];
    byLayer[l].push(n.id);
  });
  const NW = 88, NH = 42, HG = 22, VG = 58;
  const pos = {};
  const maxCols = Math.max(...Object.values(byLayer).map(g => g.length));
  const SW = maxCols * (NW + HG) + 20;
  Object.entries(byLayer).forEach(([lStr, group]) => {
    const l = +lStr;
    const tw = group.length * NW + (group.length - 1) * HG;
    const sx = (SW - tw) / 2;
    group.forEach((id, gi) => { pos[id] = { x: sx + gi * (NW + HG), y: 15 + l * (NH + VG) }; });
  });
  const SH = (maxD + 1) * (NH + VG) + 20;
  return (
    <svg width={SW} height={SH} style={{ overflow: 'visible' }}>
      <defs>
        <marker id="da" markerWidth="7" markerHeight="5" refX="6" refY="2.5" orient="auto">
          <polygon points="0 0,7 2.5,0 5" fill={C.cyan} />
        </marker>
      </defs>
      {edges.map((e, i) => {
        const f = pos[e.from], t = pos[e.to];
        if (!f || !t) return null;
        return <line key={i} x1={f.x + NW / 2} y1={f.y + NH} x2={t.x + NW / 2} y2={t.y}
          stroke={C.cyan} strokeWidth="1.5" markerEnd="url(#da)" opacity="0.7" />;
      })}
      {nodes.map(n => {
        const p = pos[n.id]; if (!p) return null;
        const cx = p.x + NW / 2, cy = p.y + NH / 2;
        const aliases = (n.aliases || []).filter(a => a !== n.label);
        return (
          <g key={n.id}>
            {n.isLeaf ? (
              <rect x={p.x} y={p.y} width={NW} height={NH} rx={5}
                fill="#0d1117" stroke={C.cyan} strokeWidth="1.5" />
            ) : (
              <ellipse cx={cx} cy={cy} rx={NW / 2} ry={NH / 2}
                fill="#0d1117" stroke={C.purple} strokeWidth="1.5" />
            )}
            <text x={cx} y={cy + (aliases.length ? -5 : 4)} textAnchor="middle"
              fill={n.isLeaf ? C.cyan : C.purple} fontSize={n.isLeaf ? 11 : 15}
              fontFamily="'Courier New',monospace" fontWeight="bold">
              {n.label}
            </text>
            {aliases.length > 0 && (
              <text x={cx} y={cy + 10} textAnchor="middle"
                fill={C.dim} fontSize="7.5" fontFamily="monospace">
                ≡ {aliases.join(', ')}
              </text>
            )}
          </g>
        );
      })}
    </svg>
  );
}

// ===================== MAIN =====================
export default function App() {
  const [tac, setTac] = useState(SAMPLE);
  const [ready, setReady] = useState(false);
  const [blocks, setBlocks] = useState([]);
  const [opt, setOpt] = useState({ steps: [], optimized: [] });
  const [tab, setTab] = useState('input');
  const [stepIdx, setStepIdx] = useState(-1);
  const [selBlock, setSelBlock] = useState(0);
  const [playing, setPlaying] = useState(false);
  const [hovTab, setHovTab] = useState(null);

  const analyze = () => {
    const insts = parseTAC(tac);
    setBlocks(buildBlocks(insts));
    setOpt(peephole(insts));
    setStepIdx(-1); setSelBlock(0); setReady(true); setTab('blocks');
  };

  const playAll = async () => {
    if (playing) return;
    setPlaying(true); setStepIdx(-1);
    for (let i = 0; i < opt.steps.length; i++) {
      setStepIdx(i);
      await new Promise(r => setTimeout(r, 750));
    }
    setPlaying(false);
  };

  const tabs = [
    { id: 'input', label: 'INPUT' },
    { id: 'blocks', label: 'BASIC BLOCKS', locked: !ready },
    { id: 'flow', label: 'FLOW GRAPH', locked: !ready },
    { id: 'optimize', label: 'OPTIMIZE', locked: !ready },
    { id: 'dag', label: 'DAG VIEW', locked: !ready },
  ];

  const badge = (txt, col) => (
    <span style={{ fontSize: 9, padding: '2px 7px', borderRadius: 3, background: col + '22', color: col, border: `1px solid ${col}44`, fontFamily: 'monospace', letterSpacing: 1, fontWeight: 'bold' }}>
      {txt}
    </span>
  );

  const panel = (children, extraStyle = {}) => (
    <div style={{ background: C.panel, border: `1px solid ${C.border}`, borderRadius: 8, padding: 20, marginBottom: 16, ...extraStyle }}>
      {children}
    </div>
  );

  const instrColor = (type) => type === 'label' ? C.yellow : (type === 'if' || type === 'goto') ? C.cyan : type === 'return' ? C.red : C.text;

  const optTypeColors = { 'Constant Folding': C.cyan, 'Algebraic Simplification': C.green, 'Strength Reduction': C.yellow, 'Dead Code Elimination': C.red, 'Copy Propagation': C.purple };

  return (
    <div style={{ background: C.bg, minHeight: '100vh', fontFamily: "'Courier New', monospace", color: C.text, display: 'flex', flexDirection: 'column' }}>
      {/* Header */}
      <div style={{ padding: '14px 24px', borderBottom: `1px solid ${C.border}`, background: '#050709', display: 'flex', alignItems: 'center', gap: 16 }}>
        <div style={{ display: 'flex', gap: 6 }}>
          {['#f85149', '#e3b341', '#39d353'].map((c, i) => (
            <div key={i} style={{ width: 11, height: 11, borderRadius: '50%', background: c, boxShadow: i === 2 ? `0 0 6px ${c}88` : 'none' }} />
          ))}
        </div>
        <div style={{ flex: 1 }}>
          <div style={{ color: C.green, fontSize: 14, fontWeight: 'bold', letterSpacing: 3, textShadow: `0 0 20px ${C.green}66` }}>
            PEEPHOLE OPTIMIZER VISUALIZER
          </div>
          <div style={{ color: C.dim, fontSize: 9, letterSpacing: 2, marginTop: 1 }}>
            COMPILER DESIGN · THREE-ADDRESS CODE ANALYZER
          </div>
        </div>
        {ready && (
          <div style={{ display: 'flex', gap: 16, fontSize: 9, color: C.dim, letterSpacing: 1 }}>
            <span>{badge(blocks.length + ' BLOCKS', C.green)}</span>
            <span>{badge(opt.steps.length + ' OPTS', C.cyan)}</span>
            <span>{badge(opt.optimized.length + ' FINAL INSTR', C.yellow)}</span>
          </div>
        )}
      </div>

      {/* Nav */}
      <div style={{ display: 'flex', background: '#080c10', borderBottom: `1px solid ${C.border}`, padding: '0 20px', gap: 2 }}>
        {tabs.map(t => (
          <button key={t.id}
            disabled={t.locked}
            onMouseEnter={() => setHovTab(t.id)}
            onMouseLeave={() => setHovTab(null)}
            onClick={() => !t.locked && setTab(t.id)}
            style={{
              background: 'none', border: 'none', fontFamily: 'inherit',
              padding: '12px 18px', fontSize: 10, letterSpacing: 1.5, cursor: t.locked ? 'not-allowed' : 'pointer',
              color: tab === t.id ? C.green : t.locked ? C.dimmer : hovTab === t.id ? C.text : C.dim,
              borderBottom: tab === t.id ? `2px solid ${C.green}` : '2px solid transparent',
              transition: 'all 0.15s',
            }}>
            {t.id === 'input' ? '⌨  ' : ''}{t.id === 'blocks' ? '▦  ' : ''}{t.id === 'flow' ? '⬡  ' : ''}{t.id === 'optimize' ? '⚡  ' : ''}{t.id === 'dag' ? '◈  ' : ''}{t.label}
          </button>
        ))}
      </div>

      {/* Content */}
      <div style={{ flex: 1, padding: 24, overflowY: 'auto', maxWidth: 1100, width: '100%', margin: '0 auto', boxSizing: 'border-box' }}>

        {/* ── INPUT ── */}
        {tab === 'input' && (
          <div>
            {panel(<>
              <div style={{ color: C.green, fontSize: 11, letterSpacing: 2, marginBottom: 4 }}>▸ THREE-ADDRESS CODE</div>
              <div style={{ color: C.dim, fontSize: 9, marginBottom: 14, letterSpacing: 1 }}>Enter TAC below. Supported: assignments, binary ops, goto, if-goto, labels, return</div>
              <textarea value={tac} onChange={e => setTac(e.target.value)}
                style={{ width: '100%', minHeight: 280, background: '#050709', border: `1px solid ${C.border}`, borderRadius: 6, color: C.green, fontFamily: "'Courier New',monospace", fontSize: 13, padding: 16, resize: 'vertical', outline: 'none', lineHeight: 1.9, boxSizing: 'border-box', letterSpacing: 0.5 }} />
              <div style={{ display: 'flex', gap: 8, marginTop: 14, alignItems: 'center' }}>
                <button onClick={analyze} style={{ background: C.green + '18', border: `1px solid ${C.green}`, color: C.green, padding: '9px 24px', fontSize: 11, cursor: 'pointer', borderRadius: 5, fontFamily: 'inherit', letterSpacing: 2, fontWeight: 'bold', boxShadow: `0 0 12px ${C.green}22` }}>
                  ▶  ANALYZE
                </button>
                <button onClick={() => setTac(SAMPLE)} style={{ background: 'none', border: `1px solid ${C.border}`, color: C.dim, padding: '9px 18px', fontSize: 10, cursor: 'pointer', borderRadius: 5, fontFamily: 'inherit', letterSpacing: 1 }}>
                  LOAD SAMPLE
                </button>
                <button onClick={() => setTac('')} style={{ background: 'none', border: `1px solid ${C.border}`, color: C.dim, padding: '9px 18px', fontSize: 10, cursor: 'pointer', borderRadius: 5, fontFamily: 'inherit', letterSpacing: 1 }}>
                  CLEAR
                </button>
              </div>
            </>)}
            {panel(<>
              <div style={{ color: C.green, fontSize: 10, letterSpacing: 2, marginBottom: 12 }}>▸ SYNTAX REFERENCE</div>
              <div style={{ display: 'grid', gridTemplateColumns: '1fr 1fr 1fr', gap: 10 }}>
                {[
                  ['Binary Op', 't1 = a + b', C.cyan],
                  ['Copy', 'x = y', C.text],
                  ['Cond Jump', 'if a > 5 goto L1', C.cyan],
                  ['Uncond Jump', 'goto L2', C.cyan],
                  ['Label', 'L1:', C.yellow],
                  ['Return', 'return x', C.red],
                ].map(([k, ex, col]) => (
                  <div key={k} style={{ background: '#050709', border: `1px solid ${C.border}`, borderRadius: 5, padding: 10 }}>
                    <div style={{ fontSize: 8, color: C.dim, letterSpacing: 1, marginBottom: 4 }}>{k}</div>
                    <code style={{ color: col, fontSize: 10 }}>{ex}</code>
                  </div>
                ))}
              </div>
            </>)}
          </div>
        )}

        {/* ── BASIC BLOCKS ── */}
        {tab === 'blocks' && (
          <div>
            <div style={{ color: C.dim, fontSize: 9, letterSpacing: 2, marginBottom: 16 }}>
              Leader algorithm identifies block boundaries → entry/exit marked
            </div>
            <div style={{ display: 'grid', gridTemplateColumns: 'repeat(auto-fill, minmax(270px, 1fr))', gap: 14 }}>
              {blocks.map(b => (
                <div key={b.id} onClick={() => setSelBlock(b.id)}
                  style={{ background: C.panel, border: `1px solid ${selBlock === b.id ? C.green : C.border}`, borderRadius: 8, padding: 16, cursor: 'pointer', transition: 'border-color 0.2s', boxShadow: selBlock === b.id ? `0 0 12px ${C.green}22` : 'none' }}>
                  <div style={{ display: 'flex', alignItems: 'center', marginBottom: 10, gap: 6 }}>
                    <span style={{ color: C.green, fontSize: 12, fontWeight: 'bold', letterSpacing: 2, flex: 1 }}>{b.name}</span>
                    {b.predecessors.length === 0 && badge('ENTRY', C.green)}
                    {b.successors.length === 0 && badge('EXIT', C.red)}
                    {badge(b.instructions.length + ' INSTR', C.dim)}
                  </div>
                  <div style={{ borderTop: `1px solid ${C.border}`, paddingTop: 8 }}>
                    {b.instructions.map((inst, ii) => (
                      <div key={ii} style={{ padding: '2px 6px', fontSize: 11, borderRadius: 3, marginBottom: 2, background: inst.type === 'if' || inst.type === 'goto' ? C.cyan + '0a' : 'transparent' }}>
                        <span style={{ color: C.dimmer, marginRight: 8, fontSize: 9 }}>{String(b.startIdx + ii).padStart(2, '0')}:</span>
                        <span style={{ color: instrColor(inst.type) }}>{inst.raw}</span>
                      </div>
                    ))}
                  </div>
                  <div style={{ marginTop: 8, paddingTop: 8, borderTop: `1px solid ${C.border}`, fontSize: 9, color: C.dim, letterSpacing: 0.5 }}>
                    {b.predecessors.length > 0 && <span>← {b.predecessors.map(id => blocks[id]?.name).join(', ')}  </span>}
                    {b.successors.length > 0 && <span>→ {b.successors.map(id => blocks[id]?.name).join(', ')}</span>}
                  </div>
                </div>
              ))}
            </div>
          </div>
        )}

        {/* ── FLOW GRAPH ── */}
        {tab === 'flow' && (
          <div>
            {panel(<>
              <div style={{ color: C.green, fontSize: 11, letterSpacing: 2, marginBottom: 10 }}>▸ CONTROL FLOW GRAPH</div>
              <div style={{ fontSize: 9, color: C.dim, marginBottom: 18, display: 'flex', gap: 20 }}>
                <span><span style={{ color: C.green }}>─────</span> forward edge</span>
                <span><span style={{ color: C.yellow }}>- - -</span> back edge (loop)</span>
                <span><span style={{ color: C.green }}>■</span> entry block</span>
                <span><span style={{ color: C.red }}>■</span> exit block</span>
              </div>
              <div style={{ overflowX: 'auto', overflowY: 'auto', maxHeight: 580 }}>
                <FlowSVG blocks={blocks} />
              </div>
            </>)}
          </div>
        )}

        {/* ── OPTIMIZE ── */}
        {tab === 'optimize' && (
          <div>
            {panel(<>
              <div style={{ display: 'flex', alignItems: 'center', marginBottom: 16 }}>
                <span style={{ color: C.green, fontSize: 11, letterSpacing: 2, flex: 1 }}>▸ PEEPHOLE OPTIMIZATIONS</span>
                <div style={{ display: 'flex', gap: 8 }}>
                  <button onClick={playAll} disabled={playing}
                    style={{ background: C.green + '18', border: `1px solid ${C.green}`, color: C.green, padding: '7px 18px', fontSize: 10, cursor: playing ? 'not-allowed' : 'pointer', borderRadius: 4, fontFamily: 'inherit', letterSpacing: 1.5 }}>
                    {playing ? '⏳ PLAYING' : '▶ PLAY ALL'}
                  </button>
                  <button onClick={() => setStepIdx(-1)}
                    style={{ background: 'none', border: `1px solid ${C.border}`, color: C.dim, padding: '7px 14px', fontSize: 10, cursor: 'pointer', borderRadius: 4, fontFamily: 'inherit' }}>
                    ↺ RESET
                  </button>
                </div>
              </div>

              {/* Legend */}
              <div style={{ display: 'flex', gap: 10, flexWrap: 'wrap', marginBottom: 16 }}>
                {Object.entries(optTypeColors).map(([k, col]) => badge(k, col))}
              </div>

              {/* Step buttons */}
              {opt.steps.length > 0 && (
                <div style={{ display: 'flex', gap: 5, flexWrap: 'wrap', marginBottom: 18 }}>
                  {opt.steps.map((s, i) => (
                    <button key={i} onClick={() => setStepIdx(i)}
                      style={{ background: i === stepIdx ? optTypeColors[s.type] + '22' : i < stepIdx ? '#0d1117' : 'none', border: `1px solid ${i <= stepIdx ? optTypeColors[s.type] : C.border}`, color: i <= stepIdx ? optTypeColors[s.type] : C.dim, padding: '4px 11px', fontSize: 9, cursor: 'pointer', borderRadius: 3, fontFamily: 'inherit', letterSpacing: 1 }}>
                      {i + 1}
                    </button>
                  ))}
                </div>
              )}

              {opt.steps.length === 0 ? (
                <div style={{ textAlign: 'center', padding: 30, color: C.green, fontSize: 12 }}>
                  ✓ Code is already optimal — no optimizations applicable
                </div>
              ) : (
                <div>
                  {opt.steps.map((s, i) => {
                    const col = optTypeColors[s.type] || C.text;
                    const active = i === stepIdx, past = i < stepIdx;
                    return (
                      <div key={i} onClick={() => setStepIdx(i)}
                        style={{ marginBottom: 10, padding: 14, borderRadius: 7, border: `1px solid ${active ? col : past ? col + '44' : C.border}`, background: active ? col + '09' : C.panel, opacity: stepIdx >= 0 && !active && !past ? 0.35 : 1, cursor: 'pointer', transition: 'all 0.25s' }}>
                        <div style={{ display: 'flex', alignItems: 'center', gap: 8, marginBottom: 10 }}>
                          <span style={{ color: C.dim, fontSize: 9 }}>STEP {i + 1}</span>
                          {badge(s.type.toUpperCase(), col)}
                          <span style={{ fontSize: 9, color: C.dim }}>Rule: </span>
                          <code style={{ fontSize: 9, color: C.text }}>{s.rule}</code>
                          {past && <span style={{ marginLeft: 'auto', color: col, fontSize: 9 }}>✓ APPLIED</span>}
                          {active && <span style={{ marginLeft: 'auto', color: col, fontSize: 9 }}>▶ CURRENT</span>}
                        </div>
                        <div style={{ display: 'grid', gridTemplateColumns: '1fr 28px 1fr', gap: 10, alignItems: 'center' }}>
                          <div>
                            <div style={{ fontSize: 8, color: C.dim, marginBottom: 4, letterSpacing: 1 }}>BEFORE</div>
                            <div style={{ background: '#050709', border: `1px solid ${C.border}`, borderRadius: 4, padding: '6px 10px', fontSize: 11, color: C.red, textDecoration: s.after === '⌫ removed' ? 'line-through' : 'none', fontFamily: 'monospace' }}>
                              {s.before}
                            </div>
                          </div>
                          <div style={{ textAlign: 'center', color: col, fontSize: 16 }}>→</div>
                          <div>
                            <div style={{ fontSize: 8, color: C.dim, marginBottom: 4, letterSpacing: 1 }}>AFTER</div>
                            <div style={{ background: '#050709', border: `1px solid ${C.border}`, borderRadius: 4, padding: '6px 10px', fontSize: 11, color: s.after === '⌫ removed' ? C.red : C.green, fontFamily: 'monospace' }}>
                              {s.after}
                            </div>
                          </div>
                        </div>
                      </div>
                    );
                  })}
                </div>
              )}

              {/* Optimized Output */}
              {stepIdx === opt.steps.length - 1 && opt.steps.length > 0 && (
                <div style={{ marginTop: 20, padding: 16, background: C.green + '08', border: `1px solid ${C.green}44`, borderRadius: 8 }}>
                  <div style={{ color: C.green, fontSize: 10, letterSpacing: 2, marginBottom: 12 }}>✓ FINAL OPTIMIZED CODE</div>
                  {opt.optimized.map((inst, i) => (
                    <div key={i} style={{ padding: '3px 8px', fontSize: 11, borderRadius: 3, color: instrColor(inst.type), fontFamily: 'monospace', marginBottom: 2 }}>
                      <span style={{ color: C.dimmer, marginRight: 8, fontSize: 9 }}>{String(i).padStart(2, '0')}:</span>
                      {inst.raw}
                    </div>
                  ))}
                </div>
              )}
            </>)}
          </div>
        )}

        {/* ── DAG ── */}
        {tab === 'dag' && (
          <div>
            {panel(<>
              <div style={{ color: C.green, fontSize: 11, letterSpacing: 2, marginBottom: 12 }}>▸ SELECT BASIC BLOCK</div>
              <div style={{ display: 'flex', gap: 8, flexWrap: 'wrap' }}>
                {blocks.map(b => (
                  <button key={b.id} onClick={() => setSelBlock(b.id)}
                    style={{ background: selBlock === b.id ? C.cyan + '18' : 'none', border: `1px solid ${selBlock === b.id ? C.cyan : C.border}`, color: selBlock === b.id ? C.cyan : C.dim, padding: '7px 18px', fontSize: 10, cursor: 'pointer', borderRadius: 5, fontFamily: 'inherit', letterSpacing: 1 }}>
                    {b.name}
                  </button>
                ))}
              </div>
            </>)}

            {blocks[selBlock] && (
              <div style={{ display: 'grid', gridTemplateColumns: '240px 1fr', gap: 16 }}>
                {panel(<>
                  <div style={{ color: C.cyan, fontSize: 10, letterSpacing: 2, marginBottom: 10 }}>▸ INSTRUCTIONS</div>
                  {blocks[selBlock].instructions.map((inst, i) => (
                    <div key={i} style={{ padding: '4px 8px', fontSize: 10, color: instrColor(inst.type), borderRadius: 3, marginBottom: 2, background: inst.type === 'assign' ? C.text + '06' : 'transparent', fontFamily: 'monospace' }}>
                      {inst.raw}
                    </div>
                  ))}
                </>, { marginBottom: 0 })}

                {panel(<>
                  <div style={{ color: C.cyan, fontSize: 10, letterSpacing: 2, marginBottom: 6 }}>▸ DAG FOR {blocks[selBlock].name}</div>
                  <div style={{ fontSize: 9, color: C.dim, marginBottom: 14, display: 'flex', gap: 16 }}>
                    <span><span style={{ color: C.purple }}>●</span> Op node</span>
                    <span><span style={{ color: C.cyan }}>■</span> Var / Constant (leaf)</span>
                    <span style={{ color: C.dim }}>≡ aliases (same value)</span>
                  </div>
                  <div style={{ overflowX: 'auto' }}>
                    <DagSVG dag={buildDAG(blocks[selBlock].instructions)} />
                  </div>
                </>, { marginBottom: 0 })}
              </div>
            )}
          </div>
        )}

      </div>
    </div>
  );
}
