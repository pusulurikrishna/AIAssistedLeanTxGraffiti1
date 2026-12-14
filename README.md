# AI-Assisted Lean 4 Proof of TxGraffiti Conjecture 1

This repository provides a **machine-checked Lean 4 formal proof** (using only the three standard Lean axioms) of **TxGraffiti Conjecture 1** (`arXiv:2507.17780`; proved analytically by Chakshu Gupta in `arXiv:2606.29553`, and tracked in Google DeepMind's `formal-conjectures` at `FormalConjectures/Arxiv/2507.17780/1.lean`):

$$\frac{a(G) + R(G)}{\Delta(G)} \le \alpha(G)$$

for every finite connected simple graph $G$ with maximum degree $\Delta(G) \ge 2$, where $a(G)$ is the annihilation number, $R(G)$ is the Havel–Hakimi residue, $\Delta(G)$ is the maximum degree, and $\alpha(G)$ is the independence number.

It is packaged for independent verification and Palomar Registry submission (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, axiom audit, and single-command checks).

---

## Target Theorem Statement

In [`Challenge.lean`](./Challenge.lean) (self-contained, importing only Mathlib, with inlined `SimpleGraph` definitions matching [`TxGraffiti1/Defs.lean`](./TxGraffiti1/Defs.lean)) and proved in [`Solution.lean`](./Solution.lean) (via [`TxGraffiti1/TxGraffiti1Unconditional.lean`](./TxGraffiti1/TxGraffiti1Unconditional.lean)):

```lean
theorem tx_graffiti_conjecture_1 (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (hDeg : 2 ≤ G.maxDegree) :
    (G.annihilationNumber + SimpleGraph.residue G : ℝ) / G.maxDegree ≤ G.indepNum
```

`Challenge.lean` (`88` lines, zero `sorry` in definitions) is completely self-contained over Mathlib so Palomar can compile it in isolation, while [`TxGraffiti1/Defs.lean`](./TxGraffiti1/Defs.lean) (`70` lines) provides the matching `SimpleGraph.degreeMultiset`, `SimpleGraph.annihilationNumber`, `SimpleGraph.havelHakimiStep`, `SimpleGraph.residueAux`, and `SimpleGraph.residue` definitions used by `Solution.lean`.

---

## Proof Architecture

The formal proof decomposes into three self-contained components combined in [`TxGraffiti1/TxGraffiti1Unconditional.lean`](./TxGraffiti1/TxGraffiti1Unconditional.lean):

1. **Caro–Wei Bound ([`TxGraffiti1/CaroWei.lean`](./TxGraffiti1/CaroWei.lean)):**
   Proves $\sum_{v \in V} \frac{1}{\deg(v) + 1} \le \alpha(G)$ (`caro_wei_le_indepNum`) by strong induction on $|V|$ via minimum-degree vertex neighborhood elimination.
2. **Gupta's Annihilation Bounds ([`TxGraffiti1/GuptaBound.lean`](./TxGraffiti1/GuptaBound.lean)):**
   - For $\Delta(G) \ge 1$: $a(G) \le \frac{\Delta(G) + 1}{2} \sum_v \frac{1}{\deg(v)+1} \le \frac{\Delta(G) + 1}{2}\,\alpha(G)$ (`gupta_annihilation_caro_wei`).
   - For connected $G$ with $\Delta(G) = 2$: $a(G) \le \alpha(G)$ (`annihilationNumber_le_indepNum_of_connected_maxDegree_two`), covering cycles, paths, and trees.
3. **Havel–Hakimi Residue Bound ([`TxGraffiti1/HHSwitch.lean`](./TxGraffiti1/HHSwitch.lean) & [`TxGraffiti1/ResidueBound.lean`](./TxGraffiti1/ResidueBound.lean)):**
   Proves $R(G) \le \alpha(G)$ (`residue_le_indepNum`) for all finite simple graphs via Havel–Hakimi degree-sequence switch/domination monotonicity and a closed two-case elimination invariant (`dom` / `inv` preservation under Havel–Hakimi reduction).

Combining $R(G) \le \alpha(G)$ with $a(G) \le \alpha(G)$ when $\Delta = 2$, and with $a(G) \le \frac{\Delta + 1}{2}\alpha(G)$ when $\Delta \ge 3$ (where $\frac{\Delta+1}{2} + 1 \le \Delta$), yields $(a(G) + R(G))/\Delta(G) \le \alpha(G)$.

---

## One-Command Reviewer Verification

- **Toolchain:** `leanprover/lean4:v4.37.0-rc2`
- **Mathlib4 revision:** pinned in [`lake-manifest.json`](./lake-manifest.json) (`6ac5f8c0c080241a2bb1a2241cbb1d5a067e4cd7`)

From a fresh clone:

```bash
lake exe cache get
./scripts/verify_lean.sh
```

[`scripts/verify_lean.sh`](./scripts/verify_lean.sh) verifies:
1. Module headers and source file limits (`scripts/check-lean-sources.py`).
2. Zero `sorry`, `admit`, custom `axiom`, or `native_decide` across `TxGraffiti1/`, `TxGraffiti1Proof.lean`, and `Solution.lean`.
3. Clean compilation of `TxGraffiti1Proof` and `Solution`.
4. Kernel axiom audit via [`TxGraffiti1/AxiomAudit.lean`](./TxGraffiti1/AxiomAudit.lean), confirming all audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Palomar Comparator Verification

Requires `bwrap` (bubblewrap):

```bash
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

Verified locally to accept `Solution` with `"Your solution is okay!"` across Lean's default kernel, `nanoda`, and `con-ron` (`12,458` declarations accepted).

---

## Repository Map

| Path | Lines | Role |
|---|---:|---|
| `TxGraffiti1/Defs.lean` | 70 | Exact `FormalConjecturesForMathlib` graph-invariant definitions |
| `TxGraffiti1/CaroWei.lean` | 184 | Proof of the Caro–Wei independence-number lower bound |
| `TxGraffiti1/GuptaBound.lean` | 595 | Proof of Gupta's annihilation-number Caro–Wei and connected $\Delta = 2$ bounds |
| `TxGraffiti1/HHSwitch.lean` | 1,391 | Majorization (`dom`), elementary switches (`ElemStep`), and Havel–Hakimi transfer |
| `TxGraffiti1/ResidueBound.lean` | 2,405 | Closed `dom`/`inv` Havel–Hakimi elimination invariant and proof of $R(G) \le \alpha(G)$ |
| `TxGraffiti1/TxGraffiti1Unconditional.lean` | 76 | Combined unconditional proof of TxGraffiti Conjecture 1 |
| `TxGraffiti1/AxiomAudit.lean` | 12 | Kernel axiom dependency checks (`#print axioms`) |
| `TxGraffiti1Proof.lean` | 5 | Root library entrypoint |
| `Challenge.lean` | 88 | Self-contained Palomar Comparator benchmark statement (deliberate `sorry`) |
| `Solution.lean` | 25 | Matching machine-checked solution declaration |
| `scripts/verify_lean.sh` | 45 | Build and axiom verification gate |
| `scripts/verify-comparator.sh` | 40 | Multi-kernel Palomar Comparator check (`Lean`, `nanoda`, `con-ron`) |
| `scripts/check-lean-sources.py` | 43 | Module header and file size check |

---

## AI-Assisted Provenance & Black-Box Workflow

- **Mathematical Lineage:** TxGraffiti Conjecture 1 was conjectured by Randy Davila, Boris Brimkov, and Ryan Pepper (`arXiv:2507.17780`) and proved by Chakshu Gupta (`arXiv:2606.29553`). The statement formalized here matches Google DeepMind's `formal-conjectures` benchmark (`FormalConjectures/Arxiv/2507.17780/1.lean`).
- **AI-Assisted Disclosure:** Built using **Google Antigravity Orchestrator with Gemini 4 Neon Medium** (subscription-based usage; builds executed locally on a Dell Precision 7820 Tower; roughly a couple of hours), with **GitHub Copilot Fusion (free tier, $0)** additionally used for a minor independent pre-submission verification pass on repository structure, benchmark correspondence, and Palomar metadata. Python scripts were used only as untrusted finite sanity checks prior to Lean kernel verification. The human author is not a specialist in graph theory or Havel–Hakimi combinatorics and uses Lean as a **black-box kernel verification boundary**: checking the statement definitions in `Challenge.lean` / `TxGraffiti1/Defs.lean`, zero-`sorry` and standard-axiom audits (`AxiomAudit.lean`), and multi-kernel Comparator equivalence, while the internal Lean proofs and accompanying paper exposition were drafted by AI.
- **Paper:** [`paper/TxGraffiti1.pdf`](./paper/TxGraffiti1.pdf)
