#!/usr/bin/env python3
"""Code Generator for Lean 4.37.0 Sharded Laplace-Fourier-SDP Certificate Leaves and Partition Tree.

Reads `certificate_lab/production_cert/nextgen_certificate.json` and emits:
  1. `lean/Erdos791/Erdos791/CertLeaves/Chunk00.lean` .. `Chunk29.lean` (25 leaves per shard),
  2. `lean/Erdos791/Erdos791/LaplaceSdpTree.lean` (master partition tree and exported `Finset ℕ` bound).
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence


ROOT_DIR = Path(__file__).resolve().parent.parent.parent
CERT_JSON_PATH = ROOT_DIR / "certificate_lab/production_cert/nextgen_certificate.json"
LEAN_PKG_DIR = ROOT_DIR / "lean/Erdos791/Erdos791"
LEAVES_DIR = LEAN_PKG_DIR / "CertLeaves"
TREE_LEAN_PATH = LEAN_PKG_DIR / "LaplaceSdpTree.lean"

CHUNK_SIZE = 25

MIT_ATTRIBUTION = """  ------------------------------------------------------------------------
  Attribution & License Notice for Adapted Algebraic / Fejér-Riesz SOS Primitives:

  Portions of the certificate verification data structures and Fejér-Riesz-Lukács
  arc SOS schemas are adapted and generalized from the open-source Lean 4
  formalization by Micael Zaretsky under the MIT License:

  MIT License

  Copyright (c) 2026 Micael Zaretsky

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the "Software"), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.
  ------------------------------------------------------------------------"""


def fmt_int_arg(val: int) -> str:
    return f"({val})" if val < 0 else str(val)


def fmt_int_list(vals: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(v)) for v in vals) + "]"


def fmt_pair_list(pairs: Sequence[Sequence[int]]) -> str:
    return "[" + ", ".join(f"({int(p[0])}, {int(p[1])})" for p in pairs) + "]"


def fmt_cones(cones: Sequence[Optional[Sequence[int]]]) -> str:
    items: List[str] = []
    for c in cones:
        if c is None:
            items.append("none")
        else:
            x1, y1, d1, x2, y2, d2 = (int(v) for v in c)
            items.append(f"some ⟨{x1}, {y1}, {d1}, {x2}, {y2}, {d2}⟩")
    return "[" + ", ".join(items) + "]"


def fmt_psd_blocks(blocks: Sequence[Dict[str, Any]]) -> str:
    blk_strs: List[str] = []
    for blk in blocks:
        d_q = int(blk["D_Q"])
        d_weights = [int(w) for w in blk["d_weights"]]
        v_vectors = [[int(x) for x in vec] for vec in blk["v_vectors"]]
        if len(d_weights) != len(v_vectors):
            raise ValueError(f"Mismatched d_weights / v_vectors length in block r={blk.get('r')}")
        factors_str = "[" + ", ".join(
            f"({dj}, {fmt_int_list(vj)})" for dj, vj in zip(d_weights, v_vectors)
        ) + "]"
        blk_strs.append(f"({d_q}, {factors_str})")
    return "[" + ", ".join(blk_strs) + "]"


def emit_leaf_lean(lf: Dict[str, Any], idx: int) -> str:
    if int(lf.get("leaf_index", idx)) != idx:
        raise ValueError(f"Leaf index mismatch at {idx}")
    lines: List[str] = []
    lines.append(f"def leaf_{idx}_cones : List (Option ConeData) :=")
    lines.append(f"  {fmt_cones(lf['cones'])}")
    lines.append("")
    lines.append(f"private def leaf_{idx} : LeafCert := {{")
    lines.append(f"  cones := leaf_{idx}_cones")
    lines.append(f"  D_pqK := {int(lf['D_pqK'])}")
    lines.append(f"  D_pqG := {int(lf['D_pqG'])}")
    lines.append(f"  w0_num := {int(lf['w0_num'])}")
    lines.append(f"  M_base_num := {int(lf['M_base_num'])}")
    lines.append(f"  delta_M_num := {int(lf['delta_M_num'])}")
    lines.append(f"  wp_num := {fmt_int_list(lf['wp_num'])}")
    lines.append(f"  wm_num := {fmt_int_list(lf['wm_num'])}")
    lines.append(f"  ur_num := {fmt_int_list(lf['ur_num'])}")
    lines.append(f"  vr_num := {fmt_int_list(lf['vr_num'])}")
    lines.append(f"  ar_num := {fmt_int_list(lf['ar_num'])}")
    lines.append(f"  br_num := {fmt_int_list(lf['br_num'])}")
    lines.append(f"  u_eff_num := {fmt_int_list(lf['u_eff_num'])}")
    lines.append(f"  v_eff_num := {fmt_int_list(lf['v_eff_num'])}")
    lines.append(f"  PKr := {fmt_int_list(lf['PKr'])}")
    lines.append(f"  QKr := {fmt_int_list(lf['QKr'])}")
    lines.append(f"  PG := {fmt_pair_list(lf['PG'])}")
    lines.append(f"  QG := {fmt_pair_list(lf['QG'])}")
    if not bool(lf["has_psd"]):
        lines.append("  psd := none")
    else:
        psd = lf["psd"]
        lines.append("  psd := some {")
        lines.append(f"    D_pqW := {int(psd['D_pqW'])}")
        lines.append(f"    Wmax_num := {int(psd['Wmax_num'])}")
        lines.append(f"    sr_num := {fmt_int_list(psd['sr_num'])}")
        lines.append(f"    pr_num := {fmt_int_list(psd['pr_num'])}")
        lines.append(f"    qr_num := {fmt_int_list(psd['qr_num'])}")
        lines.append(f"    PW := {fmt_pair_list(psd['PW'])}")
        lines.append(f"    QW := {fmt_pair_list(psd['QW'])}")
        lines.append(f"    blocks := {fmt_psd_blocks(psd['psd_blocks'])}")
        lines.append("  }")
    lines.append("}")
    lines.append("")
    lines.append(f"theorem leaf_{idx}_valid : ValidLeafCones leaf_{idx}_cones :=")
    lines.append(f"  ⟨leaf_{idx}, rfl, by decide +kernel⟩")
    lines.append("")
    return "\n".join(lines)


def emit_tree_term(node: Dict[str, Any], indent: int = 2) -> str:
    pad = " " * indent
    arg_pad = " " * (indent + 2)
    kind = node["kind"]
    if kind == "leaf":
        l_idx = int(node["leaf_index"])
        return f"{pad}ConeTree.leaf leaf_{l_idx}_cones"
    r_idx = int(node["split_r"]) - 1
    children = node["children"]
    if kind == "split4":
        ch_strs = [emit_tree_term(ch, indent + 4) for ch in children]
        body = "\n".join(f"{arg_pad}(\n{cs}\n{arg_pad})" for cs in ch_strs)
        return f"{pad}ConeTree.split4 {r_idx}\n{body}"
    if kind == "split4_rot":
        ch_strs = [emit_tree_term(ch, indent + 4) for ch in children]
        body = "\n".join(f"{arg_pad}(\n{cs}\n{arg_pad})" for cs in ch_strs)
        return f"{pad}ConeTree.split4Rot {r_idx}\n{body}"
    if kind == "bisect":
        mx, my, md = (int(v) for v in node["bisect_ray"])
        ch_strs = [emit_tree_term(ch, indent + 4) for ch in children]
        body = "\n".join(f"{arg_pad}(\n{cs}\n{arg_pad})" for cs in ch_strs)
        return f"{pad}ConeTree.bisect {r_idx} {fmt_int_arg(mx)} {fmt_int_arg(my)} {fmt_int_arg(md)}\n{body}"
    raise ValueError(f"Unknown tree_ast kind: {kind!r}")


def emit_valid_term(node: Dict[str, Any], indent: int = 2) -> str:
    pad = " " * indent
    kind = node["kind"]
    if kind == "leaf":
        l_idx = int(node["leaf_index"])
        return f"{pad}leaf_{l_idx}_valid"
    children = node["children"]
    if kind in ("split4", "split4_rot"):
        c0 = emit_valid_term(children[0], indent + 2)
        c1 = emit_valid_term(children[1], indent + 4)
        c2 = emit_valid_term(children[2], indent + 6)
        c3 = emit_valid_term(children[3], indent + 6)
        p2 = " " * (indent + 2)
        p4 = " " * (indent + 4)
        return (
            f"{pad}(And.intro\n{c0}\n"
            f"{p2}(And.intro\n{c1}\n"
            f"{p4}(And.intro\n{c2}\n{c3})))"
        )
    if kind == "bisect":
        cL = emit_valid_term(children[0], indent + 2)
        cR = emit_valid_term(children[1], indent + 2)
        return f"{pad}(And.intro\n{cL}\n{cR})"
    raise ValueError(f"Unknown tree_ast kind: {kind!r}")


def main() -> None:
    with CERT_JSON_PATH.open("r", encoding="utf-8") as fh:
        cert = json.load(fh)

    params = cert["params"]
    metrics = cert["summary_metrics"]
    num_leaves = int(metrics["num_leaves"])
    leaves = cert["leaves"]
    tree_ast = cert["tree_ast"]

    assert len(leaves) == num_leaves == 748, f"Expected 748 leaves, found {len(leaves)}"
    assert int(metrics["c_new_num"]) == 422777
    assert int(metrics["c_new_den"]) == 1000000
    assert int(params["N0_cutoff"]) == 10000000
    assert int(metrics["d_large_num"]) == 489 and int(metrics["d_large_den"]) == 50

    LEAVES_DIR.mkdir(parents=True, exist_ok=True)
    num_chunks = (num_leaves + CHUNK_SIZE - 1) // CHUNK_SIZE
    expected_chunk_files = {f"Chunk{c_idx:02d}.lean" for c_idx in range(num_chunks)}
    for old_file in LEAVES_DIR.glob("Chunk*.lean"):
        if old_file.name not in expected_chunk_files:
            old_file.unlink()
    chunk_names: List[str] = []

    for c_idx in range(num_chunks):
        start_i = c_idx * CHUNK_SIZE
        end_i = min(num_leaves, (c_idx + 1) * CHUNK_SIZE)
        mod_name = f"Chunk{c_idx:02d}"
        chunk_names.append(mod_name)
        chunk_path = LEAVES_DIR / f"{mod_name}.lean"

        header = f"""/-
  Erdős Problem #791 — Laplace-Fourier-SDP Certificate Leaf Shard {mod_name}
  =======================================================================

  Exact integer dual-cone, Fejér-Riesz-Lukács arc SOS, and zero-pivot-safe
  congruence positive semidefiniteness witnesses for partition leaves
  {start_i} through {end_i - 1} (of {num_leaves} total leaves).

{MIT_ATTRIBUTION}
-/

import Erdos791.LaplaceSdpCore

namespace Erdos791.LaplaceSdp

"""
        body_parts = [emit_leaf_lean(leaves[i], i) for i in range(start_i, end_i)]
        footer = "end Erdos791.LaplaceSdp\n"
        full_chunk_text = header + "\n".join(body_parts) + footer
        if not chunk_path.exists() or chunk_path.read_text(encoding="utf-8") != full_chunk_text:
            chunk_path.write_text(full_chunk_text, encoding="utf-8")

    imports_block = "\n".join(f"import Erdos791.CertLeaves.{name}" for name in chunk_names)
    tree_term = emit_tree_term(tree_ast, indent=2)
    valid_term = emit_valid_term(tree_ast, indent=2)

    tree_lean = f"""/-
  Erdős Problem #791 — Complete Phase-Cone Partition Tree & Large-n Theorem
  =========================================================================

  This module assembles all {num_leaves} certified phase-cone partition leaves from
  `Erdos791.CertLeaves.Chunk00` .. `Erdos791.CertLeaves.{chunk_names[-1]}` into the
  inductive Pythagorean partition tree `masterTree`, verifies complete root-to-leaf
  coverage of `(ℚ(i))^{{72}}` via `masterTree_shape` and `masterTree_valid`, and
  establishes the master finite-`n` Laplace-Fourier-SDP bound for nonnegative
  additive 2-bases (`basis_laplace_sdp_large_n`).

{MIT_ATTRIBUTION}
-/

import Erdos791.Basic
import Erdos791.LaplaceSdpCore
{imports_block}

namespace Erdos791.LaplaceSdp

/-- Large-`n` asymptotic threshold `N_0 = 10,000,000` for the Laplace-Fourier-SDP regime. -/
abbrev N0_cutoff : ℕ := 10000000

/-- Rational denominator `1,000,000` of the certified upper bound constant `c_new = 422,777 / 1,000,000`. -/
abbrev DEN_new : ℕ := 1000000

/-- Rational numerator `422,777` of the certified upper bound constant `c_new = 422,777 / 1,000,000`. -/
abbrev NUM_new : ℕ := 422777

/-- Scaled linear finite-`n` coefficient `DEN_new * d_large = 1,000,000 * (489 / 50) = 9,780,000`. -/
abbrev D_large_scaled : ℕ := 9780000

/-- Complete 748-leaf Pythagorean phase-cone partition tree over horizon `R = 72`. -/
def masterTree : ConeTree :=
{tree_term}

/-- Kernel verification that `masterTree` partitions `(ℚ(i))^{{72}}` consistently from `[none]^{{72}}`. -/
theorem masterTree_shape :
    checkTreeShape masterTree (List.replicate R_max_nat none) = true := by
  decide +kernel

/-- Constructive conjunction of all 748 certified leaf proofs across `Chunk00` .. `{chunk_names[-1]}`. -/
theorem masterTree_valid : allLeavesValid masterTree :=
{valid_term}

/-- Master finite-`n` Laplace-Fourier-SDP upper bound for additive 2-bases supported on `{0, ..., n}`:
for every `n ≥ 10,000,000` and every `A : Finset ℕ` satisfying `isAdd2Basis A n`,
`1,000,000 * n ≤ 422,777 * A.card ^ 2 + 9,780,000 * A.card`. -/
theorem basis_laplace_sdp_large_n {{A : Finset ℕ}} {{n : ℕ}}
    (hn : N0_cutoff ≤ n) (h : isAdd2Basis A n) :
    DEN_new * n ≤ NUM_new * A.card ^ 2 + D_large_scaled * A.card := by
  let L : List ℕ := A.toList
  have hnd : L.Nodup := A.nodup_toList
  have hlen : L.length = A.card := A.length_toList
  have hcov : ∀ m : ℕ, m ≤ n → ∃ a ∈ L, ∃ b ∈ L, a + b = m := by
    intro m hm
    rcases h.2 m hm with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, A.mem_toList.mpr ha, b, A.mem_toList.mpr hb, hab⟩
  have hlist := erdos791_laplace_sdp_list masterTree masterTree_shape masterTree_valid hn L hnd hcov
  rw [hlen, ← Nat.pow_two] at hlist
  exact hlist

end Erdos791.LaplaceSdp

namespace Erdos791

export LaplaceSdp (N0_cutoff DEN_new NUM_new D_large_scaled basis_laplace_sdp_large_n)

end Erdos791
"""
    TREE_LEAN_PATH.write_text(tree_lean, encoding="utf-8")
    print(f"Generated {num_chunks} leaf chunk files in {LEAVES_DIR} and {TREE_LEAN_PATH}.")


if __name__ == "__main__":
    main()
