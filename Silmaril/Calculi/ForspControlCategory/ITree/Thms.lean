module

public import Silmaril.Calculi.ForspControlCategory.Ports.Thms
public import Silmaril.Calculi.ForspITree.Thms

/-! # Observing the shared unbounded Forsp interaction tree -/

public section
namespace Silmaril.Calculi.ForspControlCategory

open ForspControl
open Silmaril.Isotope.LambdaSSA (Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Eval)

variable {α Φ W : Type} {rel : Spec α Φ W} {input : Env α} {instr : Instr α Φ W}
  {m n : Nat} {xs : Code α Φ} {s : W} {out : Store α Φ W}

theorem itree_region_iff (H : Exact rel input instr) (r : Region Φ) :
    ForspITree.Returns rel (ForspITree.code rules (.list (region 0 r)) ⟨library, xs, s⟩) (.ok out) ↔
      ∃ k v t, Eval instr input r s k v t ∧ out = ⟨library, box (transfer k v) :: xs, t⟩ :=
  ForspITree.code_iff.trans (region_iff H r)

theorem Realizes.itree {p : Program α Φ} {f : Arrow α W m n}
    (h : Realizes rel p f) (i : Port α W m) :
    ForspITree.Returns rel (ForspITree.code rules p.body (frame xs i)) (.ok out) ↔
      ∃ j, (i, j) ∈ f.rel ∧ out = frame xs j :=
  ForspITree.code_iff.trans (h xs i out)

theorem itree_compile_iff {a : Entries Φ m} (H : Exact rel input instr)
    (ha : Bounded input instr a n) (i : Port α W m) :
    ForspITree.Returns rel (ForspITree.code rules (compile a).body (frame xs i)) (.ok out) ↔
      ∃ j, (i, j) ∈ (sourceRel input instr a n).rel ∧ out = frame xs j :=
  (compile_realizes H ha).itree i

end Silmaril.Calculi.ForspControlCategory
