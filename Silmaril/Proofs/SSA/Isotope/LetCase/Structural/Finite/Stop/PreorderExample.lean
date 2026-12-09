module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Preorder.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PreorderGeneral

/-! # Proofs: the six-primitive example -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PreorderExample

open LocallyNameless (Refinement)
open Reply (Γ₀)
open Ordered.Preorder (PSig preTheory)
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit
local notation "Q" => Ordered.caseTheory (preTheory (K := Unit) (P := fun _ => Lvl)
  (src := fun _ => U) (trg := fun _ => C2))

/-- Two requests below two requests: `let y = a() in b() ⊑ let y = c() in c()`. -/
theorem two_proof :
    Refinement false Γ₀ Q .nil
      (.let₁ (.op (prim .a) .unit) (.op (prim .b) .unit))
      (.let₁ (.op (prim .c) .unit) (.op (prim .c) .unit)) C2 :=
  .let₁ (.primitive (Or.inl ⟨(), .a, .c, .unit, rfl, rfl, rfl⟩) (.op .unit) (.op .unit))
    (.primitive (Or.inl ⟨(), .b, .c, .unit, rfl, rfl, rfl⟩) (.op .unit) (.op .unit))

/-- The reverse fails: the right program may leave `c` pending, and `c ≰ a`. -/
theorem two_not_proof :
    ¬ Refinement false Γ₀ Q .nil
      (.let₁ (.op (prim .c) .unit) (.op (prim .c) .unit))
      (.let₁ (.op (prim .a) .unit) (.op (prim .b) .unit)) C2 := by
  intro h
  have hin := orun_le_of_refinement (dTwo .c .c) (dTwo .a .b) h (fun i => i.elim0)
  have tag := hin (request_tag_pre (prim .c) (Symbol.unit (Δ := .nil)) _ (fun i => i.elim0))
  obtain ⟨cl, hc, p', hp', hcall⟩ := request_one_pre tag
  obtain rfl := (Except.error.inj hc).symm
  obtain ⟨hsig, _⟩ := Call.mk.inj hcall
  obtain ⟨_, hpp⟩ := PSig.mk.inj hsig
  obtain rfl := eq_of_heq hpp
  exact absurd (show Lvl.leb .c .a = true from hp') (by decide)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PreorderExample
