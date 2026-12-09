module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Directed.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Directed.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.DirectedReflect
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.DirectedGeneral

/-! # Proofs: the two-request example -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.DirectedExample

open LocallyNameless (Refinement HasType)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Ordered.Directed (DirSig dirTheory)
open LetSeq.StraightLine.Structural (Log)
open Ordered.Directed (dirModel)
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

local notation "U" => (Silmaril.unit : Ty Empty)
local notation "C2" => Silmaril.coprod (Silmaril.unit : Ty Empty) Silmaril.unit

theorem forward_proof :
    Refinement false Γ₀ (Ordered.caseTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2))) .nil
      (.let₁ (.op .lo .unit) (.case (.bv 0) (.op .lo .unit) (.op .hi .unit)))
      (.let₁ (.op .hi .unit) (.case (.bv 0) (.op .hi .unit) (.op .hi .unit))) C2 := by
  have lohi : ∀ {n : Nat} {β : BoundCtx (Ty Empty) n},
      Refinement false Γ₀ (Ordered.caseTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2))) β
        (.op DirSig.lo .unit) (.op DirSig.hi .unit) C2 :=
    fun {_ _} => .primitive (Or.inl ⟨.unit, rfl, rfl⟩) (.op .unit) (.op .unit)
  exact .let₁ lohi (.case (Refinement.refl .bv) lohi (Refinement.refl (.op .unit)))

/-- The right program may leave `hi` pending at the empty log; the left one
cannot, since its first request is `lo`. -/
theorem backward_not_proof :
    ¬ Refinement false Γ₀ (Ordered.caseTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2))) .nil
      (.let₁ (.op .hi .unit) (.case (.bv 0) (.op .hi .unit) (.op .hi .unit)))
      (.let₁ (.op .lo .unit) (.case (.bv 0) (.op .lo .unit) (.op .hi .unit))) C2 := by
  intro h
  have hin := drun_le_of_refinement dRight dLeft h (atomEnv atomic_nil)
  have tag := hin (request_tag DirSig.hi (Symbol.unit (Δ := .nil)) _ (atomEnv atomic_nil))
  obtain ⟨c, hc, hcls⟩ := request_one tag
  obtain rfl := (Except.error.inj hc).symm
  rcases hcls with h' | ⟨h', _, _⟩
  · cases (Call.mk.inj h').1
  · cases h'

theorem forwardP_proof :
    Refinement false Γ₀ (Ordered.caseTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2))) βp
      (.let₂ (.bv 0) (.case (.bv 0) (.op .lo (.bv 2)) (.op .hi (.bv 2))))
      (.let₂ (.bv 0) (.case (.bv 0) (.op .hi (.bv 2)) (.op .hi (.bv 2)))) C2 :=
  .let₂ (Refinement.refl .bv)
    (.case (Refinement.refl .bv)
      (.primitive (Or.inl ⟨.bv 2, rfl, rfl⟩) (.op (.bv (ι := 2))) (.op (.bv (ι := 2))))
      (Refinement.refl (.op (.bv (ι := 2)))))

theorem drun_leftP : drun dLeftP ρp =
    (dirModel (Ψ := PEmpty) (S := U) (T := C2)).eval DirSig.lo (PUnit.unit : Val Empty U) := by
  simp [drun, dLeftP, LocallyNameless.Derivation.denote, ρp]
  rfl

theorem drun_rightP : drun dRightP ρp =
    (dirModel (Ψ := PEmpty) (S := U) (T := C2)).eval DirSig.hi (PUnit.unit : Val Empty U) := by
  simp [drun, dRightP, LocallyNameless.Derivation.denote, ρp]
  rfl

/-- At `p = ((), inl ())`, the right program may leave `hi` pending; the left
program runs `lo`, which never does. -/
theorem backwardP_not_proof :
    ¬ Refinement false Γ₀ (Ordered.caseTheory (dirTheory (Ψ := PEmpty) (S := U) (T := C2))) βp
      (.let₂ (.bv 0) (.case (.bv 0) (.op .hi (.bv 2)) (.op .hi (.bv 2))))
      (.let₂ (.bv 0) (.case (.bv 0) (.op .lo (.bv 2)) (.op .hi (.bv 2)))) C2 := by
  intro h
  have hin := drun_le_of_refinement dRightP dLeftP h ρp
  rw [drun_leftP, drun_rightP] at hin
  have tag : (Except.error ⟨DirSig.hi, (PUnit.unit : Val Empty U)⟩, (1 : Log Empty Sig)) ∈
      Tagged.outcomes ((dirModel (Ψ := PEmpty) (S := U) (T := C2)).eval DirSig.hi
        (PUnit.unit : Val Empty U)) :=
    mem_deval.mpr (.inl (mem_pend.mpr (.inl ⟨rfl, rfl⟩)))
  rcases (deval_error (hin tag)).2 with h' | ⟨h', _, _⟩
  · cases (Call.mk.inj h').1
  · cases h'

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.DirectedExample
