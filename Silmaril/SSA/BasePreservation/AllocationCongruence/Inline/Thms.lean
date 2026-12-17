module

public import Silmaril.SSA.BasePreservation.AllocationCongruence.Inline.Defs
public import Silmaril.SSA.BasePreservation.AllocationCongruence.Thms
public import Silmaril.SSA.BasePreservation.InlineModel.Thms
import Silmaril.Proofs.SSA.BasePreservation.AllocationCongruence.Inline.Labels

/-! # Typed allocation expansion restores all four inline judgments

New results for Neel Krishnaswami's *ssa-v2*, base §§4.7–4.8 and S2.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/allocation-congruence.md`. -/

public section
noncomputable section

namespace SSA.BasePreservation.AllocationCongruence.Inline
open Nom Ref SSA.Std SepAlg BaseStructure Standard Escape JointExits ObservedBlock.Example
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
local notation "Md" => model N
local notation "E" => HeapTypicality.effects N
local notation "Done" => LTyR.arr (I := model N) Ty.unit Assn.top Fx.one

open InlineModel

variable (N) (k : ℕ) (σ : Subst Params Δ)

/-! ## Substitution of the original parameters -/

/-- Remove the guarded observation under allocation at any pure actuals. -/
theorem erasure :
    WithAlloc (.eqReg Done ((inlined N k).c.subst σ) ((direct N k).subst σ) ((input N).substS σ)) :=
  Proofs.erasure k σ

/-- The literal reindexed region equation, including the specification and stoup. -/
theorem equation :
    WithAlloc (subst (heapSubst N) (ProducerTest.equation (inlined N k)) σ) :=
  Proofs.equation k σ

/-- Recover the constant label equation at any entry grade. -/
theorem labels (φ : Fx) :
    WithAlloc (subst (heapSubst N) (labelEquation N k φ) σ) :=
  Proofs.labels k σ φ

/-- Retain totality, determinism and nonblocking of the physical scheduler. -/
theorem region :
    WithAlloc (subst (heapSubst N) (regionTyping N k .tot .detNb) σ) :=
  Proofs.region k σ

/-- Retain the full typing of the constant address label around the scheduler. -/
theorem label :
    WithAlloc (subst (heapSubst N) (labelTyping N k .tot .detNb) σ) :=
  Proofs.label k σ

/-- Each of the four judgments weakens by any sort. At `Addr` these are exactly
the judgments refuted by `InlineModel` for the empty table. -/
theorem weakenings (A : sig.Ty) (φ : Fx) :
    WithAlloc (wk A (ProducerTest.equation (inlined N k))) ∧ WithAlloc (wk A (labelEquation N k φ)) ∧
    WithAlloc (wk A (regionTyping N k .tot .detNb)) ∧ WithAlloc (wk A (labelTyping N k .tot .detNb)) := by
  simp only [← wk_subst]
  let τ := Subst.ofRen (Ren.wk (A := A) (Γ := Params))
  exact ⟨equation N k τ, labels N k τ φ, region N k τ, label N k τ⟩

/-- The equation also holds on the restricted domain of fresh inputs. -/
theorem fresh : WithAlloc (ProducerTest.fresh (inlined N k)) :=
  .conseqEq (weakenings N k Addr .one).1 (fun _ _ h => h.1)

/-! ## Limits of the empty-table interpretation -/

/-- The model already fails on an instance with two empty-table endpoint derivations. -/
theorem typed_instance :
    Expansion Done (inlined N k).c.wk
      (expand (numT k) ((observed N k).ren (Ren.wk (A := Addr)).lift)) (input N).wk :=
  let h := AllocationCongruence.endpoints (Γ := Addr :: Params) (L := Done) (Proofs.shifted_body (N := N) k)
  .allocNew h.1 h.2

/-- A single typed `allocNew` contradicts the interpretation. In particular
the instance is underivable with the empty table. -/
theorem separates_tables :
    WithAlloc (instanceEq N k) ∧ ¬ Interpreted (instanceEq N k) ∧ ¬ Proven (instanceEq N k) :=
  let h := Proofs.failure (N := N) k
  ⟨h.1, h.2, fun d => h.2 (InlineModel.sound d)⟩

/-- Even at the displayed input and exit, the fresh-reply congruence rule
is not admissible in the empty table. -/
theorem not_base_fresh :
    ¬ (∀ (r s : RTm Md (Addr :: Addr :: Params) (.arr .unit) .reg),
      Proven (.eqReg Done r s (post (numT k) (input N).wk)) →
      Proven (.eqReg Done (.op .alloc (numT k) r) (.op .alloc (numT k) s) (input N).wk)) :=
  Proofs.not_base_fresh k

end SSA.BasePreservation.AllocationCongruence.Inline
