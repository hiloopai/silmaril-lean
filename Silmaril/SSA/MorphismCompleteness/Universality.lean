module

public import Silmaril.SSA.MorphismCompleteness.Allocation
public import Silmaril.SSA.MorphismCompleteness.Interleaved
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

import Silmaril.Proofs.SSA.MorphismCompleteness.Universality

/-!
# A failure of C1 for every class containing the standard heap

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/guides/ssa-morphism-models.md` for the exact hypotheses.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.Allocation

open _root_.SSA Ref Nom SepAlg Std AllocationFreshness
open AssertionCompleteness (realize)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Model N sig W} {Γ : Ctx sig}

/-- The first-order formula tests singleton target sets. -/
theorem remainder_iff (C : Cells I) (γ : I.env Γ) (x : I.ty Loc) (g : W) :
    g ∈ (remainder C).sat (γ, x) ↔ ∀ y, y ≠ x → targets C g y ≠ {x} :=
  Proofs.remainder_iff C γ x g

/-- An equivariant relation cannot single out a name outside the support
of all its parameters. Here those parameters are a location and a state. -/
theorem fresh_remainder (A : World) (γ : A.interp.model.env Γ)
    (x : A.interp.model.ty Loc) (g : A.interp.State)
    (h : Disjoint (supp (𝔸 := A.interp.Names) x) (supp g)) :
    g ∈ (remainder A.cells).sat (γ, x) :=
  Proofs.fresh_remainder A γ x g h

/-- Universal framed validity. Pure constructors, actions, heaps and
points-to can vary. This uses only the displayed properties of `World`. -/
theorem valid (A : World) :
    EqReg (.arr Loc (post A.cells) .one) (realize A.interp.model (direct (Γ := Γ)))
      (realize A.interp.model indirect) .top :=
  Proofs.valid A

/-- The target relation specializes to ordinary heap lookup. -/
theorem standard_targets (w : Heap N) (y x : N) :
    x ∈ targets (standardCells N) w y ↔ w.val y = some (.name x) :=
  Proofs.standard_targets w y x

/-- At the standard heap the common assertion excludes every dangling
pointer to the new address. -/
theorem standard_post :
    (post (standardCells N) (Γ := Γ)).Entails unreferenced :=
  Proofs.standard_post

/-- Section 4.1 presupposes both typings at any grades. For a sound
table, this check on its entries implies the bound after *all* substitutions. -/
theorem typed_entries {G : Specs (model N)} {E : EffAlg (model N)}
    (hs : G.sp .alloc = allocSpec) (sound : ∀ {j}, Der G E j → j.Valid)
    (typed : ∀ {Γ l} (L : LTyR (model N) Γ l) r s P,
      G.ax L r s P → Typed G E L r P ∧ Typed G E L s P) : BoundedEntries G :=
  Proofs.typed_entries hs sound typed

/-- This equation is valid universally, yet fails at the standard proof
oracle even with interleaved (Ext) and sound, bounded table entries. -/
theorem not_provable {G : Specs (model N)} (E : EffAlg (model N))
    (hs : G.sp .alloc = allocSpec) (hv : ∀ f, (G.sp f).Valid (G.fresh f))
    (ha : ∀ {Γ l} (L : LTyR (model N) Γ l) r s P, G.ax L r s P → EqReg L r s P)
    (hb : BoundedEntries G) :
    ¬ WithExt G E (.eqReg (.arr Loc (post (standardCells N)) .one)
      (realize (model N) (direct (Γ := []))) (realize (model N) indirect) .top) :=
  Proofs.not_provable E hs hv ha hb

/-- Failure of the existing `Language.C1` with no restriction on the
model class beyond the properties of `World` and standard membership.
The derivation has the original specifications and semantic entailments. -/
theorem not_C1 (admitModel : World → Prop) (h : admitModel (standard N)) (E : EffAlg (model N)) :
    ¬ (language (fun i : {A // admitModel A} => i.val)).C1 ⟨standard N, h⟩ (specs N) E :=
  Proofs.not_C1 admitModel h E

end Silmaril.SSA.MorphismCompleteness.Allocation
