module

public import Silmaril.Calculi.SSABridge.Fragments.Defs
public import Silmaril.Calculi.SSABridge.Image.Thms
public import Silmaril.SSA.Isotope.LetParIter.Thms
import Silmaril.Proofs.Calculi.SSABridge.Fragments

/-! # LetSeq, LetCase and LetParIter through Neel Krishnaswami's λ_iter -/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope Isotope.Morphism
open LetCase.LocallyNameless

variable {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A B : S.Ty} {ε : SSA.Eff}

@[simp] theorem embed_toCase (v : SSA.Tm S .pure Γ A) : CaseIter.embed (toCase v) = toIter v :=
  Proofs.embed_toCase v

theorem toCase_typed (v : SSA.Tm S .pure Γ A) :
    HasType (Op S) .nil (context Γ) (toCase v) (typeCode A) :=
  Proofs.toCase_typed v

theorem toCase_pure (v : SSA.Tm S .pure Γ A) : Pure false (toCase v) :=
  Proofs.toCase_pure v

theorem toCase_image (t : Tm Empty (Op S) Γ.length) :
    (∃ v : SSA.Tm S .pure Γ A, toCase v = t) ↔
      HasType (Op S) .nil (context Γ) t (typeCode A) ∧ Pure false t :=
  Proofs.toCase_image t

theorem toCase_ren (v : SSA.Tm S .pure Γ A) (ρ : SSA.Ren Γ Δ) :
    toCase (v.ren ρ) = (toCase v).rename (renMap ρ) := by
  apply CaseIter.embed_injective
  rw [CaseIter.embed_rename, embed_toCase, embed_toCase, toIter_ren]

theorem toCase_subst (v : SSA.Tm S .pure Γ A) (σ : SSA.Subst Γ Δ) :
    toCase (v.subst σ) = (toCase v).bsubst (caseSubst σ) :=
  Proofs.toCase_subst v σ

/-- Loop-free terms may still use effectful instructions. -/
theorem case_representable {t : Tm Empty (Op S) Γ.length}
    (d : HasType (Op S) .nil (context Γ) t (typeCode A)) :
    ∃ a : SSA.Tm S .imp Γ A, toIter a = CaseIter.embed t :=
  (toIter_image _).2 (CaseIter.embed_hasType d)

theorem seq_representable {t : LetSeq.LocallyNameless.Tm Empty (Op S) Γ.length}
    (d : LetSeq.LocallyNameless.HasType (Op S) .nil (context Γ) t (typeCode A)) :
    ∃ a : SSA.Tm S .imp Γ A, toIter a = CaseIter.embed (SeqCase.embed t) :=
  case_representable (SeqCase.embed_hasType d)

@[simp] theorem recover_toParIter (a : SSA.Tm S ε Γ A) :
    LetParIter.toLetIter? (toParIter a) = some (toIter a) :=
  LetParIter.toLetIter?_embed _

theorem toParIter_ren (a : SSA.Tm S ε Γ A) (ρ : SSA.Ren Γ Δ) :
    toParIter (a.ren ρ) = (toParIter a).rename (renMap ρ) := by
  rw [toParIter, toIter_ren, LetParIter.embed_rename, toParIter]

theorem toParIter_subst (a : SSA.Tm S ε Γ A) (σ : SSA.Subst Γ Δ) :
    toParIter (a.subst σ) = (toParIter a).bsubst (fun i => LetParIter.embed (substitution σ i)) := by
  rw [toParIter, toIter_subst, LetParIter.embed_bsubst, toParIter]

theorem toParIter_pure (v : SSA.Tm S .pure Γ A) : Parallel.Pure false (toParIter v) :=
  LetParIter.embed_pure (toIter_pure v)

variable [Subtyping (Silmaril.Ty S.Base)]

/-- Native parallel pairing agrees with the translated sequential pair for pure operands. -/
theorem parallel_pair (v : SSA.Tm S .pure Γ A) (w : SSA.Tm S .pure Γ B) :
    LetParIter.Equiv false .nil (.par (parDerivation v) (parDerivation w))
      (parDerivation (.pair v w)) :=
  .purePair (toParIter_pure v) (toParIter_pure w) _ _

open LetIter.ProofRelevant.Semantics

universe u

/-- On the sequential image the choice of parallel pairing cannot change the result. -/
theorem toParIter_denote [TypeModel.{0, u} (Silmaril.Ty S.Base)]
    {m : Type u → Type u} [Monad m] [Elgot.Iterate m] [InstructionModel (Op S) (Ty S.Base) Bool m]
    (P : Elgot.ParallelPairing m) (a : SSA.Tm S ε Γ A)
    (γ : CtxDen (.nil : Ctx Empty (Ty S.Base))) (ρ : BoundDen (context Γ)) :
    LetParIter.denote (ε := Bool) P (parDerivation a) γ ρ =
      denote (ε := Bool) (LetParIter.nativeTyping (derivation a)) γ ρ :=
  LetParIter.denote_embed P (derivation a) γ ρ

end Silmaril.Calculi.SSABridge
