module

public import Silmaril.SSA.IndexedLambdaSSA.Tiers.Transport
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Surface.Reflection

/-!
# Independently checking arities in the LetSeq and LetCase tiers

These new Silmaril comparisons reuse the indexed typing rules for the
λSSA family of Jad Ghalayini and Neel Krishnaswami.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Tiers

open Silmaril.Isotope Morphism

variable {τ ν Φ : Type*} [TypeFormers τ] [DecidableEq ν] [HasTy Φ τ]
  {Γ : Ctx ν τ} {n : Nat} {β : BoundCtx τ n} {A : τ} {p : Profile}

theorem Case.embed_typed_iff (a : LetCase.LocallyNameless.Tm ν Φ n) :
    LetIter.LocallyNameless.HasType Φ Γ β (CaseIter.embed a) A ↔
      LetCase.LocallyNameless.HasType Φ Γ β a A :=
  ⟨Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Surface.caseIter, CaseIter.embed_hasType⟩

theorem Seq.embed_typed_iff (a : LetSeq.LocallyNameless.Tm ν Φ n) :
    LetIter.LocallyNameless.HasType Φ Γ β (embed a) A ↔
      LetSeq.LocallyNameless.HasType Φ Γ β a A :=
  (Case.embed_typed_iff _).trans
    ⟨Silmaril.Proofs.SSA.IndexedLambdaSSA.Tiers.Surface.seqCase, SeqCase.embed_hasType⟩

theorem Seq.typed_lower (a : Term p ν Φ n) (h : Iter.Typed Γ β a.val A) :
    LetSeq.LocallyNameless.HasType Φ Γ β a.lower A :=
  (embed_typed_iff _).mp ((embed_lower a).symm ▸ h.expand)

theorem Case.typed_lower (a : Term p ν Φ n) (h : Iter.Typed Γ β a.val A) :
    LetCase.LocallyNameless.HasType Φ Γ β a.lower A :=
  (embed_typed_iff _).mp ((embed_lower a).symm ▸ h.expand)

theorem Seq.typed_quote (p : Profile) {a : LetSeq.LocallyNameless.Tm ν Φ n}
    (h : LetSeq.LocallyNameless.HasType Φ Γ β a A) : Iter.Typed Γ β (quote p a).val A :=
  Iter.typed_quote p ((embed_typed_iff _).mpr h)

theorem Case.typed_quote (p : Profile) {a : LetCase.LocallyNameless.Tm ν Φ n}
    (h : LetCase.LocallyNameless.HasType Φ Γ β a A) : Iter.Typed Γ β (quote p a).val A :=
  Iter.typed_quote p ((embed_typed_iff _).mpr h)

end Silmaril.SSA.IndexedLambdaSSA.Tiers
