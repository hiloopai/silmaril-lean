module

public import Silmaril.Logic.Lem.Recursion.Spine.Equations
public import Silmaril.Logic.Lem.Recursion.Spine.Match
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Equations
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Match

/-! # Original recursive equations after linking and target translation -/

public section

namespace Silmaril.Logic.Lem.Recursion.Spine

open Core

variable {n : Nat} {F : Fragment} {a t : Ty n} {I : TypeModel}

/-- No hypotheses on the curried function or the other imported
functions. The two cases must reconstruct the standard lists. -/
theorem Arms.targets_iff (e : Arms F a t) (l : Hom Lists.fragment F) (N : Model (F.sum (decl t)))
    (std : N.reduct (l.comp Hom.left) = Lists.model) :
    e.Targets l N ↔ e.Valid N :=
  Proofs.targets_iff e l N std

variable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding} (o : Origin w s b)

theorem Origin.forms (u : Elaboration.Body w.frag o.sig.scheme) : o.Forms u :=
  Proofs.forms o u

/-- Follow any subsequent linker history. Every final interpretation
admitting the ordinary definition and preserving the two primitive
libraries satisfies both source equations and their target translations. -/
theorem Origin.portable (q : Compiled o.arms)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (o.world (q.body w.data w.lists)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.define (Elaboration.define (s := o.sig.scheme) (q.body w.data w.lists))))).Model)
    (hd : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types)
    (hl : @Model.reduct A.val.types _ _ v.lists A.val.terms = @Lists.model A.val.types) :
    v.lookup (s.key (Source.name b)) = some ⟨o.sig.scheme, tail.hom _ (.inr .fresh)⟩ ∧
    letI := A.val.types
    o.arms.Valid (A.val.terms.reduct tail.hom) ∧
      o.arms.Targets w.lists (A.val.terms.reduct tail.hom) :=
  Proofs.portable o _ (q.implements _ _) P C tail A hd hl

variable [Lem.Pattern.Observations] (N : Model (w.frag.sum (decl o.sig.result)))
    (std : N.reduct (w.data.comp Hom.left) = Data.model)

theorem Origin.first (δ : TyEnv o.sig.params.length) (xs : List (Val δ o.elt)) :
    ∃ i, Lem.Pattern.First (l := []) (a := .list o.elt) δ (emptyEnv δ)
      xs (o.matrix N std) i (o.arms.value N δ xs) :=
  Proofs.first o N std δ xs

theorem Origin.covers : Lem.Pattern.Covers (o.matrix N std) := by
  intro δ ρ xs
  obtain ⟨i, h⟩ := o.first N std δ xs
  exact ⟨i, _, (show emptyEnv δ = ρ from funext fun i => i.elim0) ▸ h⟩

end Silmaril.Logic.Lem.Recursion.Spine
