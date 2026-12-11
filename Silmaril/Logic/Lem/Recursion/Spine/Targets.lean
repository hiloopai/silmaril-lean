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

/-- For nonempty input, separating the empty row preserves the first
successful result, even for overlapping head patterns. -/
theorem Split.scan_cons {ns ix b} (d : Split ns b ix) {e rs} (shape : b.body.val = .cases (some e) rs)
    {α : Type} (test : Row → Option α)
    (miss : ∀ p, rowPattern p.val = .list [] → test (p, d.base) = none) :
    rs.findSome? test = (d.rows.map ConsArm.row).findSome? test :=
  Proofs.scan_cons d shape test miss

/-- The first empty pattern in the literal source supplies the base. -/
theorem Split.scan_nil {ns ix b} (d : Split ns b ix) {e rs} (shape : b.body.val = .cases (some e) rs) :
    (rs.findSome? fun r => if rowPattern r.1.val matches .list [] then some r.2 else none) = some d.base :=
  Proofs.scan_nil d shape

variable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding} (o : Origin w s b)

theorem Focus.restore_eval (M : Model F) (δ : TyEnv n) (p : Focus a t) (shadow : Bool)
    {d : Nat} {Γ : Ctx n d} (z : Term F Γ (p.stepType shadow)) (ρ : Env δ Γ) :
    (p.restore shadow z).eval M δ ρ = p.restoreValue shadow (z.eval M δ ρ) :=
  Proofs.restore_eval M δ p shadow z ρ

theorem bindSelf_eval {d : Nat} {Γ : Ctx n d} (z : Term F (Γ.push t) t)
    (N : Model (F.sum (decl t))) (δ : TyEnv n) (ρ : Env δ Γ) :
    (bindSelf z).eval N δ ρ = z.eval (N.reduct Hom.left) δ (ρ.push (N _ (.inr .fresh) δ)) :=
  Proofs.bindSelf_eval z N δ ρ

/-- Transport any certified spine through later definitions and primitive imports. -/
theorem Arms.portable {k : Elaboration.Key} (e : Arms w.frag a t)
    (u : Elaboration.Body w.frag ⟨n, t⟩) (ok : e.Implements w.data w.lists u)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.extend k ⟨n, t⟩ u) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.define (Elaboration.define (s := ⟨n, t⟩) u)))).Model)
    (hd : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types)
    (hl : @Model.reduct A.val.types _ _ v.lists A.val.terms = @Lists.model A.val.types) :
    v.lookup k = some ⟨⟨n, t⟩, tail.hom _ (.inr .fresh)⟩ ∧
    letI := A.val.types
    (A.val.terms.reduct tail.hom).reduct (w.data.comp Hom.left) = Data.model ∧
    (A.val.terms.reduct tail.hom).reduct (w.lists.comp Hom.left) = Lists.model ∧
    e.Valid (A.val.terms.reduct tail.hom) ∧ e.Targets w.lists (A.val.terms.reduct tail.hom) :=
  Proofs.portable e u ok P C tail A hd hl

theorem Origin.forms (u : Elaboration.Body w.frag o.sig.scheme) : o.Forms u :=
  let a := Elaboration.Extension.add w _ o.sig.scheme u o.fresh
  ⟨Elaboration.Lowers.map a o.baseChecked, Elaboration.Lowers.map a o.stepChecked⟩

/-- No termination or validity hypothesis. Substituting the new
global agrees with supplying any candidate to the two checked arms. -/
theorem Origin.arm_value (N : Model (w.frag.sum (decl o.sig.result))) (δ : TyEnv o.sig.params.length)
    (xs : List (Val δ o.elt)) :
    o.arms.value N δ xs = o.value (N.reduct Hom.left) δ (N _ (.inr .fresh) δ) xs :=
  Proofs.arm_value o N δ xs

theorem Origin.valid_iff (N : Model (w.frag.sum (decl o.sig.result))) :
    o.arms.Valid N ↔ o.Equations N := by
  simp only [Arms.Valid, o.arm_value, Origin.Equations]
  rfl

theorem Origin.targets_iff (N : Model (w.frag.sum (decl o.sig.result)))
    (std : N.reduct (w.lists.comp Hom.left) = Lists.model) :
    o.arms.Targets w.lists N ↔ o.Equations N :=
  (o.arms.targets_iff w.lists N std).trans (o.valid_iff N)

/-- Use directly with the semantic installation witness from
`RealizedAt`. This covers every body implementing the original
equations, without knowing which fold the checker emitted. -/
theorem Origin.portable_of_implements (u : Elaboration.Body w.frag o.sig.scheme)
    (ok : o.arms.Implements w.data w.lists u) (P : Development.InstallPolicy)
    (C : Development.Contract w.frag) (tail : Elaboration.Extension (o.world u) v)
    (A : (Development.Signature.mk v (Development.follow P tail (C.define (Elaboration.define u)))).Model)
    (hd : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types)
    (hl : @Model.reduct A.val.types _ _ v.lists A.val.terms = @Lists.model A.val.types) :
    v.lookup (s.key (Source.name b)) = some ⟨o.sig.scheme, tail.hom _ (.inr .fresh)⟩ ∧
    letI := A.val.types
    o.Equations (A.val.terms.reduct tail.hom) ∧ o.arms.Targets w.lists (A.val.terms.reduct tail.hom) := by
  let _ := A.val.types
  obtain ⟨lookup, _, _, valid, targets⟩ := o.arms.portable u ok P C tail A hd hl
  exact ⟨lookup, (o.valid_iff _).mp valid, targets⟩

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
  (o.arms.portable _ (q.implements _ _) P C tail A hd hl).imp_right fun h => h.2.2

theorem Origin.head_matches {P : Lem.Pattern.Linker.Profile}
    (h : Lem.Pattern.Linker.Origin P w s.visible o.sig.params [Source.name b, o.split.tl]
      ((one (.list o.elt)).push o.sig.result) (.cases none o.split.heads)
      (.arr o.elt (o.pos.stepType o.split.reuses)) o.step.erase) : o.HeadMatches P :=
  Proofs.head_matches o h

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
