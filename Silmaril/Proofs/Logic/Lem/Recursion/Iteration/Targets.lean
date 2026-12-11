module

public import Silmaril.Logic.Lem.Recursion.Iteration.Equations
import Silmaril.Logic.Lem.Core.Library.Thms
import Silmaril.Logic.Lem.Recursion.Iteration.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Proofs
open Core
variable {I : TypeModel} {F : Fragment} {n l : Nat} {d a t : Ty n} {k : Kind}

private theorem self {Γ : Ctx n l} (N : Model (F.sum (Spine.decl t))) (δ : TyEnv n) (ρ : Env δ Γ) :
    (Spine.self t).eval N δ ρ = N _ (.inr .fresh) δ := eq_of_heq (Ref.eval_term _ _ N δ ρ)

private theorem bind_eval {Γ : Ctx n l} (r : Term F ((Γ.push t).push d) t)
    (N : Model (F.sum (Spine.decl (.arr d t)))) (δ : TyEnv n) (ρ : Env δ Γ) :
    (bind r).eval N δ ρ = fun dm => r.eval (N.reduct Hom.left) δ ((ρ.push (N _ (.inr .fresh) δ dm)).push dm) := by
  funext dm
  change (r.map Hom.left).eval N δ ((ρ.push ((Spine.self _).eval N δ ρ dm)).push dm) = _
  rw [self, Term.eval_map]

private theorem pin_eval {Γ : Ctx n l} (i : Term F Γ .nat) (u : Term F Γ (.arr d (countdown a)))
    (N : Model F) (δ : TyEnv n) (ρ : Env δ Γ) :
    (pin i u).eval N δ ρ = fun dm => u.eval N δ ρ dm (i.eval N δ ρ) := rfl

theorem targets_iff (e : Arms F d a k) (g : Hom Data.fragment F)
    (N : Model (F.sum (Spine.decl (.arr d (k.type a)))))
    (std : N.reduct (g.comp Hom.left) = Data.model) :
    ClosedTargets (e.sides g) N ↔ e.Valid N := by
  rw [closedTargets_iff]
  cases e with
  | bounded z c =>
    constructor
    · intro eq δ dm
      funext n
      cases n with
      | zero =>
        have h := congrFun (eq .zero δ) dm
        simp only [Arms.sides, Term.value] at h
        erw [pin_eval, pin_eval, self, bind_eval] at h
        simp only [Term.eval_map, std] at h
        exact h
      | succ n =>
        have h := congrFun (congrFun (eq .succ δ) n) dm
        simp only [Arms.sides, Term.value, Term.eval] at h
        erw [pin_eval, pin_eval, self, bind_eval] at h
        simp only [Term.eval, Term.eval_map, std] at h
        exact h
    · intro h i δ
      cases i <;> simp only [Arms.sides, Term.value, Term.eval]
      · funext dm
        erw [pin_eval, pin_eval, self, bind_eval]
        simp only [Term.eval_map, std]
        exact congrFun (h δ dm) (0 : Nat)
      · funext (j : Nat) dm
        erw [pin_eval, pin_eval, self, bind_eval]
        simp only [Term.eval, Term.eval_map, std]
        exact congrFun (h δ dm) (j+1)
  | unbounded t =>
    constructor
    · intro eq δ dm
      have h := congrFun (eq .tail δ) dm
      simp only [Arms.sides, Term.value] at h
      erw [self, bind_eval] at h
      exact h
    · intro h i δ
      cases i
      simp only [Arms.sides, Term.value]
      erw [self, bind_eval]
      exact funext (h δ)

theorem realized {s t span ts bs pub w after}
    (h : Declares t w s ⟨span, .value (.recursive ts bs)⟩ pub after)
    (std : @Model.reduct w.types _ _ w.data w.runtime = @Data.model w.types) :
    RealizedAt w s bs after := by
  let _ := w.types
  obtain ⟨_, ⟨_, b, o, eq, _, _, rfl, p, q, ok, out⟩, checked⟩ := h
  have valid := p.valid w.runtime o.arms q (ok.validates _ std)
  exact ⟨b, ⟨o, checked⟩, p, q, by cases eq; rfl, out, ok, valid,
    (targets_iff o.arms w.data (w.runtime.sum (p.table w.runtime q)) std).mpr valid⟩

theorem bounded_iff (p : Kernel F d a) (M : Model F) (e : Arms F d a .bounded)
    (ok : e.Validates M p) (v : Model (Spine.decl (.arr d (countdown a)))) :
    e.Valid (M.sum v) ↔ v = p.table M (k := .bounded) () := by
  refine ⟨fun h => ?_, fun eq => eq.symm ▸ p.valid M e () ok⟩
  funext s c δ
  cases c
  funext dm j
  have step := (h δ dm).trans (ok δ dm (v _ .fresh δ dm))
  induction j with
  | zero => exact congrFun step (0 : Nat)
  | succ j ih =>
    funext f x
    have next := congrFun (congrFun (congrFun step (j+1)) f) x
    change _ = (if _ then x else v _ .fresh δ dm j f _) at next
    rw [ih] at next
    exact next

theorem unbounded_iff (p : Kernel F d a) (M : Model F) (e : Arms F d a .unbounded)
    (ok : e.Validates M p) (v : Model (Spine.decl (.arr d (iter a)))) :
    e.Valid (M.sum v) ↔ ∀ δ dm f, (p.loop M δ dm f).Solves (v _ .fresh δ dm f) := by
  constructor
  · intro h δ dm f x
    exact congrFun (congrFun ((h δ dm).trans (ok δ dm _)) f) x
  · intro h δ dm
    exact (funext fun f => funext (h δ dm f)).trans (ok δ dm _).symm

theorem portable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
    (o : Origin w s b) (p : Kernel w.frag o.slot.dict o.state) (q : o.kind.Supply)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.install (o.primitives p q)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      (C.extend Hom.left (Development.primitives o.arms.solutions)))).Model)
    (data : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types) :
    v.lookup (s.key (Source.name b)) = some ⟨⟨o.ps.length, o.slot.type⟩, tail.hom _ (.inr .fresh)⟩ ∧
      letI := A.val.types
      let N := A.val.terms.reduct tail.hom
      o.arms.Valid N ∧ ClosedTargets (o.arms.sides w.data) N := by
  let _ := A.val.types
  let D := C.extend Hom.left (Development.primitives o.arms.solutions)
  have dc := (Development.inclusion P tail D).data
  have adm := ((Development.inclusion P tail D).reduct A).property
  change A.val.reduct (Development.inclusion P tail D).hom ∈ D.admitted at adm
  erw [Development.inclusion_hom P tail D] at adm dc
  erw [← dc] at data
  erw [Development.Contract.admitted_extend] at adm
  let N := A.val.terms.reduct tail.hom
  have valid : o.arms.Valid N := adm.2.1
  have lookup : (w.install (o.primitives p q)).lookup (s.key (Source.name b)) =
      some ⟨⟨o.ps.length, o.slot.type⟩, .inr .fresh⟩ := by
    simp only [Elaboration.World.install, Elaboration.World.batch, Origin.primitives, Plan.names, ite_true]
    rfl
  exact ⟨tail.lookup lookup, valid, (targets_iff o.arms w.data N data).mpr valid⟩

end Silmaril.Logic.Lem.Recursion.Iteration.Proofs
