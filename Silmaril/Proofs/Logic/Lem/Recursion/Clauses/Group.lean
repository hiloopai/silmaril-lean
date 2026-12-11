module

public import Silmaril.Logic.Lem.Recursion.Clauses.Source
public import Silmaril.Logic.Lem.Recursion.Spine.Targets
import Silmaril.Logic.Lem.Directives.Inline.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Proofs
open Core
variable {F : Fragment} {n : Nat} {a b g : Ty n} {I : TypeModel} (e : Group F a b g)

private theorem row {d : Nat} {Γ : Ctx n d} (u : Term F ((Γ.push (fn a b)).push g) b)
    (N : Model (F.sum (Spine.decl (fn a b)))) (δ : TyEnv n) (ρ : Env δ Γ) (xs : List (Val δ a)) :
    (Spine.bindSelf ((Spine.Focus.here (a := a) b).insert
      (Directives.Inline.apply (.lam u) (Spine.Ordered.weaken e.peer)))).eval N δ ρ xs =
    u.eval (N.reduct Hom.left) δ ((ρ.push (N _ (.inr .fresh) δ)).push (e.peer.value (N.reduct Hom.left) δ)) := by
  let z := Directives.Inline.apply (.lam u) (Spine.Ordered.weaken e.peer)
  let η := ρ.push (N _ (.inr .fresh) δ)
  let M := N.reduct Hom.left
  erw [Spine.bindSelf_eval]
  refine (congrFun (Spine.Focus.restore_eval M δ (.here (a := a) b) true z η) xs).trans ?_
  change z.eval M δ η = _
  unfold z
  erw [Directives.Inline.eval_apply, Spine.Ordered.weaken_eval]
  rfl

theorem valid_iff (N : Model (F.sum (Spine.decl (fn a b)))) :
    e.arms.Valid N ↔ ∀ δ, e.Equations (N.reduct Hom.left) δ (N _ (.inr .fresh) δ)
      (e.peer.value (N.reduct Hom.left) δ) := by
  constructor
  · intro h δ
    exact ⟨rfl, (h δ []).trans (row e e.nil N δ _ []),
      fun x xs => (h δ (x :: xs)).trans (row e e.cons N δ _ (x :: xs))⟩
  · rintro h δ (_|⟨x, xs⟩)
    · exact (h δ).2.1.trans (row e e.nil N δ _ []).symm
    · exact ((h δ).2.2 x xs).trans (row e e.cons N δ _ (x :: xs)).symm

theorem implements (q : Spine.Compiled e.arms) (D : Hom Data.fragment F) (L : Hom Lists.fragment F) :
    e.Implements D L (q.body D L) := by
  intro T N hd hl f h
  let _ := T
  have both := (valid_iff e (N.sum f)).symm.trans (q.implements D L T N hd hl f)
  constructor
  · intro eq
    have peer : h = (Elaboration.define (s := ⟨n, g⟩) e.peer).model N := by
      funext s c δ
      cases c
      exact (eq δ).1
    subst h
    exact ⟨both.mp eq, rfl⟩
  · rintro ⟨hf, rfl⟩
    exact both.mpr hf

theorem first_eq {s : Elaboration.Scope} {α} (m : Rows s) (xs : List α) :
    m.first xs = some (if xs.isEmpty then m.zero else m.more) := by
  obtain ⟨_, _, _, _, hc, _⟩ := m.cons
  have ne : Source.name m.other ≠ Source.name m.zero := by
    intro h
    exact (List.nodup_cons.mp m.distinct).1 (by simp [h])
  have diff : (Source.name m.other == Source.name m.zero) = false := by simp [ne]
  unfold Rows.first Rows.bindings
  cases m.position <;> cases m.consFirst <;> cases xs <;>
    simp [Position.arrange, List.find?, m.nil, hc, m.same, diff]

end Silmaril.Logic.Lem.Recursion.Clauses.Proofs
