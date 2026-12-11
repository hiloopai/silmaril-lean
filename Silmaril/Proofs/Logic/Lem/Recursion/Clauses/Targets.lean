module

public import Silmaril.Logic.Lem.Recursion.Clauses.Equations
import Silmaril.Logic.Lem.Recursion.Targets.Thms
import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Proofs
open Core Indreln.Binders

variable {F H : Fragment} {n : Nat} {a b g : Ty n} {I : TypeModel}
  (e : Group F a b g) (ι : Hom F H) (L : Hom Lists.fragment H)
  (f : H.Const ⟨n, fn a b⟩) (h : H.Const ⟨n, g⟩) (N : Model H)

private theorem read {k} {Γ : Ctx n k} {t : Ty n} (c : H.Const ⟨n, t⟩) (δ : TyEnv n) (ρ : Env δ Γ) :
    (global c).eval N δ ρ = N _ c δ := eq_of_heq (Ref.eval_term _ _ N δ ρ)

theorem joint_iff (hl : N.reduct L = Lists.model) :
    ClosedTargets (e.sides ι L f h) N ↔ ∀ δ, e.Equations (N.reduct ι) δ (N _ f δ) (N _ h δ) := by
  rw [closedTargets_iff]
  let sides := e.sides ι L f h
  let eq := fun j δ => (sides j).1.value N δ = (sides j).2.value N δ
  have joint (δ : TyEnv n) : eq none δ ∧ eq (some .nil) δ ∧ eq (some .cons) δ ↔
      e.Equations (N.reduct ι) δ (N _ f δ) (N _ h δ) := by
    simp only [eq, sides, Group.sides, result, Spine.Arm.type, fn, Term.value, instantiate,
      Term.eval, read, Term.eval_map, hl, Lists.eval_nil, Lists.eval_cons, Group.Equations]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    exact funext_iff.trans (forall_congr' fun _ => funext_iff)
  constructor
  · exact fun law δ => (joint δ).mp ⟨law none δ, law (some .nil) δ, law (some .cons) δ⟩
  · rintro law (_|(_|_)) δ
    · exact ((joint δ).mpr (law δ)).1
    · exact ((joint δ).mpr (law δ)).2.1
    · exact ((joint δ).mpr (law δ)).2.2

theorem realizes (D : Hom Data.fragment F) (L : Hom Lists.fragment F)
    (u : Term F Fin.elim0 (fn a b)) (ok : e.Implements D L u)
    (M : Model F) (hd : M.reduct D = Data.model) (hl : M.reduct L = Lists.model) :
    let N := e.model M u
    (∀ δ, e.Equations M δ (N _ (.inl (.inr .fresh)) δ) (N _ (.inr .fresh) δ)) ∧
    ClosedTargets (e.sides (H := (F.sum (Spine.decl (fn a b))).sum (Spine.decl g))
      (Hom.left.comp Hom.left) ((L.comp Hom.left).comp Hom.left)
      (.inl (.inr .fresh)) (.inr .fresh)) N := by
  let first := (Elaboration.define (s := ⟨n, fn a b⟩) u).extend M
  have eq := (ok I M hd hl _ _).mpr ⟨rfl, rfl⟩
  let N := e.model M u
  have law (δ : TyEnv n) : e.Equations M δ (N _ (.inl (.inr .fresh)) δ) (N _ (.inr .fresh) δ) := by
    change e.Equations M δ (u.value M δ) ((e.peer.map Hom.left).value first δ)
    have peer : (e.peer.map Hom.left).value first δ = e.peer.value M δ :=
      Term.eval_map Hom.left first δ e.peer _
    rw [peer]
    exact eq δ
  exact ⟨law, (joint_iff e _ _ _ _ N hl).mpr law⟩

variable {w v : Elaboration.World} {x y : Elaboration.Key}

theorem portable (e : Group w.frag a b g) (u : Elaboration.Body w.frag ⟨n, fn a b⟩)
    (ok : e.Implements w.data w.lists u) (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (hy : (w.extend x ⟨n, fn a b⟩ u).lookup y = none)
    (tail : Elaboration.Extension ((w.extend x ⟨n, fn a b⟩ u).extend y ⟨n, g⟩ (e.peer.map Hom.left)) v)
    (A : (Development.Signature.mk v (Development.follow P tail
      ((C.define (Elaboration.define u)).define (Elaboration.define (s := ⟨n, g⟩) (e.peer.map Hom.left))))).Model)
    (hd : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types)
    (hl : @Model.reduct A.val.types _ _ v.lists A.val.terms = @Lists.model A.val.types) :
    letI := A.val.types
    let ι := Hom.left.comp (Hom.left.comp tail.hom)
    let f := tail.hom _ (.inl (.inr .fresh))
    let h := tail.hom _ (.inr .fresh)
    let N := A.val.terms
    v.lookup x = some ⟨⟨n, fn a b⟩, f⟩ ∧ v.lookup y = some ⟨⟨n, g⟩, h⟩ ∧
    (∀ δ, e.Equations (N.reduct ι) δ (N _ f δ) (N _ h δ)) ∧
    ClosedTargets (e.sides ι v.lists f h) N := by
  let _ := A.val.types
  let N := A.val.terms
  let first := w.extend x ⟨n, fn a b⟩ u
  let D := C.define (Elaboration.define u)
  let j := Elaboration.Extension.add first y ⟨n, g⟩ (e.peer.map Hom.left) hy
  let rest := j.comp tail
  obtain ⟨findX, defX⟩ := Development.after_definition P C u rest A
  obtain ⟨findY, defY⟩ := Development.after_definition (u := first) (s := ⟨n, g⟩) P D (e.peer.map Hom.left) tail A
  let ι := Hom.left.comp (Hom.left.comp tail.hom)
  let M := N.reduct ι
  have dc := (Development.inclusion P rest D).data
  have lc := (Development.inclusion P rest D).lists
  erw [Development.inclusion_hom P rest D] at dc lc
  have data : M.reduct w.data = Data.model := by erw [← dc] at hd; exact hd
  have lists : M.reduct w.lists = Lists.model := by erw [← lc] at hl; exact hl
  let f := tail.hom _ (.inl (.inr .fresh))
  let h := tail.hom _ (.inr .fresh)
  have law (δ : TyEnv n) : e.Equations M δ (N _ f δ) (N _ h δ) := by
    have xeq : N _ f δ = u.value M δ := congrFun defX δ
    have yeq : N _ h δ = e.peer.value M δ := (congrFun defY δ).trans
      (Term.eval_map Hom.left (N.reduct (Hom.left.comp tail.hom)) δ e.peer _)
    rw [xeq, yeq]
    exact (ok _ M data lists _ _).mpr ⟨rfl, rfl⟩ δ
  exact ⟨findX, findY, law, (joint_iff e ι v.lists f h N hl).mpr law⟩

end Silmaril.Logic.Lem.Recursion.Clauses.Proofs
