module

public import Silmaril.Logic.Lem.Recursion.Spine.Equations
import Silmaril.Logic.Lem.Core.Library.Thms
import Silmaril.Logic.Lem.Directives.Inline.Thms

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Proofs

open Core Indreln.Binders

variable {n : Nat} {F : Fragment} {a t : Ty n} {I : TypeModel}

private theorem fill_iff (M : Model F) (δ : TyEnv n) (p : Focus a t) {d : Nat} {Γ : Ctx n d}
    (xs : Term F Γ (.list a)) (f g : Term F Γ t) (ρ : Env δ Γ) :
    (p.fill xs f).eval M δ ρ = (p.fill xs g).eval M δ ρ ↔
      p.At (xs.eval M δ ρ) (f.eval M δ ρ) (g.eval M δ ρ) := by
  induction p generalizing d with
  | here => rfl
  | next b r ih =>
    dsimp only [Focus.fill, Focus.At, Term.eval]
    apply Iff.trans funext_iff
    apply forall_congr'
    intro x
    rw [ih]
    simp only [Term.eval, eval_rename]
    rfl

variable (e : Arms F a t) (l : Hom Lists.fragment F) (N : Model (F.sum (decl t)))
    (std : N.reduct (l.comp Hom.left) = Lists.model)

private theorem eval_self {d : Nat} {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ) :
    (self t).eval N δ ρ = N _ (.inr .fresh) δ := eq_of_heq (Ref.eval_term _ _ N δ _)

include std

private theorem nil_iff (δ : TyEnv n) :
    (e.sides l .nil).1.value N δ = (e.sides l .nil).2.value N δ ↔
      e.pos.At [] (N _ (.inr .fresh) δ) (e.value N δ []) := by
  dsimp only [Arms.sides, Term.value]
  erw [fill_iff, eval_self, Term.eval_map, std, Lists.eval_nil]
  rfl

private theorem cons_iff (δ : TyEnv n) :
    (e.sides l .cons).1.value N δ = (e.sides l .cons).2.value N δ ↔
      ∀ x xs, e.pos.At (x :: xs) (N _ (.inr .fresh) δ) (e.value N δ (x :: xs)) := by
  dsimp only [Arms.sides, Term.value, Term.eval]
  apply Iff.trans funext_iff
  apply forall_congr'
  intro x
  apply Iff.trans funext_iff
  apply forall_congr'
  intro xs
  erw [fill_iff, eval_self]
  simp only [Term.eval, Term.eval_map, std, Lists.eval_cons]
  rfl

theorem sides_iff :
    (∀ j δ, (e.sides l j).1.value N δ = (e.sides l j).2.value N δ) ↔ e.Valid N := by
  constructor
  · rintro h δ (_|⟨x, xs⟩)
    · exact (nil_iff e l N std δ).mp (h .nil δ)
    · exact (cons_iff e l N std δ).mp (h .cons δ) x xs
  · rintro h (_|_) δ
    · exact (nil_iff e l N std δ).mpr (h δ [])
    · exact (cons_iff e l N std δ).mpr (fun x xs => h δ (x :: xs))

theorem targets_iff : e.Targets l N ↔ e.Valid N := by
  rw [← sides_iff e l N std]
  constructor
  · intro h j δ
    exact (ToHOL.equation_holds_iff _ _ _).mp (h.1 j) δ (emptyEnv δ)
  · intro h
    have ev (j : Arm) (δ : TyEnv n) (ρ : Env δ Fin.elim0) :
        (e.sides l j).1.eval N δ ρ = (e.sides l j).2.eval N δ ρ := by
      rw [show ρ = emptyEnv δ from funext fun i => i.elim0]
      exact h j δ
    refine ⟨fun j => (ToHOL.equation_holds_iff _ _ _).mpr (ev j),
      fun j => (ToIsabelle.comparison_iff _ _ N).mpr (ev j), ?_⟩
    intro O H B L sep inj
    obtain ⟨_, st⟩ := HOL4.FromLem.realize_types sep I
    obtain ⟨X, rfl, agree⟩ := HOL4.FromLem.realize st inj N
    refine ⟨X, st, agree, fun j σ => (HOL4.Term.denote_eq_iff _ _ X _).mpr ?_⟩
    have lhs := HOL4.FromLem.closed_agrees st agree σ (e.sides l j).1
    have rhs := HOL4.FromLem.closed_agrees st agree σ (e.sides l j).2
    exact eq_of_heq (lhs.trans ((heq_of_eq (h j _)).trans rhs.symm))

omit std

variable {w v : Elaboration.World} {s : Elaboration.Scope} {b : Source.Binding}
  (o : Origin w s b) (u : Elaboration.Body w.frag o.sig.scheme)

private theorem insert_eval (M : Model F) (δ : TyEnv n) (p : Focus a t) {d : Nat} {Γ : Ctx n d}
    (z : Term F Γ p.rest) (ρ : Env δ Γ) : (p.insert z).eval M δ ρ = p.ignore (z.eval M δ ρ) := by
  induction p generalizing d with
  | here =>
    apply funext; intro xs
    simp only [Focus.insert, Term.eval]
    erw [eval_rename]
    rfl
  | next b r ih =>
    apply funext; intro x
    simp only [Focus.insert, Term.eval, ih]
    erw [eval_rename]
    rfl

private theorem restore_eval (M : Model F) (δ : TyEnv n) (p : Focus a t) (shadow : Bool)
    {d : Nat} {Γ : Ctx n d} (z : Term F Γ (p.stepType shadow)) (ρ : Env δ Γ) :
    (p.restore shadow z).eval M δ ρ = p.restoreValue shadow (z.eval M δ ρ) :=
  match shadow with
  | false => rfl
  | true => insert_eval M δ p z ρ

theorem bindSelf_eval {d : Nat} {Γ : Ctx n d} (z : Term F (Γ.push t) t)
    (M : Model (F.sum (decl t))) (δ : TyEnv n) (ρ : Env δ Γ) :
    (bindSelf z).eval M δ ρ = z.eval (M.reduct Hom.left) δ (ρ.push (M _ (.inr .fresh) δ)) := by
  simp only [bindSelf, Directives.Inline.eval_apply, eval_self, Term.eval, Term.eval_map]

theorem arm_value (M : Model (w.frag.sum (decl o.sig.result))) (δ : TyEnv o.sig.params.length)
    (xs : List (Val δ o.elt)) :
    o.arms.value M δ xs = o.value (M.reduct Hom.left) δ (M _ (.inr .fresh) δ) xs := by
  cases xs with
  | nil => exact bindSelf_eval o.base M δ (emptyEnv δ)
  | cons x xs =>
    simp only [Plan.arms, Arms.value, Origin.value]
    erw [bindSelf_eval, restore_eval]
    unfold Plan.atHead
    erw [Directives.Inline.eval_apply, eval_rename]
    have drop (f : Val δ o.sig.result) :
        (((Directives.Inline.shift Fin.elim0 o.elt).push (.list o.elt)).push o.sig.result).pull
          ((((emptyEnv δ).push x).push (a := .list o.elt) xs).push f) = (((emptyEnv δ).push (a := .list o.elt) xs).push f) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact Fin.cases rfl (fun k => k.elim0) j
    erw [drop]
    rfl

theorem portable {k : Elaboration.Key} (arms : Arms w.frag a t)
    (u : Elaboration.Body w.frag ⟨n, t⟩) (ok : arms.Implements w.data w.lists u)
    (P : Development.InstallPolicy) (C : Development.Contract w.frag)
    (tail : Elaboration.Extension (w.extend k ⟨n, t⟩ u) v)
    (A : (Development.Signature.mk v (Development.follow P tail (C.define (Elaboration.define (s := ⟨n, t⟩) u)))).Model)
    (hd : @Model.reduct A.val.types _ _ v.data A.val.terms = @Data.model A.val.types)
    (hl : @Model.reduct A.val.types _ _ v.lists A.val.terms = @Lists.model A.val.types) :
    v.lookup k = some ⟨⟨n, t⟩, tail.hom _ (.inr .fresh)⟩ ∧
    letI := A.val.types
    (A.val.terms.reduct tail.hom).reduct (w.data.comp Hom.left) = Data.model ∧
    (A.val.terms.reduct tail.hom).reduct (w.lists.comp Hom.left) = Lists.model ∧
    arms.Valid (A.val.terms.reduct tail.hom) ∧
      arms.Targets w.lists (A.val.terms.reduct tail.hom) := by
  let _ := A.val.types
  obtain ⟨lookup, law⟩ := Development.after_definition P C u tail A
  let X := A.val.terms.reduct tail.hom
  let old := X.reduct Hom.left
  have eq : X = old.sum ((Elaboration.define (s := ⟨n, t⟩) u).model old) := by
    funext ty sym
    cases sym with
    | inl _ => rfl
    | inr sym => cases sym; exact law
  let D := C.define (Elaboration.define (s := ⟨n, t⟩) u)
  have dc := (Development.inclusion P tail D).data
  have lc := (Development.inclusion P tail D).lists
  erw [Development.inclusion_hom P tail D] at dc lc
  have data : old.reduct w.data = Data.model := by
    erw [← dc] at hd
    exact hd
  have lists : old.reduct w.lists = Lists.model := by
    erw [← lc] at hl
    exact hl
  have valid : arms.Valid X := by
    rw [eq]
    exact (ok _ old data lists _).mpr rfl
  exact ⟨lookup, data, lists, valid, (targets_iff _ _ X lists).mpr valid⟩

end Silmaril.Logic.Lem.Recursion.Spine.Proofs
