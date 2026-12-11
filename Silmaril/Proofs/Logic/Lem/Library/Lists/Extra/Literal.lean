module

public import Silmaril.Logic.Lem.Library.Lists.Extra.Literal.Defs
import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Library.Lists.Extra.Literal.Proofs
open Core Elaboration
open scoped Shallow

theorem foreign_sites (isa : Bool) : (project isa).foreignSites.length = 3 := by cases isa <;> lem_rfl

private theorem pointOf {D E : TypeModel} (eq : D = Scalar.types E) (τ : TyEnv 1)
    (f : @Val _ D τ Scalar.failScheme.body)
    (hf : cast (congrArg (fun T => @Val _ T τ Scalar.failScheme.body) eq) f =
      Adapter.Symbol.failwith.meaning E τ) (msg : @Val _ D τ Scalar.string) :
    f msg = (τ 0).point := by
  cases eq
  exact congrFun hf msg

theorem failure_point {t ss path} (d : Standard.Linked t ss)
    (f : Shallow.Value d.development path Scalar.failScheme)
    (key : f.key = Adapter.Symbol.failwith.key) (job : d.development.files.jobs.any publishesFailure)
    (τ : TyEnv 1) (m : @Val _ d.prepared.types τ Scalar.string) : f.apply τ m = (τ 0).point := by
  obtain ⟨j, hj, h⟩ := List.any_eq_true.mp job
  cases j <;> try contradiction
  rename_i s decl p
  cases decl with | mk l x =>
    cases x <;> try contradiction
    have ⟨hs, hp⟩ := of_decide_eq_true h
    subst p
    exact pointOf d.prepared.scalars.eq_types.symm τ _
      (Adapter.standardShallow (e := .failwith) d hj hs f key τ) m

private def failure (isa : Bool) :=
  (Shallow.value? (project isa).development ["Assert_extra", "failwith"] Scalar.failScheme).get
    (by cases isa <;> lem_rfl)

/-- Recover the inferred type substitution and the message occurrence.
The equality for each empty branch below checks that these are the
argument and assignment of the actual call, against the named import. -/
private def call? (w : World) (name : String) :
    Option ((Fin 1 → Ty 1) × Term w.frag (Fin.elim0 : Ctx 1 0) Scalar.string) := do
  let g ← w.bodyAt ["List_extra", name]
  if h : g.scheme.arity = 1 then
    let rs : List (Ref w.frag 1) := h ▸ ToHOL.refs g.term
    let args ← rs.findSome? fun r =>
      if e : r.scheme = Scalar.failScheme then
        some (cast (congrArg (fun s => Fin s.arity → Ty 1) e) r.args)
      else none
    let msg ← rs.findSome? fun r => if e : r.type = Scalar.string then some (r.term e) else none
    return (args, msg)
  else none

private def call (isa tail : Bool) :=
  (call? (project isa).development.world (if tail then "tail" else "head")).get
    (by cases isa <;> cases tail <;> lem_rfl)

private def assign (isa tail : Bool) (δ : TyEnv 1) : TyEnv 1 :=
  fun i => @Ty.denote _ (project isa).prepared.types δ ((call isa tail).1 i)

private def result (tail : Bool) := if tail then elt.list else elt

private theorem result_type (isa tail : Bool) (δ : TyEnv 1) :
    assign isa tail δ 0 = @Ty.denote _ (project isa).prepared.types δ (result tail) := by
  cases isa <;> cases tail <;> lem_rfl

private def errorValue (isa tail : Bool) (δ : TyEnv 1) : @Val 1 (project isa).prepared.types δ (result tail) :=
  let d := (project isa).development
  let msg := @Term.value _ (project isa).prepared.types _ _ (d.world.runtimeAt d.files.extension.types_eq)
    (call isa tail).2 δ
  cast (congrArg HOL.Pointed.carrier (result_type isa tail δ)) ((failure isa).apply (assign isa tail δ) msg)

private theorem castPoint {A B : HOL.Pointed} (h : A = B) :
    cast (congrArg HOL.Pointed.carrier h) A.point = B.point := by cases h; rfl

private theorem error_point (isa tail : Bool) (δ : TyEnv 1) :
    errorValue isa tail δ = (@Ty.denote _ (project isa).prepared.types δ (result tail)).point := by
  have key : (failure isa).key = Adapter.Symbol.failwith.key := by cases isa <;> lem_rfl
  have job : (project isa).development.files.jobs.any publishesFailure = true := by cases isa <;> lem_rfl
  dsimp only [errorValue]
  erw [failure_point (project isa) (failure isa) key job]
  exact castPoint (result_type isa tail δ)

theorem head_value (isa : Bool) (δ : TyEnv 1) : (hd isa).apply δ = Extra.head (δ 0).point := by
  funext xs
  cases xs with
  | nil =>
    have h : (hd isa).apply δ [] = errorValue isa false δ := by cases isa <;> lem_rfl
    exact h.trans (error_point isa false δ)
  | cons _ _ => cases isa <;> lem_rfl

theorem tail_value (isa : Bool) (δ : TyEnv 1) : (tl isa).apply δ = @List.tail (δ 0).carrier := by
  funext xs
  cases xs with
  | nil =>
    have h : (tl isa).apply δ [] = errorValue isa true δ := by cases isa <;> lem_rfl
    exact h.trans (error_point isa true δ)
  | cons _ _ => cases isa <;> lem_rfl

variable {isa : Bool} {I : TypeModel} (M : Model (world isa).frag)

variable (std : M.reduct (world isa).lists = Core.Lists.model)
include std in
private theorem values (δ : TyEnv 1) :
    ((sides isa .headCons).1.value M δ = fun x xs => M _ (hd isa).symbol δ (x :: xs)) ∧
    ((sides isa .tailCons).1.value M δ = fun x xs => M _ (tl isa).symbol δ (x :: xs)) ∧
    (sides isa .tailNil).1.value M δ = M _ (tl isa).symbol δ [] ∧
    (sides isa .tailNil).2.value M δ = [] := by
  simp only [sides, cons, Term.value, Term.eval]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> try {funext x xs; erw [Term.eval_map, std]; rfl}
  all_goals erw [Term.eval_map, std]; rfl

include std in
theorem equations_iff :
    (∀ j δ, (sides isa j).1.value M δ = (sides isa j).2.value M δ) ↔ Completion M := by
  constructor
  · intro h δ
    obtain ⟨hc, tc, tn, nil⟩ := values M std δ
    have hh := hc.symm.trans (h .headCons δ)
    have ht := tc.symm.trans (h .tailCons δ)
    refine ⟨M _ (hd isa).symbol δ [], ?_, ?_⟩
    · funext xs
      cases xs with
      | nil => rfl
      | cons x xs => exact congrFun (congrFun hh x) xs
    · funext xs
      cases xs with
      | nil => exact tn.symm.trans ((h .tailNil δ).trans nil)
      | cons x xs => exact congrFun (congrFun ht x) xs
  · intro h j δ
    obtain ⟨bad, hh, ht⟩ := h δ
    obtain ⟨hc, tc, tn, nil⟩ := values M std δ
    cases j with
    | headCons => rw [hc, hh]; rfl
    | tailCons => rw [tc, ht]; rfl
    | tailNil => rw [tn, nil, ht]; rfl

include std in
theorem isabelle_iff :
    (∀ j, ToIsabelle.family.holds ⟨I, M⟩ (isabelleStmt isa j)) ↔ Completion M := by
  rw [← equations_iff M std]
  constructor
  · intro h j δ
    exact (ToIsabelle.comparison_iff _ _ M).mp (h j) δ ((fun i => i.elim0))
  · intro h j
    apply (ToIsabelle.comparison_iff _ _ M).mpr
    intro δ ρ
    rw [show ρ = (fun i => i.elim0) from funext fun i => i.elim0]
    exact h j δ

open HOL4.FromLem
variable {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : Library O}

theorem hol4_instance (L : Link B (world isa).frag S) (N : HOL4.Model S)
    (st : HOL4.FromLem.Standard B N.families) (ag : Agrees L M N) (j : Clause) (σ : Fin 1 → HOL4.Ty O 0) :
    (HOL4.room S).Sat (.mk N) (hol4Stmt L j σ) ↔
      (sides isa j).1.value M (params N.families σ) = (sides isa j).2.value M (params N.families σ) := by
  have lhs := closed_agrees st ag σ (sides isa j).1
  have rhs := closed_agrees st ag σ (sides isa j).2
  exact (HOL4.Term.denote_eq_iff _ _ N _).trans
    ⟨fun h => eq_of_heq (lhs.symm.trans ((heq_of_eq h).trans rhs)),
      fun h => eq_of_heq (lhs.trans ((heq_of_eq h).trans rhs.symm))⟩

private theorem listsLawAt (w : World) {D} (hd : w.types = D) (hr : w.rules.isSome) :
    @Model.reduct D _ _ w.lists (w.runtimeAt hd) = @Core.Lists.model D := by
  cases hd
  exact w.listsLaw hr

theorem listsLaw (isa : Bool) :
    @Model.reduct (types isa) _ _ (world isa).lists (runtime isa) = @Core.Lists.model (types isa) :=
  listsLawAt _ (project isa).development.files.extension.types_eq
    (congrArg Option.isSome (project isa).development.files.extension.rules_eq)

theorem completed (isa : Bool) : @Completion isa (types isa) (runtime isa) :=
  fun δ => ⟨(δ 0).point, head_value isa δ, tail_value isa δ⟩

theorem hol4_model (L : Link B (world false).frag S) (sep : B.Separated) (inj : Function.Injective L.name) :
    ∃ N : HOL4.Model S, @HOL4.FromLem.Standard _ (types false) B N.families ∧
      Agrees L (runtime false) N ∧ ∀ j σ, (HOL4.room S).Sat (.mk N) (hol4Stmt L j σ) := by
  let _ := types false
  obtain ⟨_, st⟩ := realize_types sep (types false)
  obtain ⟨N, rfl, ag⟩ := realize st inj (runtime false)
  have valid := (equations_iff (runtime false) (listsLaw false)).mpr (completed false)
  exact ⟨N, st, ag, fun j σ => (hol4_instance (runtime false) L N st ag j σ).mpr (valid j _)⟩

end Silmaril.Logic.Lem.Library.Lists.Extra.Literal.Proofs
