module

public import Silmaril.Logic.Lem.Library.Lists.Index.Continuation
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! Evaluate both patterns and the saved failure call in the List_extra export. -/

public section
namespace Silmaril.Logic.Lem.Library.Lists.Index.Proofs
open Core Elaboration Structural
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] project Index.origin
variable (isa : Bool)

private def failure :=
  (Shallow.value? (project isa).development ["Assert_extra", "failwith"] Scalar.failScheme).get
    (by cases isa <;> lem_rfl)

variable (b : IndexBody isa)

private def refs? (w : World) : Option (List (Ref w.frag 1)) := do
  let g ← w.bodyAt ["List_extra", "nth"]
  if h : g.scheme.arity = 1 then some (h ▸ ToHOL.refs g.term) else none

private def refs := (refs? (finalWorld isa b)).get (by cases isa <;> lem_rfl)

private def args? (s : Scheme) : Option (Fin s.arity → Ty 1) :=
  (refs isa b).findSome? fun r =>
    if e : r.scheme = s then some (cast (congrArg (fun a => Fin a.arity → Ty 1) e) r.args)
    else none

private def message : Term (finalWorld isa b).frag Fin.elim0 (Scalar.string : Ty 1) :=
  ((refs isa b).findSome? fun r => if e : r.type = Scalar.string then some (r.term e) else none).get
    (by cases isa <;> lem_rfl)

variable (δ : TyEnv 1)

private def failureArgs : TyEnv 1 :=
  fun i => @Ty.denote _ (types isa) δ ((args? isa b Scalar.failScheme).get (by cases isa <;> lem_rfl) i)

private theorem result_type : failureArgs isa b δ 0 = δ 0 := by cases isa <;> lem_rfl

private def bad :=
  let msg := @Term.value _ (types isa) _ _ (runFinal isa b) (message isa b) δ
  cast (congrArg HOL.Pointed.carrier (result_type isa b δ)) ((failure isa).apply (failureArgs isa b δ) msg)

private theorem bad_eq : bad isa b δ = (δ 0).point := by
  have key : (failure isa).key = Adapter.Symbol.failwith.key := by cases isa <;> lem_rfl
  have job : (project isa).development.files.jobs.any Extra.Literal.publishesFailure := by cases isa <;> lem_rfl
  have point {A B : HOL.Pointed} (e : A = B) :
      cast (congrArg HOL.Pointed.carrier e) A.point = B.point := by cases e; rfl
  dsimp only [bad]
  erw [Extra.Literal.failure_point (project isa) (failure isa) key job]
  exact point (result_type isa b δ)

private def test (i : Fin 2) (m : Maybe.Source.Input (types isa) (k := 0) δ) :=
  let p := checked isa
  if Source.test (p.original p.law) p.eq Source.sizes (Maybe.Source.params (types isa) (k := 0) δ) 0 i m
  then true else false

private def payload (m : Maybe.Source.Input (types isa) (k := 0) δ) : (δ 0).carrier :=
  let p := checked isa
  Source.project (p.original p.law) p.eq Source.sizes (Maybe.Source.params (types isa) (k := 0) δ)
    0 (1 : Fin 2) m (0 : Fin 1)

private def casesRow (m : Maybe.Source.Input (types isa) (k := 0) δ) :=
  if test isa δ 1 m then payload isa δ m else if test isa δ 0 m then bad isa b δ else payload isa δ m

private theorem test_rep (x : Option (δ 0).carrier) (i : Fin 2) :
    test isa δ i (rep isa δ x) = decide ((if x.isSome then 1 else 0 : Fin 2) = i) := by
  have gen {old D} (h : (Maybe.group old).Realizes D) (ν : Fin 0 → Nat) (τ : TyEnv 1)
      (v : Option (τ 0).carrier) :
      h.test ν τ 0 i (repAt h ν τ v) = decide ((if v.isSome then 1 else 0 : Fin 2) = i) := by
    rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
    change h.test _ _ _ _ (Maybe.pack h τ v) = _
    cases v <;> unfold Maybe.pack <;> erw [h.test_make] <;> rfl
  dsimp only [test, rep]
  erw [Source.test_eq, gen]
  simp
  rfl

private theorem payload_rep (x : (δ 0).carrier) : payload isa δ (rep isa δ (some x)) = x := by
  have gen {old D} (h : (Maybe.group old).Realizes D) (ν : Fin 0 → Nat) (τ : TyEnv 1)
      (v : (τ 0).carrier) :
      h.select ν τ 0 (1 : Fin 2) (repAt h ν τ (some v)) (0 : Fin 1) = v := by
    rw [show ν = Fin.elim0 from Subsingleton.elim _ _]
    change h.select _ _ _ _ (Maybe.pack h τ (some v)) _ = _
    unfold Maybe.pack
    erw [h.select_make]
  dsimp only [payload, rep]
  erw [Source.project_eq, gen]

private def atIndex : TyEnv 1 :=
  fun i => @Ty.denote _ (types isa) δ ((args? isa b ⟨1, indexType⟩).get (by cases isa <;> lem_rfl) i)

private theorem atIndex_eq : atIndex isa b δ = δ := by
  funext i
  rw [Fin.eq_zero i]
  cases isa <;> lem_rfl

private def actual : @Val 1 (types isa) δ indexType :=
  cast (congrArg (fun a => @Val 1 (types isa) a indexType) (atIndex_eq isa b δ))
    (@Term.value _ (types isa) _ _ (runtime isa) b (atIndex isa b δ))

private theorem nth_case (xs : List (δ 0).carrier) (n : Nat) :
    nth isa b δ xs n = casesRow isa b δ (actual isa b δ xs n) := by cases isa <;> lem_rfl

theorem nth_index (xs : List (δ 0).carrier) (n : Nat) :
    nth isa b δ xs n = ((rep isa δ).symm (@Term.value _ (types isa) _ _ (runtime isa) b δ xs n)).getD (δ 0).point := by
  have apply (τ : TyEnv 1) (e : τ = δ) :
      cast (congrArg (fun a => @Val 1 (types isa) a indexType) e)
          (@Term.value _ (types isa) _ _ (runtime isa) b τ) =
        @Term.value _ (types isa) _ _ (runtime isa) b δ := by cases e; rfl
  rw [nth_case, actual, apply _ (atIndex_eq isa b δ)]
  obtain ⟨v, hv⟩ := (rep isa δ).surjective (@Term.value _ (types isa) _ _ (runtime isa) b δ xs n)
  rw [← hv, Equiv.symm_apply_apply]
  cases v <;> simp [casesRow, test_rep, payload_rep, bad_eq]

end
end Silmaril.Logic.Lem.Library.Lists.Index.Proofs
