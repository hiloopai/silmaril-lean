module

public import Silmaril.Logic.Lem.Recursion.Spine.Environment.Defs
import Silmaril.Logic.Lem.Standard.Variant.Thms
import Silmaril.Logic.Lem.Library.Standard.Numeral.Thms
import all Silmaril.Logic.Lem.Library.Standard.Numeral.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Constructor recognition, the imported addition and the remaining tail -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Environment.Proofs
open Core Elaboration Library.Standard.Numeral
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section
attribute [local irreducible] Environment.project

variable (isa : Bool)
open Standard.Variant
private abbrev schema (old : List TypeCtor) : Datatype.Adapter.Schema := ⟨_, group old⟩
private def variant := (Standard.Variant.exports? (project isa) schema).get (by cases isa <;> lem_rfl)
private theorem mark_eq {w : World} {D : TypeModel} {o : List TypeCtor}
    (E : Exported w (schema o)) (e : w.types = D) (c : w.frag.Const ⟨0, ctor⟩)
    (hk : w.lookup (key "EB_tv") = some ⟨_, c⟩) :
    w.runtimeAt e _ c empty = (e ▸ E.layout).make Datatype.Adapter.anchor empty 0 (0 : Fin 2)
      (fun i : Fin 0 => i.elim0) := by
  cases e
  exact E.atSymbol (i := (0 : Fin 1)) (c := (0 : Fin 2)) (x := "EB_tv") rfl rfl hk empty (fun i : Fin 0 => i.elim0)

private theorem mark : tv isa = (checked isa).law.make Datatype.Adapter.anchor empty 0 (0 : Fin 2)
    (fun i : Fin 0 => i.elim0) := by
  have lk : (tvRef isa).key = key "EB_tv" := by cases isa <;> lem_rfl
  have ho : (variant isa).val = prior isa := by cases isa <;> lem_rfl
  let E : Exported (project isa).development.world (schema (prior isa)) := ho ▸ (variant isa).property
  exact mark_eq E (project isa).development.files.extension.types_eq (tvRef isa).symbol ((congrArg _ lk.symm).trans (tvRef isa).found)

theorem recognized (x : Binding isa) : tag isa x = true ↔ x = tv isa := by
  unfold tag
  rw [mark]
  have h := (checked isa).law.make_iff Datatype.Adapter.anchor empty 0 (0 : Fin 2) (fun i : Fin 0 => i.elim0) x
  exact ⟨fun hx => h.mpr ⟨hx, funext fun i : Fin 0 => i.elim0⟩, fun hx => (h.mp hx).1⟩

private def site : Job → Bool
  | .install _ _ p => p.values.contains "num_tv"
  | _ => false
private def countWorld (isa : Bool) :=
  (locate (project isa) site).get (by cases isa <;> lem_rfl)
private def fromRef (isa : Bool) :=
  (Shallow.value? (project isa).development op.key op.scheme).get (by cases isa <;> lem_rfl)
private def literal (isa : Bool) (k : Nat) := number (project isa) (fromRef isa) (countWorld isa) empty Fin.elim0 k

private theorem literal_eq (k : Nat) : literal isa k = k :=
  number_eq _ _ (by cases isa <;> lem_rfl) (by cases isa <;> lem_rfl) _ _ _ _

private abbrev sumOp : Library.Adapter.Symbol := .scalar (.arithmetic .nat .add)
private def publishesAdd : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.key sumOp.name = sumOp.key ∧ p = sumOp.publication)
  | _ => false
private def sumRef :=
  (Shallow.value? (project isa).development sumOp.key sumOp.scheme).get (by cases isa <;> lem_rfl)

private theorem sum_eq (τ : TyEnv 0) : (sumRef isa).apply τ = Nat.add := by
  have key : (sumRef isa).key = sumOp.key := by cases isa <;> lem_rfl
  have ok : (project isa).development.files.jobs.any publishesAdd = true := by cases isa <;> lem_rfl
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp ok <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
  exact Library.Adapter.standardShallow (e := sumOp) (project isa) mem scope (sumRef isa) key τ

private def call (δ : TyEnv 0) : TyEnv 0 :=
  fun i => @Ty.denote 0 (project isa).prepared.types δ (Fin.elim0 i)

private def hit (x : Binding isa) : Bool :=
  let c := checked isa
  Library.Structural.Source.test (c.original c.law) c.eq Datatype.Adapter.anchor empty 0 (0 : Fin 2) x

private theorem hit_eq (x : Binding isa) : hit isa x = tag isa x := by
  let c := checked isa
  exact congrFun (Library.Structural.Source.test_eq (c.original c.law) c.eq Datatype.Adapter.anchor empty 0 (0 : Fin 2)) x

private def step (x : Binding isa) (k : Nat) : Nat :=
  if (if hit isa x then true else false) then (sumRef isa).apply (call isa empty) (literal isa 1) k else k

private def counts (xs : List (Binding isa)) : List (Binding isa) × (List (Binding isa) → Nat) :=
  xs.foldr (fun x p => (x :: p.1, fun _ => step isa x (p.2 p.1))) ([], fun _ => literal isa 0)

private theorem count_code (xs : List (Binding isa)) : count isa xs = (counts isa xs).2 xs := by
  cases isa <;> lem_rfl

private theorem counted (xs ys : List (Binding isa)) : (counts isa xs).2 ys = xs.countP (tag isa) := by
  induction xs generalizing ys with
  | nil => exact literal_eq isa 0
  | cons x xs ih =>
    change step isa x ((counts isa xs).2 (counts isa xs).1) = _
    rw [ih, step, hit_eq, sum_eq, literal_eq, List.countP_cons]
    cases tag isa x <;> simp [Nat.add_comm]

theorem count_value (xs : List (Binding isa)) : count isa xs = xs.countP (tag isa) :=
  (count_code isa xs).trans (counted isa xs xs)

/-- The fold keeps the actual unshifted tail alongside the smaller
curried answer. Its arithmetic uses the instance at the definition. -/
private abbrev Table (α : Type) := List α × (Nat → Nat → List α → List α)

private def table (xs : List (Binding isa)) : Table (Binding isa) :=
  xs.foldr (fun a p => (a :: p.1, fun m n _ =>
    (moveRef isa).apply empty ((sumRef isa).apply (call isa empty) m ((countRef isa).apply empty p.1)) n a
      :: p.2 m n p.1)) ([], fun _ _ _ => [])

private theorem tail_eq (xs : List (Binding isa)) : (table isa xs).1 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

variable (m n : Nat) (x : Binding isa) (xs : List (Binding isa))

private theorem shift_code : shift isa m n xs = (table isa xs).2 m n xs := by cases isa <;> lem_rfl

theorem shift_nil : shift isa m n [] = [] := (shift_code ..).trans rfl

theorem shift_cons :
    shift isa m n (x :: xs) = move isa (m + xs.countP (tag isa)) n x :: shift isa m n xs := by
  rw [shift_code]
  let p := table isa xs
  change (moveRef isa).apply empty ((sumRef isa).apply (call isa empty) m
    ((countRef isa).apply empty p.1)) n x :: p.2 m n p.1 = _
  rw [sum_eq, show empty = Fin.elim0 from Subsingleton.elim _ _]
  change move isa (m + count isa (table isa xs).1) n x :: (table isa xs).2 m n (table isa xs).1 = _
  rw [tail_eq, count_value, ← shift_code]

theorem shift_at (pre : List (Binding isa)) :
    (shift isa m n (pre ++ x :: xs))[pre.length]? = some (move isa (m + xs.countP (tag isa)) n x) := by
  induction pre with
  | nil => simp only [List.nil_append, shift_cons, List.length_nil, List.getElem?_cons_zero]
  | cons y ys ih =>
    simp only [List.cons_append, shift_cons, List.length_cons, List.getElem?_cons_succ, ih]

end
end Silmaril.Logic.Lem.Recursion.Spine.Environment.Proofs
