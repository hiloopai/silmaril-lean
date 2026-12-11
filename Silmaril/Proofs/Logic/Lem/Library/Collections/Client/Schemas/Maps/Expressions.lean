module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Expressions

/-! # Counterexamples and finite update lists -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
open Core Elaboration Literals
local notation "ε" => (Fin.elim0 : TyEnv 0)
local notation "η " i:arg => (@Recursion.emptyEnv (types (Input.base i)) 0 ε)
local notation "E " i:arg u:arg => (@Term.eval _ (types (Input.base i)) _ (Input.model i) ε _ _ _ u (η i))
variable {w : World} (i : Input w)

private theorem all_eval {d} {Γ : Ctx 0 d} {a : Ty 0}
    (ρ : @Env _ _ (types i.base) ε Γ) (Q : Full i) (u : Term w.frag (Γ.push a) .bool) :
    letI := types i.base
    (every i Q u).eval i.model ε ρ = true ↔ ∀ x, u.eval i.model ε (ρ.push x) = true := by
  let _ := types i.base
  simp only [every, Term.eval, Sugar.eval_branch, ↓reduceIte]
  exact Sugar.eval_all ε ρ Q _

theorem reject (Q : Full i) (a b : Bool) (rest : Term w.frag tests .bool) :
    i.v (universalTest i Q a b rest) = false := by
  let _ := types i.base
  apply Bool.eq_false_iff.mpr
  intro h
  have k := (all_eval i (η i) Q _).mp h (0 : Nat)
  have v := (all_eval i _ Q _).mp k (xor a b)
  erw [Sugar.eval_branch i.L] at v
  cases a <;> cases b <;>
    simp [polar, Sugar.Library.neg, Term.eval] at v
  all_goals
    repeat' erw [Sugar.eval_branch i.L] at v
    exact Bool.noConfusion (show false = true from v)

theorem values {a : Ty 0} (xs : List (Atom i a)) :
    (xs.map Read.term).map (fun u => i.v u) = xs.map Read.out := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => x.law

private theorem read_updates (xs : List (Nat × Bool)) (m : Finite Bool) :
    Map.read (updates xs m) = xs.foldl (fun t p => Map.insert p.1 p.2 t) (Map.read m) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simpa [updates, Map.read_insert] using ih (m.insert x.1 x.2)

private theorem fold_value {D : TypeModel} (e : w.types = D) (f : Fold w) (δ : TyEnv 2) :
    w.runtimeAt e _ f.val.sym δ = fun g z xs => List.foldl g z xs := by
  cases e
  exact f.property δ

private theorem step_value (s : Slot i .mapInsert) (c d : Term w.frag foldCtx .bool) :
    i.v (step i s c d) = fun m (p : Nat × Bool) => Map.insert p.1 p.2 m := by
  let _ := types i.base
  funext m p
  have data := i.L.data.agrees
  simp only [Input.v, Term.value, step, Term.eval, Sugar.eval_branch, ite_self, Term.eval_map, data]
  erw [insert_eval (dec := Nat.decEq) _ _ .nat .bool s]
  rfl

theorem folded_value (f : Fold w) (s : Slot i .mapInsert) (c d : Term w.frag foldCtx .bool)
    (z : Table i .bool) (xs : List (Atom i pairTy)) :
    i.v (folded i f s c d z xs) = Map.read (updates (xs.map Read.out) z.out) := by
  let _ := types i.base
  let g : Ref w.frag 0 := ⟨_, f.val.sym, args₂ tab pairTy⟩
  change (E i (g.term rfl)) (i.v (step i s c d)) (i.v z.term) (E i (i.L.literal pairTy (xs.map Read.term))) = _
  erw [eq_of_heq (g.eval_term rfl i.model ε (η i))]
  have eq : i.model g.scheme g.sym (fun j => (g.args j).denote ε) = fun fn z xs => List.foldl fn z xs :=
    fold_value i.same f _
  erw [eq, step_value, z.law, Sugar.eval_literal]
  change List.foldl _ _ ((xs.map Read.term).map (fun u => i.v u)) = _
  rw [values]
  exact (read_updates _ _).symm

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
