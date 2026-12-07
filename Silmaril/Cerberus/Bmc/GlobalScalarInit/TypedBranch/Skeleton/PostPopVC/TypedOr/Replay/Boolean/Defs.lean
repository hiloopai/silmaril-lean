module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Defs

/-! # Bounded Boolean reification of shared typed terms -/

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Boolean

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay

inductive Formula where
  | atom (ref : SE) | truth | falsity
  | neg (x : Formula) | conj (a b : Formula) | disj (a b : Formula) | iff (a b : Formula)

@[expose] def Formula.eval (v : SE → Bool) : Formula → Bool
  | .atom n => v n
  | .truth => true
  | .falsity => false
  | .neg x => !(x.eval v)
  | .conj x y => x.eval v && y.eval v
  | .disj x y => x.eval v || y.eval v
  | .iff x y => x.eval v == y.eval v

@[expose] def Formula.atoms : Formula → List SE
  | .atom n => [n]
  | .truth | .falsity => []
  | .neg x => x.atoms
  | .conj x y | .disj x y | .iff x y => x.atoms ++ y.atoms

@[expose] def assign (v : SE → Bool) (a : SE) (b : Bool) := fun n => if n = a then b else v n

@[expose] def table (test : (SE → Bool) → Bool) : List SE → (SE → Bool) → Bool
  | [], v => test v
  | a::as, v => table test as (assign v a false) && table test as (assign v a true)

@[expose] def entailment (ps : List Formula) (q : Formula) : Formula := .disj (.neg (ps.foldr .conj .truth)) q

@[expose] def check (ps : List Formula) (q : Formula) : Bool :=
  let f := entailment ps q
  let atoms := f.atoms.eraseDups
  atoms.length ≤ 12 && table f.eval atoms (fun _ => false)

/-- An atom is a complete checked typed term. One valuation interprets it
through `Replay.eval`, even when the reifier does not decompose it. -/
@[expose] noncomputable def bits (m : Replay.Model) (t : SE) : Bool := @decide (Replay.eval m t) (Classical.propDecidable _)

structure Quote (t : SE) where
  form : Formula
  sound : ∀ m : Replay.Model, form.eval (bits m) = true ↔ Replay.eval m t

private def atom (t : SE) : Quote t := ⟨.atom t, fun _ => by simp [Formula.eval,bits]⟩
private def trueTerm : SE := .list [boolSort, .list [.atom "op", .atom "true", .list [], boolSort], .list []]
private def falseTerm : SE := .list [boolSort, .list [.atom "op", .atom "false", .list [], boolSort], .list []]
private def negTerm (x : SE) : SE := .list [boolSort, .list [.atom "op", .atom "not", .list [boolSort], boolSort], .list [x]]
private def tru : Quote trueTerm := ⟨.truth, fun _ => by change (true = true ↔ True); simp⟩
private def fls : Quote falseTerm := ⟨.falsity, fun _ => by change (false = true ↔ False); simp⟩
private def neg {x} (q : Quote x) : Quote (negTerm x) := ⟨.neg q.form, fun m => by
  change (!q.form.eval (bits m)) = true ↔ ¬ Replay.eval m x
  rw [← q.sound m]
  cases q.form.eval (bits m) <;> decide⟩
private def eq {x y} (a : Quote x) (b : Quote y) : Quote (eqTerm boolSort x y) := ⟨.iff a.form b.form, fun m => by
  change (a.form.eval (bits m) == b.form.eval (bits m)) = true ↔
    (if boolSort = boolSort then Replay.eval m x ↔ Replay.eval m y else _)
  rw [ite_eq_left rfl, ← a.sound m, ← b.sound m]
  cases a.form.eval (bits m) <;> cases b.form.eval (bits m) <;> decide⟩
private def impliesTerm (x y : SE) : SE := .list [boolSort,
  .list [.atom "op", .atom "implies", .list [boolSort,boolSort], boolSort], .list [x,y]]
private def implies {x y} (a : Quote x) (b : Quote y) : Quote (impliesTerm x y) :=
  ⟨.disj (.neg a.form) b.form, fun m => by
    change (!a.form.eval (bits m) || b.form.eval (bits m)) = true ↔ (Replay.eval m x → Replay.eval m y)
    rw [← a.sound m, ← b.sound m]
    cases a.form.eval (bits m) <;> cases b.form.eval (bits m) <;> decide⟩

structure QuoteList (xs : List SE) where
  conj : Formula
  disj : Formula
  sndAnd : ∀ m : Replay.Model, conj.eval (bits m) = true ↔ Replay.evalAll m xs
  sndOr : ∀ m : Replay.Model, disj.eval (bits m) = true ↔ Replay.evalAny m xs

private def empty : QuoteList [] :=
  ⟨.truth,.falsity, fun _ => by change (true = true ↔ True); simp,
    fun _ => by change (false = true ↔ False); simp⟩
private def combine {x xs} (q : Quote x) (r : QuoteList xs) : QuoteList (x::xs) :=
  ⟨.conj q.form r.conj, .disj q.form r.disj,
   fun m => by simp [Formula.eval,Replay.evalAll,q.sound m,r.sndAnd m],
   fun m => by simp [Formula.eval,Replay.evalAny,q.sound m,r.sndOr m]⟩
private def orTerm (xs : List SE) : SE := .list [boolSort,
  .list [.atom "op", .atom "or", .list [boolSort,boolSort], boolSort], .list xs]
private def conj {xs} (r : QuoteList xs) : Quote (andTerm xs) := ⟨r.conj,r.sndAnd⟩
private def disj {xs} (r : QuoteList xs) : Quote (orTerm xs) := ⟨r.disj,r.sndOr⟩

mutual

def quote : (fuel : Nat) → (t : SE) → Quote t
  | 0, t => atom t
  | _+1, .list [.atom "bool", .list [.atom "op", .atom "true", .list [], .atom "bool"], .list []] => tru
  | _+1, .list [.atom "bool", .list [.atom "op", .atom "false", .list [], .atom "bool"], .list []] => fls
  | f+1, .list [.atom "bool", .list [.atom "op", .atom "not", .list [.atom "bool"], .atom "bool"], .list [x]] =>
    neg (quote f x)
  | f+1, .list [.atom "bool", .list [.atom "op", .atom "eq", .list [.atom "bool", .atom "bool"], .atom "bool"], .list [x,y]] =>
    eq (quote f x) (quote f y)
  | f+1, .list [.atom "bool", .list [.atom "op", .atom "implies", .list [.atom "bool", .atom "bool"], .atom "bool"], .list [x,y]] =>
    implies (quote f x) (quote f y)
  | f+1, .list [.atom "bool", .list [.atom "op", .atom "and", .list [.atom "bool", .atom "bool"], .atom "bool"], .list xs] =>
    conj (quoteList f xs)
  | f+1, .list [.atom "bool", .list [.atom "op", .atom "or", .list [.atom "bool", .atom "bool"], .atom "bool"], .list xs] =>
    disj (quoteList f xs)
  | _+1, t => atom t
termination_by f _ => (f, 0)

def quoteList (f : Nat) : (xs : List SE) → QuoteList xs
  | [] => empty
  | x::xs => combine (quote f x) (quoteList f xs)
termination_by xs => (f, xs.length + 1)

end

structure Reified (ns : Array Node) (ref : Nat) where
  term : SE
  found : meaning ns ref = some term
  quoted : Quote term

def reify (ns : Array Node) (ref : Nat) : Option (Reified ns ref) := do
  let n ← ns[ref]?
  guard (n.weight ≤ 65536)
  match h : meaning ns ref with
  | none => none
  | some t => some ⟨t,h,quote 32 t⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Boolean
