module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases

/-! # Certificates for inexhaustive Set patterns in arbitrary developments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases
open Core Elaboration Literals Equations Enumeration

/-- All duplicate-free enumerations give the same branch and argument. -/
theorem dispatch_eq {α β : Type} {s : Set α} {xs : List α} (en : Sets.Enumerates s xs)
    (e : β) (one : α → β) (many : β) : Sets.cases s e one many = dispatch xs e one many :=
  Proofs.dispatch_eq en e one many

variable {w : World} {a : Ty 0} {h : Carriers w.types} (k : Kit h) (s : SetTerm w) (xs : List Nat)

theorem test_eq (X : Contents h s xs) (single : Bool) :
    value (k.2.test single s) = dispatch xs.dedup (!single) (fun _ => single) false :=
  Proofs.test_eq k s xs X single

theorem pick_eq (X : Contents h s xs) (n : Nat) (one : xs.dedup = [n]) (off : Closed w .nat) :
    value (k.2.pick s off) = n := Proofs.pick_eq k s xs X n one off

def Reading.before {x y : Closed w a} (v : Reading y) (eq : value x = value y) : Reading x :=
  ⟨v.val, eq.trans v.property⟩

/-- Check the entire conditional. Only read the selected branch. -/
def branch? (L : LogicLib w) (condition : Reader w .bool) (read : Reader w a) : Reader w a := fun t => do
  let _ := w.types
  let .app (.app (.app _ u) x) y := t.erase | none
  let u ← u.check Fin.elim0 .bool
  let x ← x.check Fin.elim0 a
  let y ← y.check Fin.elim0 a
  let ⟨eq⟩ ← sameValue? t (Pattern.branch L.data u x y)
  let c ← condition u
  let tag : Bool := c.val
  have step : value t = if tag = true then value x else value y :=
    (eq.trans (Sugar.eval_branch L Fin.elim0 _ u x y)).trans (by unfold tag; erw [← c.property]; rfl)
  if yes : tag = true then
    return (← read x).before (step.trans (ite_eq_left yes))
  else
    return (← read y).before (step.trans (ite_eq_right yes))

/-- Check the actual pattern primitive and its argument. -/
def primitive? {i : Ty 0} (P : ListBasis w) (ops : List (Term Pattern.Primitives.fragment Fin.elim0 (i.arr a)))
    (arg : Reader w i) : Reader w a := fun x => do
  let _ := w.types
  let .app _ y := x.erase | none
  let y ← y.check Fin.elim0 i
  ops.findSome? fun op => do
    let ⟨eq⟩ ← sameValue? x (.app (op.map P.hom) y)
    let v ← arg y
    have mapped : value (op.map P.hom) = op.value Pattern.Primitives.model Fin.elim0 := P.eval _ _ _
    let f : Val Fin.elim0 i → Val Fin.elim0 a := op.value Pattern.Primitives.model Fin.elim0
    have step : value (.app (op.map P.hom) y) = f v.val :=
      (congrFun mapped (value y)).trans (congrArg f v.property)
    return ⟨_, eq.trans step⟩

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (part : Component p.rules r p.types) (g : Carriers b.world.types)
  (hints : List Nat) (K : Kit g)

/-- The scrutinee can also be a projection of a matched pair. -/
def set? (x : SetTerm b.world) : Option {xs : List Nat // Contents g x xs} := do
  let s := Recursion.Ranked.projections b.world (by rw [b.files.extension.rules_eq]; rfl) 2 x
  let a ← contents? b imports part g hints s.val
  return ⟨_, a.property.of_eq g s.property.symm⟩

def test? : Reader b.world .bool := fun x => do
  let .app (.app (.app (.app _ s) _) _) _ := x.erase | none
  let s ← s.check Fin.elim0 (set .nat)
  [false,true].findSome? fun single => do
    let ⟨eq⟩ ← sameValue? x (K.2.test single s)
    let a ← set? b imports part g hints s
    return ⟨_, eq.trans (test_eq K s a.val a.property single)⟩

def pick? : Reader b.world .nat := fun x => do
  let .app (.app (.app (.app _ s) off) _) _ := x.erase | none
  let s ← s.check Fin.elim0 (set .nat)
  let off ← off.check Fin.elim0 .nat
  let ⟨eq⟩ ← sameValue? x (K.2.pick s off)
  let a ← set? b imports part g hints s
  match e : a.val.dedup with
  | [n] => return ⟨n, eq.trans (pick_eq K s a.val a.property n e off)⟩
  | _ => none

def size? : Reader b.world .nat := fun x => do
  let .app (.app _ z) s := x.erase | none
  let z ← z.check Fin.elim0 .bool
  let s ← s.check Fin.elim0 (set .nat)
  let u ← symbol? b.world .size
  let ⟨eq⟩ ← sameValue? x (size u z s)
  let a ← set? b imports part g hints s
  if job : b.files.jobs.any (installs .size) then
    let en := a.property.symm ▸ dedup_enumerates a.val
    return ⟨_, eq.trans (size_length b imports g u job z s en)⟩
  else none

def flag? (on : w.rules.isSome) : Reader w .bool := fun x => do
  let y := Recursion.Ranked.projections w on 2 x
  let .bool v := y.val.erase | none
  let ⟨eq⟩ ← sameValue? y.val (.bool v)
  return ⟨v, y.property.symm.trans eq⟩

open Pattern.Primitives in
/-- The same selector may feed both a literal test and an offset test. -/
def guard? : Reader b.world .bool := fun x =>
  let P := (tests b part)
  let flag := flag? (w := b.world) (by rw [b.files.extension.rules_eq]; rfl)
  flag x <|> test? b imports part g hints K x <|>
    primitive? (i := .bool) P [boolEq false, boolEq true] flag x <|>
    primitive? (i := .nat) P (hints.flatMap fun n => [natEq n, atLeast n]) (pick? b imports part g hints K) x

/-- Open a matched variable without rewriting the set display under it. -/
def head? (read : Reader w a) : Reader w a
  | .app f x => do
    let y ← read (Directives.Inline.apply f x)
    return y.before (Directives.Inline.eval_apply w.runtime Fin.elim0 f x _).symm
  | x => read x

/-- The bound limits the number of nested conditionals followed. -/
def guards? (L : LogicLib w) (leaf : Reader w .bool) : Nat → Reader w .bool
  | 0 => leaf
  | n+1 => head? fun x =>
    let read := guards? L leaf n
    branch? L read read x <|> leaf x

def arms? (L : LogicLib w) (cond : Reader w .bool) (leaf : Reader w a) : Nat → Reader w a
  | 0 => leaf
  | n+1 => head? fun x => branch? L cond (arms? L cond leaf n) x <|> leaf x

def selected? : Reader b.world .nat := fun x =>
  let pick := pick? b imports part g hints K
  let on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let lit : Option (Reading x) := number? on (scalars p b part) hints x
  lit <|> pick x <|> size? b imports part g hints x <|>
    primitive? (i := .nat) (tests b part) (hints.map Pattern.Primitives.subtract) pick x

def check? (fuel : Nat) (q : Closed b.world .bool) : Option (Result q) := do
  let L := logic p b
  let cond := guards? L (guard? b imports part g hints K) fuel
  let read := arms? L cond (selected? b imports part g hints K) fuel
  if let some c := cond q then
    return ⟨c.val, iff_of_eq (congrArg (fun v : Bool => v = true) c.property)⟩
  let .app (.app op left) right := q.erase | none
  let op ← op.check Fin.elim0 (Basic.cmpTy .nat)
  let left ← left.check Fin.elim0 .nat
  let right ← right.check Fin.elim0 .nat
  let ⟨same⟩ ← sameValue? q (lem_app% op [left,right])
  let ⟨law⟩ ← Recursion.Ranked.equality b.world (by rw [b.files.extension.rules_eq]; rfl) 6 op
  let u ← read left
  let v ← read right
  let l : Nat := u.val
  let r : Nat := v.val
  have cmp : value left = value right ↔ l = r := iff_of_eq (congrArg₂ (@Eq Nat) u.property v.property)
  return answer (l = r) (by rw [same]; exact (law _ _).trans cmp)

def decide? (fuel : Nat) (key : Key) : Option (Signed b key) := do
  let k ← kit? b part g
  decideWith? b (check? b imports part g hints k fuel) key

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases
