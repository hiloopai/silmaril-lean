module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Equations
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

/-! # Certify linked equations of positive finite set expressions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations
open Core Elaboration Literals
variable {w : World} {a : Ty 0}

theorem valid (op : Closed w (Recursion.Ranked.cmp a)) (eq : Recursion.Ranked.Equality w op)
    (x y : Closed w a) (e : value x = value y) :
    (equation op x y).holds (Development.runtime w) :=
  Proofs.Equations.valid op eq x y e

/-- Two-way syntactic inclusion suffices even if different terms evaluate to the same element. -/
theorem same (L : LogicLib w) (k : Codec w) (h : Carriers w.types) (xs ys : Items w)
    (f : xs ⊆ ys) (g : ys ⊆ xs) : value (display L k xs) = value (display L k ys) :=
  Proofs.Equations.same L k h xs ys f g

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {fs : List Surface.File}
    (b : DevelopmentWith r p.types fs) (imports : Imports p b) (k : Codec b.world)

include imports in
theorem empty_eq (u : Symbol b.world .empty) (hit : b.files.jobs.any (installs .empty))
    (a : Ty 0) (d : Closed b.world .bool) :
    value (empty u a d) = value (blank k a) :=
  Proofs.Equations.empty_eq k p.carriers u (Proofs.empty_slot imports hit) a d

include imports in
theorem picked (c : Symbol b.world .choose) (hit : b.files.jobs.any (installs .choose))
    (d : Closed b.world .bool) (x : Closed b.world .nat) :
    value (pick c d (display (logic p b) k [x])) = value x :=
  Proofs.Equations.picked _ k p.carriers c (Proofs.Literals.choose_slot imports hit) d x

include imports in
theorem united (u : Symbol b.world .union) (hit : b.files.jobs.any (installs .union))
    (d : Closed b.world .bool) (xs ys : Items b.world) :
    let L := logic p b
    value (union u d (display L k xs) (display L k ys)) = value (display L k (xs ++ ys)) :=
  Proofs.Equations.united _ k p.carriers u (Proofs.binary imports .union hit) d xs ys

include imports in
theorem inserted (u : Symbol b.world .insert) (hit : b.files.jobs.any (installs .insert))
    (d : Closed b.world .bool) (x : Closed b.world .nat) (xs : Items b.world) :
    let L := logic p b
    value (insert u d x (display L k xs)) = value (display L k (x :: xs)) :=
  Proofs.Equations.inserted _ k p.carriers u (Proofs.insert_slot imports hit) d x xs

include imports in
theorem listed (u : Symbol b.world .fromList) (hit : b.files.jobs.any (installs .fromList))
    (d : Closed b.world .bool) (xs : Items b.world) :
    let L := logic p b
    value (fromList L u d xs) = value (display L k xs) :=
  Proofs.Equations.listed _ k p.carriers u (Proofs.fromList_slot imports hit) d xs

abbrev Valid (w : World) := {s : Sentence w.frag // s.holds (Development.runtime w)}

/-- Read the actual function in comparator position, including any
dictionary application. Bounded unfolding must reach full Leibniz equality. -/
def compare? (op : Raw b.world) (x y : Closed b.world a) (e : value x = value y) :
    Option (Valid b.world) := do
  let eq ← op.check Fin.elim0 (Recursion.Ranked.cmp a)
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let ⟨law⟩ ← Recursion.Ranked.equality b.world on 6 eq
  return ⟨equation eq x y, valid eq law x y e⟩

/-- Compare the proposed display with the actual right-hand terms in both directions. -/
def equalDisplay? (op y : Raw b.world) (x : SetTerm b.world) (xs : Items b.world)
    (e : value x = value (display (logic p b) k xs)) : Option (Valid b.world) := do
  let ys ← display? y
  let ⟨f⟩ ← covers? ys xs
  let ⟨g⟩ ← covers? xs ys
  have h : Carriers b.world.types := b.files.extension.types_eq.symm ▸ p.carriers
  compare? b op x (display (logic p b) k ys) (e.trans (same _ k h xs ys f g))

inductive Kind where
  | empty | choose | union | insert | fromList

/-- Rebuild the operands from the installed symbols. The template must
still match the whole linked formula, even when the comparator is certified. -/
def rule? (kind : Kind) (q : Sentence b.world.frag) : Option (Valid b.world) := do
  let some (.app (.app op x) y) := body? q | none
  let L := logic p b
  match kind, x with
  | .empty, .app _ d =>
    let .app _ (.lam a (.bool false)) := y | none
    let d ← d.check Fin.elim0 .bool
    let u ← symbol? b.world .empty
    if ok : b.files.jobs.any (installs .empty) then
      compare? b op (empty u a d) (blank k a) (empty_eq b imports k u ok a d)
    else none
  | .choose, .app (.app _ d) _ =>
    let d ← d.check Fin.elim0 .bool
    let y ← y.check Fin.elim0 .nat
    let u ← symbol? b.world .choose
    if ok : b.files.jobs.any (installs .choose) then
      compare? b op (pick u d (display L k [y])) y (picked b imports k u ok d y)
    else none
  | .union, .app (.app (.app _ d) s) t =>
    let d ← d.check Fin.elim0 .bool
    let xs ← display? s
    let ys ← display? t
    let u ← symbol? b.world .union
    if ok : b.files.jobs.any (installs .union) then
      equalDisplay? b k op y (union u d (display L k xs) (display L k ys)) (xs ++ ys)
        (united b imports k u ok d xs ys)
    else none
  | .insert, .app (.app (.app _ d) z) s =>
    let d ← d.check Fin.elim0 .bool
    let z ← z.check Fin.elim0 .nat
    let xs ← display? s
    let u ← symbol? b.world .insert
    if ok : b.files.jobs.any (installs .insert) then
      equalDisplay? b k op y (insert u d z (display L k xs)) (z :: xs)
        (inserted b imports k u ok d z xs)
    else none
  | .fromList, .app (.app _ d) zs =>
    let d ← d.check Fin.elim0 .bool
    let xs ← items? Fin.elim0 zs
    let u ← symbol? b.world .fromList
    if ok : b.files.jobs.any (installs .fromList) then
      equalDisplay? b k op y (fromList L u d xs) xs (listed b imports k u ok d xs)
    else none
  | _, _ => none

def prove? (kind : Kind) (key : Key) : Option (Certificate b key) :=
  certify? b key (rule? b imports k kind)

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations
