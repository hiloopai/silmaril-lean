module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Numeric.Class.Standard
meta import Silmaril.Logic.Lem.Numeric.Class.Standard
import Silmaril.Logic.Lem.Numeric.Class.Read
import Silmaril.Logic.Lem.Numeric.Class.Qualified.Thms
meta import Lean.Util.CollectAxioms

/-! # Kernel replay of a composed family and its specialized clients -/

namespace Silmaril.Logic.Lem.Numeric.Class.Qualified.Tests
open scoped Shallow

private def files := lem_files% ["test.lem" => "class (C ''n) val run : vector bool ''n -> bool end
let alias xs = run xs
val f : forall ''w. C ''w => vector bool ''w -> bool
let f xs = alias xs
instance (C 2) let run v = v.[1] end
let test = (f : vector bool 2 -> bool)"]

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

private abbrev D := Vector.types .unit
private def use (t : Surface.Target) :=
  let eq : (Class.rules t).target = (Numeric.Adapter.rules t .unit).target := rfl
  let a := Elaboration.Component.left (D := D) eq
  let b := Elaboration.Component.right (D := D) eq
  (Class.hooks a).orElse ((Qualified.hooks a b rfl).orElse (Numeric.Adapter.adapter t .unit _ b))
private def small := files.link _ D (use t) (by rcases ht with rfl | rfl <;> lem_rfl)
private abbrev sc : Elaboration.Signature := ⟨[], .arr (Vector.vec .bool 2) .bool⟩
private def cert := (Meaning.definition? (Elaboration.Component.left (a := Class.rules t)
  (b := Numeric.Adapter.rules t .unit) rfl) (small ht).development ["Test", "test"] sc 32).get
    (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem second (xs : Fin 2 → Bool) : (cert ht).value.apply Fin.elim0 xs = xs 1 := by
  rcases ht with rfl | rfl <;> lem_rfl

private abbrev method : Ty 0 1 := .arr (.vector .bool (.var 0)) .bool
private abbrev profile : FamilyProfile := ⟨0, 1, ⟨[], .arr (.prod method .bool) method⟩⟩
private def fam := (Shallow.family? (small ht).development ["Test", "f"] profile).get
    (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem entire (n : Nat) (v : Fin n → Bool) (g : (Fin n → Bool) → Bool) (stop : Bool) :
    (fam ht).apply (fun _ => n) (by simp [Satisfies]) Fin.elim0 (g, stop) v = g v := by
  rcases ht with rfl | rfl <;> lem_rfl

example (xs : Fin 2 → Bool) : Meaning.denote (cert ht) Fin.elim0 xs = xs 1 :=
  (congrFun (Meaning.denotes (cert ht) _).symm xs).trans (second ht xs)

example (V : HOL4.FromLem.Family.Vocabulary 0) (stem : String) (xs : Fin 2 → Bool) :
    (cert (.inl rfl)).value.readHOL4 (cert (.inl rfl)).available V stem Fin.elim0 xs = xs 1 :=
  (congrFun ((cert (.inl rfl)).value.readHOL4_eq ..) xs).trans (second (.inl rfl) xs)

example (xs : Fin 2 → Bool) :
    (cert (.inr rfl)).value.readIsabelle (cert (.inr rfl)).available Fin.elim0 xs = xs 1 :=
  (congrFun ((cert (.inr rfl)).value.readIsabelle_eq ..) xs).trans (second (.inr rfl) xs)

private def plan := (Shallow.success (Standard.prepare t files.val)
  (by rcases ht with rfl | rfl <;> lem_rfl)).val

private def linked := files.link _ _ (standard (plan ht)).hooks (by rcases ht with rfl | rfl <;> lem_rfl)

private def client := (Meaning.definition? (part (plan ht)) (linked ht).development ["Test","test"] sc 32).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem observed : (client ht).value.apply Fin.elim0 = Meaning.denote (client ht) Fin.elim0 :=
  Meaning.denotes (client ht) _

run_cmd do
  for n in [``inputs_lower, ``Use.correct, ``admits_iff, ``reads, ``source, ``installed, ``targets,
      ``entire, ``second, ``observed] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Numeric.Class.Qualified.Tests
