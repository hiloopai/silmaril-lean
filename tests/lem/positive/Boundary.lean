module

import all tests.lem.positive.Reading
import all tests.lem.positive.Imports
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A declined installation cannot hide later test jobs -/

namespace Silmaril.Logic.Lem.Tests.Positive.Boundary
open Reconstruction.Expression.Read.Combined
open scoped Shallow
set_option maxRecDepth 32768

def src := lem_files% [
  "use.lem" => "import Lib let b = Lib.b",
  "lib.lem" => "type t = | Tag let b = true"]

def linked (isa : Bool) := src.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

/-- Remove the installation callback from the reader, leaving the linked history intact. -/
def observe (isa : Bool) (file : String) : Option (Bool × Nat × List Nat × List (String × Bool)) := do
  let d := linked isa
  let (focus, others) := sites file (Guarded.expressions d.prepared) d.development.files rfl rfl
  let x ← focus
  return (x.complete, x.matched, x.declines.map (·.jobIndex), others)

theorem independent (isa : Bool) :
    observe isa "use.lem" = some (true, 1, [], [("lib.lem", false)]) := by
  cases isa <;> decide +kernel

theorem later (isa : Bool) :
    observe isa "lib.lem" = some (false, 1, [0], [("use.lem", true)]) := by
  cases isa <;> decide +kernel

/-- The intact build admits a certificate only with the installation reader. -/
def certificates (isa : Bool) : Bool × Bool :=
  let d := linked isa
  ((inspect "use.lem" (Guarded.expressions d.prepared) d.development).1,
   (inspect "use.lem" (Reconstruction.Whole.standardReader d.prepared) d.development).1)

theorem needsImport (isa : Bool) : certificates isa = (false, true) := by
  cases isa <;> decide +kernel

open Elaboration

def mixed := lem_files% [
  "use.lem" => "import Lib let rec keep (x : bool) = x",
  "lib.lem" => "val f : list bool -> bool
let rec f l = match l with [] -> true | x :: xs -> f xs end
let rec keep (l : list bool) : bool = match l with [] -> true | x :: xs -> keep xs end"]

/-- The imported unsigned match and the unsigned client have the
same name. Only the client can use the clause rule. -/
def checks (t : Surface.Target) : Check (Bool × Bool × Bool) :=
  (Lem.Standard.prepare t mixed.val).bind fun p =>
    let inc := Component.right (a := Recursion.Clauses.rules t) (b := p.rules) (D := p.types) rfl
    let hooks := (Recursion.Clauses.adapter p).hooks
    (linkFilesWith _ _ hooks mixed.val).map fun b =>
      let base := Imports.ofSupply (.standard p)
      let sel := (Imports.clauses t).union base.pick rfl
      let lib := (base.lift inc sel).bundle
      let localOnly := inFile "use.lem" (Recursion.Clauses.Written.bundle p inc hooks)
      let both := lib.union localOnly
      ((inspect "use.lem" (lib.readerWith p inc 256 hooks) b).1,
       (inspect "use.lem" (localOnly.readerWith p inc 256 hooks) b).1,
       (inspect "use.lem" (both.readerWith p inc 256 hooks) b).1)

theorem distinctRules (isa : Bool) :
    checks (if isa then .isabelle else .hol) = .ok (false, false, true) := by
  cases isa <;> lem_rfl

-- In the split source each body starts in the root. Only the
-- closing parenthesis of its refutable parameter is elsewhere.
private def inputs (split : Bool) := if split then
  (lem_files% ["tests/use.lem" => "
let pick (true
# 1 \"other.lem\"
)
# 1 \"tests/use.lem\"
= true
let rec again (true
# 1 \"other.lem\"
)
# 1 \"tests/use.lem\"
= true"]).val
else (lem_files% ["tests/use.lem" => "let pick (true) = true let rec again (true) = true"]).val

private theorem parameterAuthority {t r} {p : Lem.Standard.Prepared t} (a : Authority p r) :
    Authority p (Pattern.Partial.Parameter.rules p.patterns r) := ⟨a.back, a.desc⟩

private def parameters (isa split : Bool) : Check (Bool × Option (List Nat)) :=
  let t := if isa then Surface.Target.isabelle else .hol
  let fs := inputs split
  (Lem.Standard.prepare t fs).bind fun p =>
    let inc := Component.right (a := Recursion.Clauses.rules t) (b := p.rules) (D := p.types) rfl
    let std := inc.trans (Pattern.Partial.Parameter.component p.patterns _ p.types)
    let hooks := (p.parameterOver inc (Recursion.Clauses.adapter p)).hooks
    (linkFilesWith _ _ hooks fs).map fun b =>
      let root := "tests/use.lem"
      let auth := (Authority.standard p).extend (clauses (t := t) (r := p.rules) rfl)
      let permit := (Component.refl (D := p.types) _).rules
      let extra := Recursion.Clauses.Written.bundle p std hooks (clausePermit p root permit)
      let R := reader p root std (parameterAuthority auth) hooks (some (inFile root extra))
        (Pattern.Source.Completion.parameter permit) none
      let (ok, focus, _) := inspect root R b
      (ok, focus.map fun x => x.declines.map (·.jobIndex))

theorem bothParameters (isa : Bool) : parameters isa false = .ok (true, some []) := by
  cases isa <;> lem_rfl

theorem foreignEndpoints (isa : Bool) : parameters isa true = .ok (false, some [0, 1]) := by
  cases isa <;> lem_rfl

end Silmaril.Logic.Lem.Tests.Positive.Boundary
