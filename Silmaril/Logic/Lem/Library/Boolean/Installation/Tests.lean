module

import all Silmaril.Logic.Lem.Library.Boolean.Installation.Thms
import all Silmaril.Logic.Lem.Directives.Linker.Whole.Read
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Library.Boolean.Installation.Thms

/-! # Match Bool operands in a development that also contains a false claim -/

namespace Silmaril.Logic.Lem.Library.Boolean.Installation.Tests
open Core Elaboration CrossTarget.Scheduled Reconstruction.Whole
open scoped Shallow

private def original := lem_files% ["bool.lem" => "
val not : bool -> bool
let not x = match x with true -> false | false -> true end
val (&&) [`and`] : bool -> bool -> bool
let (&&) x y = match (x, y) with (true, true) -> true | _ -> false end
val (||) [`or`] : bool -> bool -> bool
let (||) x y = match (x, y) with (false, false) -> false | _ -> true end
val (-->) [`imp`] : bool -> bool -> bool
let (-->) x y = match (x, y) with (true, false) -> false | _ -> true end
val (<->) [`equiv`] : bool -> bool -> bool
let (<->) x y = match (x, y) with (true, true) -> true | (false, false) -> true | _ -> false end
val xor : bool -> bool -> bool
let inline xor x y = not (x <-> y)",
  "client.lem" => "open import Bool assert deliberate : false"]

set_option maxRecDepth 80000

private def project (isa : Bool) :=
  original.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private theorem census (isa : Bool) :
    let b := (project isa).development
    checked (project isa).prepared.rules.target (sites b.files) = ops := by
  cases isa <;> lem_rfl

example (isa : Bool) :
    let b := (project isa).development
    Justified (project isa).prepared.rules.target (sites b.files) (Development.runtime b.world) :=
  designated _ (complete (census isa))

private def directives {t} (p : Standard.Prepared t) : Directives.Linker.Whole.Config t p.rules p.types :=
  {selected := rfl, hooks := p.hooks, classes := some p.classes}

-- No assertion truth is needed to read the entire history.
example (isa : Bool) :
    let d := project isa
    let t := if isa then Surface.Target.isabelle else .hol
    let A := (Directives.Linker.Whole.alignment (Directives.Linker.Whole.handlers t) t).union (law t)
    ∃ x : BatchTree _ d.prepared.rules.target d.source.inputs (Reconstruction.eraseBuild d.development), x.Matches A :=
  let p := (project isa).prepared
  let R := Directives.Linker.Whole.builtin (directives p)
  (R.union reader).covers _ rfl rfl (by cases isa <;> lem_rfl)

private def missing : Rows :=
  [(⟨default, .lit (.bool false)⟩, ⟨default, .lit (.bool true)⟩)]

-- The missing true row would return the correct false result if defaults counted.
example : (table? .neg missing).isNone := by decide +kernel

private def arg (x : String) : Surface.Expr := ⟨default, .ident ⟨⟨default, x⟩, []⟩⟩

-- Symmetry of the result cannot hide reversed source arguments.
example : (input? "a" "b" (.bin .conj) (.tuple [arg "b", arg "a"])).isNone := by decide +kernel

open Adapter (Symbol)
private abbrev w := World.initial
private def saved (b : Binary) := (Symbol.booleanBody (.bin b)).map w.data

example : (Numbers.Installation.defines? (Op.bin .conj).key (saved .conj)
    (.add w (Op.bin .conj).key _ (saved .conj) rfl)).isSome := by decide +kernel

-- Distinct operations at the same scheme, with a valid fresh key.
example : (Numbers.Installation.defines? (Op.bin .conj).key (saved .conj)
    (.add w (Op.bin .conj).key _ (saved .disj) rfl)).isNone := by decide +kernel

end Silmaril.Logic.Lem.Library.Boolean.Installation.Tests
