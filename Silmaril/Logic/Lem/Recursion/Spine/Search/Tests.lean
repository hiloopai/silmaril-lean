module

import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Read
meta import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Read
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms
import Silmaril.Logic.Lem.Recursion.Spine.Search.Linked
meta import Silmaril.Logic.Lem.Recursion.Spine.Search.Linked

/-! # Ordered hits, exhaustion and changes to the lexical comparison

The two search clauses use the pinned InstructionSemantics example
at 3802cb0, lines 425–431. See NOTICES/Lem/LICENSE. -/

namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Tests
open Elaboration

private def src := "type action = Write_reg of bool * bool | Read_reg of bool * bool | Idle
val (=) : bool -> bool -> bool
let (=) x y = if x then y else if y then false else true
let rec find_r s r =
  match s with
  | Write_reg r1 v1 :: s -> if r1 = r then v1 else find_r s r
  | _ :: s -> find_r s r
  end"

private def client := "open import Demo
assert first : find_r [Idle; Read_reg true false; Write_reg false false; Write_reg true true; Write_reg true false] true
assert zero : find_r [Write_reg true false; Write_reg true true] true
assert wrong : find_r [Idle; Write_reg false true] true
assert other : find_r [Idle] true
assert empty : find_r [] true"

private def both (ok : Surface.Target → Bool) := ok .hol && ok .isabelle

private def readings {t fs} (p : Standard.Prepared t)
    (b : DevelopmentWith ((rules p.patterns t).union p.rules rfl) p.types fs) : List (List Elaboration.Key) :=
  let own := Component.left (a := rules p.patterns t) (b := p.rules) (D := p.types) rfl
  let std := Component.right (a := rules p.patterns t) (b := p.rules) (D := p.types) rfl
  let r := Written.bundle p std own.rules (adapter p).hooks
  (CrossTarget.Scheduled.sites b.files).filterMap fun a =>
    if (r.install (a.through.rules_eq.symm.trans b.files.extension.rules_eq)
        (a.through.types_eq.symm.trans b.files.extension.types_eq) a.install).isSome then
      some (a.pub.values.map a.scope.key)
    else none

private def run (t : Surface.Target) (s : String) : Check (List Bool) :=
  (parseSources [("client.lem", client), ("demo.lem", s)]).bind fun fs =>
    (Standard.prepare t fs).bind fun p =>
      let h := (adapter p).hooks
      let i := Component.right (a := rules p.patterns t) (b := p.rules) (D := p.types) rfl
      (linkFilesWith _ _ h fs).bind fun b => do
        unless readings p b == [[["Demo", "find_r"]]] do reject default "missing written search"
        let some x := recover? p b ["Demo", "find_r"] i h | reject default "missing saved search"
        unless x.decl.span.start.line == 4 && x.origin.layout.ctor.root.val == "Write_reg" &&
            (recover? p b ["Client", "find_r"] i h).isNone do reject default "wrong search site"
        if x.equalKeys?.isSome then reject default "unexpected Leibniz certificate"
        return b.claims.map Claim.run

#guard both fun t => (run t src).toOption == some [true, false, false, false, false]

-- Only a false key and true query pass this asymmetric comparison.
private def altered := src.replace "if x then y else if y then false else true" "if x then false else y"
#guard both fun t => (run t altered).toOption == some [false, false, true, false, false]

-- The unextended linker cannot choose a result for the missing row.
#guard both fun t => !(Standard.linkSources t [("demo.lem", src)]).isOk

private def rejects (before after : String) :=
  both fun t => Id.run do
    let .ok fs := parseSources [("demo.lem", src.replace before after)] | return false
    let .ok p := Standard.prepare t fs | return false
    return !(linkFilesWith _ _ (adapter p).hooks fs).isOk

#guard rejects "v1 :: s" "v1 :: rest"
#guard rejects "_ :: s" "_ :: rest"
#guard rejects "else find_r s r" "else find_r s r1"
#guard rejects "r1 = r" "r = r1"
#guard rejects "then v1" "then r1"
#guard rejects "r1 v1 ::" "r1 r1 ::"
#guard rejects "Write_reg r1 v1" "Unknown r1 v1"
#guard rejects "  | _ :: s -> find_r s r" "  | _ -> find_r s r"
#guard rejects "let rec find_r" "val find_r : list action -> bool -> nat\nlet rec find_r"

-- A renamed function with no empty-list case. Certification includes
-- the whole written match and the guard from the preceding scope.
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false

private def input := lem_files% ["seen.lem" => "
type event = Put of bool * bool | Other
let (=) x y = if x then false else y
let rec latest events query =
  match events with
  | Put key answer :: events -> if key = query then answer else latest events query
  | _ :: events -> latest events query
  end"]

private def check (t : Surface.Target) : Check (List (List Elaboration.Key)) :=
  (Standard.prepare t input.val).bind fun p =>
    (linkFilesWith _ _ (adapter p).hooks input.val).map (readings p)

theorem accepted (isa : Bool) :
    check (if isa then .isabelle else .hol) = .ok [[["Seen", "latest"]]] := by
  cases isa <;> lem_rfl

theorem strict (isa : Bool) :
    (Standard.linkFiles (if isa then .isabelle else .hol) input.val).isOk = false := by
  cases isa <;> lem_rfl

run_elab do
  for name in [``Written.Reading.lowers, ``Written.Reading.completion, ``Written.Reading.hit, ``Written.Reading.partial_iff,
      ``Written.Reading.exhausted, ``Written.Reading.targets_iff, ``Written.Reading.runtime, ``Written.Reading.valid,
      ``Written.bundle, ``accepted, ``strict] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Recursion.Spine.Search.Tests
