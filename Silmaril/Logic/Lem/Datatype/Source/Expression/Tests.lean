module

import all Silmaril.Logic.Lem.Datatype.Source.Expression.Read
import all Silmaril.Logic.Lem.Datatype.Adapter.Defs
import all Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Shallow.Defs

/-! # A checked family and its original record assertion -/

namespace Silmaril.Logic.Lem.Datatype.Source.Expression.Tests
open Core Elaboration Adapter Reconstruction.Expression
open scoped Shallow
set_option maxRecDepth 60000

private def files := lem_files% ["either.lem" =>
  "type either 'a 'b
  = Left  of 'a
  | Right of 'b
   type row 'a = <| value : 'a; flag : bool |>",
  "cell.lem" =>
  "open import Either
   let root = <| value = <| flag = false; value = true |>; flag = true |>
   assert seen : (<| (<| flag = true; value = false |>) with value = true |>).flag
   assert path : root.Either.value.Either.flag
   assert tagged : (<| value = ((Left false) : either bool bool); flag = true |>).flag"]

private def p := (Shallow.success (prepare .hol .unit files.val) (by lem_rfl)).val
private def dev := (files.link (p.rules .hol) p.types (p.adapter .hol).hooks (by lem_rfl)).development
private abbrev w := dev.world
private def runtime {P : Prepared} {fs} (v : DevelopmentWith (P.rules .hol) P.types fs) : Runtime P v.world :=
  ⟨.hol, _, v.files.extension.rules_eq, v.files.extension.types_eq, .refl _⟩
private def C : Runtime p w := runtime (P := p) dev
private def claim : Claim w := (Shallow.namedClaim dev ["Cell", "seen"] (by lem_rfl)).claim
private def operandType {v : World} (u : Claim v) : Option (Ty 0) :=
  match u.term with
  | .app (a := t) .. => some t
  | _ => none

private def r := ((operandType claim).bind (rowAt? p ["Either", "flag"])).get (by lem_rfl)

private abbrev Evidence {P v} (c : Runtime P v) (u : Claim v) :=
  Read.Result v u.scope (X := Form P.families u.scope []) (code c) (published c)
    [] Fin.elim0 u.source.val u.term

private def readClaim {P : Prepared} {v : World} (c : Runtime P v)
    (u : Claim v) : Option (Evidence c u) :=
  Read.read v u.scope (X := Form P.families u.scope []) (code c) (published c)
    (records (ps := []) c u.scope).step 12 [] Fin.elim0 u.source.val u.term

private def witness := (readClaim C claim).get (by lem_rfl)

private def other : Claim w := (Shallow.namedClaim dev ["Cell", "path"] (by lem_rfl)).claim
private def pathWitness := (readClaim C other).get (by lem_rfl)

private def variant : p.Member := ⟨p.families[1]'(by decide +kernel), List.getElem_mem _⟩
private def left : Layout p.families 0 :=
  ⟨variant, by lem_rfl, ⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩, fun _ => .bool⟩

private def input := files.val[0]'(by decide +kernel)
private def ds := (Source.typeGroups input)[0]'(by decide +kernel)
private theorem src : InSources files.val ["Either"] (.types ds) :=
  ⟨input, List.getElem_mem _, "Either", by lem_rfl, .head⟩

private theorem uniqueGroup : UniqueAt p left.family.val.schema := by decide +kernel

private abbrev Public {P v} (c : Runtime P v) (b : Layout P.families 0) :=
  Exposes v.frame (b.branch (carriers c)).law b.index b.tag "Left"

private theorem occurrence : Declared p w left.header.modulePath ds :=
  (show ["Either"] = left.header.modulePath by lem_rfl) ▸ declared dev src

set_option maxHeartbeats 900000 in
private theorem exposed : Public C left :=
  left.exposes C occurrence (by lem_rfl) uniqueGroup (by lem_rfl)

private def tagged : Claim w := (Shallow.namedClaim dev ["Cell", "tagged"] (by lem_rfl)).claim

-- The path and reference both come from the claim. The selector's operand
-- is the fully applied record constructor, whose first argument is Left false.
private def parts {v : World} (u : Claim v) : Option (Surface.Path × Ref v.frag 0) := do
  let .field ⟨_, .paren ⟨_, .record none ((_, rhs) :: _)⟩⟩ _ := u.source.val | none
  let .typed ⟨_, .paren ⟨_, .app ⟨_, .ident x⟩ _⟩⟩ _ := rhs.val | none
  let .app _ (.app (.app _ (.app (.global z) _)) _) := u.term.erase | none
  return (x, z)

private def pair := (parts tagged).get (by lem_rfl)
private def checkHead {P v} (c : Runtime P v) (b : Layout P.families 0) (h : Public c b)
    (ns : Namespace) (x : Surface.Path) (z : Ref v.frag 0) :=
  ctor? (ps := []) (ls := []) (Γ := Fin.elim0) (ns := ns) c b "Left" h x (.global z)

set_option maxHeartbeats 900000 in
private def headWitness := (checkHead C left exposed tagged.scope pair.1 pair.2).get (by lem_rfl)

private def name (s : String) : Surface.Path := ⟨⟨default, s⟩, []⟩

private theorem wrongTag :
    (checkHead C left exposed tagged.scope (name "Right") pair.2).isSome = false := by lem_rfl

private def changed {P v} (c : Runtime P v) (r : Row P.families 0) (u : Claim v)
    (fields : List (String × Bool)) (selector : String) :=
  let fs : Fields := fields.map fun (k, v) => (name k, ⟨default, .lit (.bool v)⟩)
  let e : Surface.ExprNode := .field ⟨default, .record none fs⟩ (name selector)
  (Read.read v u.scope _ _ (recordsWith (ps := []) c u.scope (fun _ _ => some r)).step 12 [] Fin.elim0 e u.term).isSome

-- Same Boolean result is insufficient. The saved update includes the selector
-- of the old record, and replacing that operand by true changes the term.
private theorem wrongSource :
    changed C r claim [("value", true), ("flag", true)] "flag" = false := by lem_rfl
private theorem duplicate :
    changed C r claim [("value", true), ("flag", true), ("flag", true)] "flag" = false := by lem_rfl
private theorem missing : changed C r claim [("value", true)] "flag" = false := by lem_rfl
private theorem wrongSelector :
    changed C r claim [("value", true), ("flag", true)] "value" = false := by lem_rfl

-- Kernel equality of the checked claim and the independent tree, at
-- the designated runtime. The concrete Booleans below are executable tests.
private def direct {P v} (c : Runtime P v) (u : Claim v) (z : Evidence c u) : Bool :=
  letI := v.types
  z.tree.denote v.runtime Fin.elim0 (meaning (ps := []) (carriers c) Fin.elim0) (fun i => i.elim0)

private theorem preserved {P v} (c : Runtime P v) (u : Claim v) (z : Evidence c u) :
    u.run = direct c u z :=
  let _ := v.types
  congrFun (z.eval (v.dataIncludes c.rules rfl).agrees (v.listsIncludes c.rules rfl).agrees
    (realizes_runtime (ps := []) c Fin.elim0)) _

private theorem seen : claim.run = direct C claim witness := preserved C claim witness
private theorem chained : other.run = direct C other pathWitness := preserved C other pathWitness

#guard dev.claims.map Claim.run == [true, false, true]

-- A complete overwrite erases the base in Core. Use the original
-- introduction as both result and base, or supply the changed base.
private def overwrite {P v} (c : Runtime P v) (r : Row P.families 0) (u : Claim v)
    (supply changed : Bool) : Option Bool := do
  let .field ⟨_, .paren ⟨_, .record (some src) _⟩⟩ _ := u.source.val | none
  let .paren ⟨_, .record none fs⟩ := src.val | none
  let upd ← Read.argument? r.layout.self u.term
  let retained ← Read.argument? .bool upd.arg
  let old ← Read.argument? r.layout.self retained.arg
  let hint := if supply then some (if changed then upd.arg else old.arg) else none
  let candidate := record? (ps := []) (ls := []) (ns := u.scope) c r fs (some src) old.arg hint
  let go := Read.read v u.scope _ _ (recordsWith (ps := []) c u.scope (fun _ _ => some r)).step 12
  return (candidate.bind fun x => x.read? go).isSome

private theorem erasedBase : overwrite C r claim false false = some false := by lem_rfl
private theorem suppliedBase : overwrite C r claim true false = some true := by lem_rfl
private theorem changedBase : overwrite C r claim true true = some false := by lem_rfl

end Silmaril.Logic.Lem.Datatype.Source.Expression.Tests
