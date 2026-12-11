module

import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import all Silmaril.Logic.Lem.Scheduling.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.List.SplitOn.Basic
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
meta import Lean.Util.CollectAxioms

/-! # Excluded ordinary bodies are checked, never published or evaluated -/

namespace Silmaril.Logic.Lem.CrossTarget.Private.Tests
open Elaboration

-- Kernel check with both printers between the val and the OCaml body.
open scoped Shallow
private def b := lem_files% ["num.lem" => "val natPow : nat -> nat -> nat
  declare hol target_rep function natPow = infix `**`
  declare isabelle target_rep function natPow = infix `^`
  let {ocaml} natPow x y = x"]
private def h := lem_standard% b .hol
private def i := lem_standard% b .isabelle

example : (compare h i true).isOk = false := by lem_rfl
example : (Spine.checkStrict (.standard h) (.standard i)).isOk := by lem_rfl

private def injection := "val ocaml_inject : forall 'a. nat * natural -> mword 'a
declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`"

private def source := lem_files% [
"num.lem" => "type natural type integer val integerFromNatural : natural -> integer",
"machine_word.lem" => "open import Num
type mword 'a
type ty8
class (Size 'a) val size : nat end
val ocaml_inject : forall 'a. nat * natural -> mword 'a
declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`
val proverWordFromInteger : forall 'a. integer -> mword 'a
val wordFromInteger : forall 'a. Size 'a => integer -> mword 'a
let inline {isabelle;hol;coq} wordFromInteger i = proverWordFromInteger i
val wordFromNatural : forall 'a. Size 'a => natural -> mword 'a
declare hol target_rep function wordFromNatural = `words$n2w`
let inline {isabelle} wordFromNatural n = wordFromInteger (integerFromNatural n)
let {ocaml} wordFromNatural n = ocaml_inject (size, n)"]
private def wh := lem_standard% source .hol
private def wi := lem_standard% source .isabelle

private theorem wordAccepted : (Spine.checkStrict (.standard wh) (.standard wi)).isOk := by lem_rfl
example : (compare wh wi true).isOk = false := by lem_rfl
example : wh.development.world.vacant ["Machine_word", "ocaml_inject"] := by lem_rfl
example : wi.development.world.vacant ["Machine_word", "ocaml_inject"] := by lem_rfl

private def inspect (ss : Sources) (name : Key) : Option (Bool × Bool × Bool) := do
  let .ok h := Standard.linkSources .hol ss | none
  let .ok i := Standard.linkSources .isabelle ss | none
  let strict := Spine.checkStrict (.standard h) (.standard i)
  return ((compare h i true).isOk, strict.isOk, h.development.world.vacant name && i.development.world.vacant name)

private def machine (edit : String → String) :=
  let ss := source.val.map fun f => (f.filename, if f.filename == "machine_word.lem" then edit f.source else f.source)
  inspect ss ["Machine_word", "ocaml_inject"]

#guard machine id == some (false, true, true)
#guard machine (fun word => word.replace "(size, n)" "(true, n)") == some (false, false, true)
#guard machine (fun word => word.replace "ocaml_inject (size, n)" "wordFromNatural n") == some (false, false, true)
#guard machine (fun word => word.replace "declare ocaml target_rep function ocaml_inject = `Lem.machine_word_inject`" "") ==
  some (false, false, true)
#guard machine (fun word => word.replace "Lem.machine_word_inject" "Lem..machine_word_inject") ==
  some (false, false, true)
#guard machine (fun word => word.replace injection "" ++ "\n" ++ injection) == some (false, false, true)
#guard machine (fun word => word ++ "\nval leak : nat * natural -> mword ty8 let leak x = ocaml_inject x") == none

private def classes (early late : String) : Sources :=
  [("tag.lem", "class (Tag 'a) val tag : 'a -> bool end
class (Req 'a) val req : 'a -> bool end
" ++ early ++ "
val test : forall 'a. Tag 'a => 'a -> bool
let {hol;isabelle} test x = tag x
let {ocaml} test x = req true
" ++ late)]

private def factory := "instance (Req bool) let req x = x end"

#guard inspect (classes factory "") [] == some (false, true, true)
#guard inspect (classes "" factory) [] == some (false, false, true)
#guard inspect (classes "" "") [] == some (false, false, true)

-- An excluded body needs an instance from an unimported preceding
-- module. Both private certificates must retain the actual registration.
private def externalInstance : Sources := [
  ("base.lem", "class (Req 'a) val req : 'a -> bool end"),
  ("provider.lem", "open import Base " ++ factory),
  ("client.lem", "open import Base
    class (Tag 'a) val tag : 'a -> bool end
    val test : forall 'a. Tag 'a => 'a -> bool
    let {hol;isabelle} test x = tag x
    let {ocaml} test x = req true")]

#guard Id.run do
  let .ok h := Standard.linkSources .hol externalInstance | return false
  let .ok i := Standard.linkSources .isabelle externalInstance | return false
  let some (_, ⟨l, .value (.plain (.only [.ocaml]) b)⟩) := (declarations (Spine.standard h).source.inputs).getLast? | return false
  let some (_, rhs) := bindingRhs b | return false
  let .ok p := checkPair (.standard h) (.standard i) ["Client", "test"] l rhs | return false
  return (p.val.1.scope.visible.modules.lookup "Provider").isNone &&
    p.val.1.instances.map (fun (k, r) => (k.dropLast, r.cls.path)) == [(["Provider"], ["Base", "Req"])]

-- Equal ordered factories across selections do not prove that an
-- unimported instance preserves this definition's earlier translation.
#guard match linkSources Examples.hiddenSources true with
  | .error _ => false
  | .ok d => (Spine.checkStrict (.standard d.hol) (.standard d.isa)).isOk &&
      !(Spine.checkFinal (.standard d.hol) (.standard d.isa) ["Client", "answer"]).isOk

namespace History

attribute [local instance] Private.profileEq
set_option maxRecDepth 32768
private def files := lem_files% [
  "base.lem" => "
class (Flag 'a) val flag : 'a -> bool end
instance (Flag bool) let flag x = true end",
  "right.lem" => "open import Base instance (Flag bool) let flag x = false end",
  "num.lem" => "open import Base
val natPow : nat -> nat -> nat
let {ocaml} natPow x y = if flag true then x else y
declare hol target_rep function natPow = infix `**`
declare isabelle target_rep function natPow = infix `^`
val chosen : forall 'a. Flag 'a => 'a -> bool
let {hol; isabelle} chosen x = flag true
let {ocaml} chosen x = flag true
let inline {coq} chosen x = flag true
val other : bool -> bool
let other x = flag true
declare coq target_rep function other x = flag true
assert selected_answer : other true"]

-- Preserve the exact parsed input while comparing two legal independent schedules.
private def moveClient : (fs : List Surface.File) → {gs // fs.Perm gs}
  | [base, right, client] => ⟨[base, client, right], .cons base (.swap client right [])⟩
  | fs => ⟨fs, .refl fs⟩

/-- Replay the very same named texts with the pinned printers. -/
public def orders : List (List (String × String)) :=
  [files.val, (moveClient files.val).val].map fun fs => fs.map fun f => (f.filename, f.source)

private def late {ss} (p : Shallow.Parsed ss)
    (ok : (Standard.linkFiles .isabelle (moveClient p.val).val).toOption.isSome) : Spine .isabelle ss :=
  let d := (Shallow.success _ ok).val
  .standard ⟨d.1, p.val, p.property, d.2.reindex (moveClient p.val).property⟩

-- Filtering by lexical imports alone would miss the change of supplier.
private def missed (l r : Namespace) (a b : Classes.Adapter.Inventory) : Bool :=
  sameScope l r && (l.modules.lookup "Right").isNone && (r.modules.lookup "Right").isNone &&
    decide ((a.visible l).context.factories = (b.visible r).context.factories) &&
    a.context.factories.map (fun p => p.1.dropLast) == [["Right"], ["Base"]] &&
    b.context.factories.map (fun p => p.1.dropLast) == [["Base"]]

open Directives in
private def mismatch {ss} (h : Spine .hol ss) (i : Spine .isabelle ss) (p : Key × Surface.Decl) : Option Bool :=
  let (path, d) := p
  match d.val with
  | .value (.plain (.only [.ocaml]) b) => do
    let (x, rhs) ← bindingRhs b
    let k := path ++ [x.val]
    if x.val = "natPow" then
      let .ok a := h.checkOtherBody k d.span rhs | return false
      let .ok c := i.checkOtherBody k d.span rhs | return false
      return decide (a.sig.scheme = c.sig.scheme) &&
        missed a.site.scope.visible c.site.scope.visible a.info c.info &&
        !(h.checkOtherPair i k d.span rhs).isOk && !(h.checkAccounted i p).isOk
    let .ok a := Private.check h k d.span rhs | some false
    let .ok c := Private.check i k d.span rhs | some false
    return decide (a.spec.qualified = c.spec.qualified) &&
      missed a.scope.visible c.scope.visible
        (visible h a.anchor.world a.bodyRules a.scope.visible) (visible i c.anchor.world c.bodyRules c.scope.visible) &&
      !(h.checkAccounted i p).isOk
  | .value (.inline ts b) => do
    let .ok a := Inactive.checkInline h path d.span ts b | some false
    let .ok c := Inactive.checkInline i path d.span ts b | some false
    return decide (a.primary = c.primary ∧ a.req.2 = c.req.2) &&
      missed a.site.scope.visible c.site.scope.visible a.site.info c.site.info && !(h.checkAccounted i p).isOk
  | .directive (.termRep dst kind id xs (.replacement rhs)) => do
    let .ok a := Inactive.Replacement.check h path d.span dst kind id xs rhs | some false
    let .ok c := Inactive.Replacement.check i path d.span dst kind id xs rhs | some false
    return decide (a.key = c.key ∧ a.req.2 = c.req.2) &&
      missed a.site.scope.visible c.site.scope.visible a.site.info c.site.info && !(h.checkAccounted i p).isOk
  | _ => none

private def early := Spine.standard (lem_standard% files .hol)
private def later := late files (by lem_rfl)

-- Only the selected control runs. Private candidates are checked for typing.
private def regression : Bool := Id.run do
  let h := early
  let i := later
  let k := ["Num", "chosen"]
  return decide (h.finalInventory.context.factories = i.finalInventory.context.factories) &&
    h.development.claims.map Claim.run == [false] && i.development.claims.map Claim.run == [true] &&
    (h.checkReplay k).isOk && !(i.checkReplay k).isOk &&
    (declarations h.source.inputs).filterMap (mismatch h i) == [true, true, true, true] &&
    !sameScope h.exports i.exports && !(h.checkStrict i).isOk

private theorem rejected : regression := by lem_rfl

-- Under a common schedule all four source sites check. A later Right
-- still invalidates final-instance replay on *both* selections.
#guard orders.all fun ss => Id.run do
  let .ok a := Standard.linkSources .hol ss | return false
  let .ok b := Standard.linkSources .isabelle ss | return false
  let h := Spine.standard a
  let i := Spine.standard b
  let before := (ss[1]?).map Prod.fst == some "right.lem"
  let k := ["Num", "chosen"]
  return (h.checkStrict i).isOk && (h.checkReplay k).isOk == before && (i.checkReplay k).isOk == before &&
    h.development.claims.map Claim.run == [!before] && i.development.claims.map Claim.run == [!before]

end History

run_elab do
  for name in [``wordAccepted, ``Spine.checkStrict, ``Spine.Strict.excluded, ``Private.Body.atSource,
      ``Private.Body.preceded, ``Private.Body.foreignPreceded, ``view_fresh, ``view_hidden, ``Spine.Replay.denotes,
      ``History.rejected, ``Spine.OtherPair.preceding, ``Spine.OtherPair.factories, ``view_inventory, ``visible_factories, ``Private.Pair.preceding,
      ``Private.Pair.factories, ``Factories.Table.derivable_iff, ``Factories.Table.exists_selected_iff,
      ``Factories.Table.selected_iff] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.CrossTarget.Private.Tests
