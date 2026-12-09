module

import Silmaril.Cerberus.Bmc.CatSmt.Staged.Thms
import Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
meta import Silmaril.Cerberus.Bmc.CatSmt.Staged.Defs
meta import Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary.Defs
meta import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Defs

namespace Silmaril.Tests.Cerberus.BmcCatStaged

open Silmaril.Cerberus.Bmc Cat CatSmt CatSmt.Staged Silmaril.Logic.Smt
open FiniteGuarded (TermMatrix)
open FiniteGuarded.Staged (Block indexedNames valuation)

private def c₀ : Context := Context.start [("enabled", .bool)]
private def extra : Name := .ordinary "withId"
private def first : Binding := ⟨.hb, .plus (.prim .po)⟩
private def second : Binding := ⟨extra, .star (.ref .hb)⟩
private def cycle : Constraint := ⟨.acyclic, none, .diff (.ref extra) (.identity allEvents)⟩
private def nonempty : Constraint := ⟨.empty, none, .ref extra⟩
private def source : Program := ⟨[first, second], [cycle, nonempty], [], []⟩

private def edge (r : BaseRel) (a b : Fin 2) : Bool := r == .po && a != b
private def env (enabled : Bool) : Env 2 :=
  ⟨fun a => a == 0 || enabled, fun _ => false, fun _ _ => false, edge⟩
private def inputs : Inputs 2 :=
  ⟨fun a => if a = 0 then .bool true else .var "enabled", fun _ _ => .bool false,
    fun r a b => .bool (edge r a b)⟩
private abbrev Refs := BindingsOf (TermMatrix 2)

private def readMatrix (c : Context) (m : Model) (t : TermMatrix 2) : Matrix 2 := fun a b =>
  (t a b).eval c.decls m == some (.bool true)

-- Freeze each valuation before evaluating later-stage inputs. Without this
-- boundary the compiled model function can rebuild the list on each lookup.
@[noinline] private def snapshot {Γ : List (String × Ty)} {ks : List (Fin 2)} {r : TermMatrix 2}
    (b : Block Γ ks r) (m : Model) (v : Matrix 2) : Model × Unit :=
  let pairs := valuation b.names ks v
  (fun x => match pairs.lookup x with | some z => .bool z | none => m x, ())

private theorem snapshot_eq {Γ : List (String × Ty)} {ks : List (Fin 2)} {r : TermMatrix 2}
    (b : Block Γ ks r) (m : Model) (v : Matrix 2) : (snapshot b m v).1 = b.extend m v := rfl

-- Thread the bindings and checks of this fixture in source order. The
-- second binding and both checks resolve actual references to named outputs.
-- Even when a check returns false its defining equations must still hold.
private def regression (enabled : Bool) : Bool := Id.run do
  let m₀ : Model := fun _ => .bool enabled
  let .ok e₁ := resolveBinding ([] : Refs) first | return false
  let some a := compileBinding c₀ inputs id e₁ (indexedNames "hb") | return false
  let c₁ := c₀.push a
  let m₁ := (snapshot a m₀ (readMatrix c₀ m₀ (bindingInput inputs id e₁))).1
  let bs₁ : Refs := [(.hb, bindingOutput a)]
  let .ok e₂ := resolveBinding bs₁ second | return false
  let some b := compileBinding c₁ inputs id e₂ (indexedNames "star") | return false
  let c₂ := c₁.push b
  let m₂ := (snapshot b m₁ (readMatrix c₁ m₁ (bindingInput inputs id e₂))).1
  let bs₂ := (extra, bindingOutput b) :: bs₁
  let .ok k₁ := cycle.body.resolve bs₂ | return false
  let some x := compileCheck c₂ inputs id cycle.kind k₁ (indexedNames "acyclic") | return false
  let c₃ := c₂.push x
  let m₃ := (snapshot x m₂ (readMatrix c₂ m₂ (checkInput inputs id k₁))).1
  let .ok k₂ := nonempty.body.resolve bs₂ | return false
  let some y := compileCheck c₃ inputs id nonempty.kind k₂ (indexedNames "empty") | return false
  let c₄ := c₃.push y
  let m₄ := (snapshot y m₃ (readMatrix c₃ m₃ (checkInput inputs id k₂))).1
  let results := [checkOutput x, checkOutput y].map (·.eval c₄.decls m₄)
  let .ok expected := Cat.Cached.evalChecks (env enabled) source | return false
  return c₄.definitions.length == 40 &&
    c₄.decls.all (fun d => (m₄ d.1).hasSort d.2) &&
    c₄.definitions.all (fun t => t.eval c₄.decls m₄ == some (.bool true)) &&
    (bindingOutput a 0 0).eval c₄.decls m₄ == some (.bool enabled) &&
    (bindingOutput b 0 0).eval c₄.decls m₄ == some (.bool true) &&
    (bindingOutput b 1 1).eval c₄.decls m₄ == some (.bool enabled) &&
    results == expected.map (some ∘ Val.bool) && results == [some (.bool !enabled), some (.bool false)] &&
    (compileBinding c₁ inputs id e₂ (indexedNames "hb")).isNone

#guard regression true && regression false

-- `prepare` strips the leading identity but must retain its endpoint
-- filter. The raw PO cell is true, and no vertex belongs to R here.
#guard Id.run do
  let e : Expr (TermMatrix 2) := .simple (.seq (.identity (.base .r)) (.prim .po))
  let some b := compileBinding c₀ inputs id e (indexedNames "mask") | return false
  let m : Model := fun _ => .bool true
  let τ := b.extend m (readMatrix c₀ m (bindingInput inputs id e))
  return edge .po 0 1 && b.asserts.length == 4 &&
    b.asserts.all (fun t => t.eval b.decls τ == some (.bool true)) &&
    (bindingOutput b 0 1).eval b.decls τ == some (.bool false)

private def failsWith (bs : Refs) (b : Binding) (expected : Error) : Bool :=
  match resolveBinding bs b with | .error err => err == expected | .ok _ => false

#guard failsWith [] second (.unknownName .hb) &&
  failsWith [(.hb, fun _ _ => .bool false)] first (.duplicateBinding .hb) &&
  failsWith [(.ordinary "__bmc_hb", fun _ _ => .bool false)] {second with name := .ordinary "__bmc_hb"} .reservedName

-- Use the compiled trace to materialize a model for this concrete fixture.
-- The inputs to the reference stage valuation are read by `Term.eval`, and
-- each model extension is frozen before it is queried by subsequent blocks.
private def populate : {s : Ordinary.State 2} → {is : List Ordinary.Instruction} →
    Ordinary.Trace inputs s is → Model → Model
  | _, _, .done _, ρ => ρ
  | s, _, .step (i := i) b tail, ρ =>
    populate tail (snapshot b ρ (readMatrix s.context ρ (i.input inputs s))).1

private def passesWithGuardOff : Program :=
  { source with constraints := [cycle, ⟨.empty, none, .identity (.base .r)⟩] }

private def whole (enabled : Bool) : Bool := Id.run do
  let allocate : Ordinary.Allocator 2 := Ordinary.numbered "cat"
  let .ok c := Ordinary.compile passesWithGuardOff c₀.decls inputs allocate | return false
  let m := populate c.trace (fun _ => .bool enabled)
  let ctx := c.trace.final
  let truth := c.trace.checks.map (·.eval ctx.decls m)
  let .ok expected := Cat.Cached.evalChecks (env enabled) passesWithGuardOff | return false
  let damaged : Model := fun x => if x = allocate 0 (0, 0, 0) then .bool true else m x
  return ctx.definitions.length == 40 && m "enabled" == .bool enabled &&
    ctx.definitions.all (fun t => t.eval ctx.decls m == some (.bool true)) &&
    truth == expected.map (some ∘ Val.bool) && truth == [some (.bool !enabled), some (.bool true)] &&
    decide (c.script.Holds m) == !enabled && !decide (c.script.Holds damaged)

#guard whole false && whole true

-- A name allocator that would collide with the original input. Every
-- relevant resolver error must win, even if it occurs at a later check.
private def compileFails (p : Program) (want : Ordinary.Error) : Bool :=
  match Ordinary.compile p c₀.decls inputs (fun _ _ => "enabled") with
  | .error err => err == want
  | .ok _ => false

private def unknownCheck : Constraint := ⟨.empty, none, .ref (.ordinary "unknown in check")⟩

#guard compileFails passesWithGuardOff .freshness &&
  compileFails {source with bindings := [second, first]} (.cat (.unknownName .hb)) &&
  compileFails {source with bindings := [first, first]} (.cat (.duplicateBinding .hb)) &&
  compileFails {source with bindings := [first, {second with name := .ordinary "__bmc_hb"}]} (.cat .reservedName) &&
  compileFails {source with bindings := [], constraints := [unknownCheck]} (.cat .missingHb) &&
  compileFails {source with constraints := [cycle, unknownCheck, {unknownCheck with body := .ref (.ordinary "later")}]}
    (.cat (.unknownName (.ordinary "unknown in check")))

-- Unlike ordinary checks, a full CAT report resolves diagnostic names and
-- observes named relations even when the ordinary check verdict is false.
private def diagnosticProgram : Program :=
  { source with
    constraints := [{cycle with label := some "cycle"}]
    undefinedUnlessEmpty := ["withId"]
    outputs := [.ref extra] }

#guard Id.run do
  let η := { env true with visible := fun i => i == 1 }
  let .ok report := Cat.Cached.run η diagnosticProgram | return false
  let namedOK := match report.outputs with
    | [(.ref k, [pair])] => k == extra && pair == (1, 1)
    | _ => false
  let diagnosticError := match Cat.Cached.run η { diagnosticProgram with undefinedUnlessEmpty := ["absent"] } with
    | .error e => e == .unknownName (.ordinary "absent")
    | .ok _ => false
  return report.checks == [(some "cycle", false)] && report.ub == [("withId", [(1, 1)])] &&
    !report.raceFree && namedOK && diagnosticError

end Silmaril.Tests.Cerberus.BmcCatStaged
