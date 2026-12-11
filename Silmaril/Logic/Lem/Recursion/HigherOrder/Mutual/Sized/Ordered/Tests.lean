module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Probe.File
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs
meta import Lean.Util.CollectAxioms

/-! # Dictionary priority and rejection of a sample-only width conversion -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Tests
open scoped Shallow
open Tick (header previous notes site sample)

private def client := lem_files% ["client.lem" =>
"open import Mutual
module M = Mutual
instance (Has bool) let keep b = b end
instance (C 2) let test xs = xs.[1] end
assert firstl : M.leftalias true false [|false;true|]
assert firstr : tickright true false [|false;true|]
assert laterl : M.leftalias false false [|false;true|]
assert laterr : tickright false false [|false;true|]
"]

private def checked := Shallow.success (Elaboration.linkAfter Tick.hooks Probe.development client.val) (by lem_rfl)

private theorem outcomes : checked.val.claims.map Elaboration.Claim.run = [false, true, true, false] := by lem_rfl

private theorem sourceOrder : (Clauses.positions Probe.bs "tickleft").map Fin.val = [0, 2] ∧
    (Clauses.positions Probe.bs "tickright").map Fin.val = [1, 3] := ⟨by lem_rfl, by lem_rfl⟩

private def fixed := lem_files% ["mutual.lem" =>
"class (Has 'a) val keep : 'a -> bool end
class (C ''n) val test : vector bool ''n -> bool end
val tickleft [`leftalias`] : forall 'a ''n. Has 'a, C ''n; ''n >= 1 => bool -> 'a -> vector bool ''n -> bool
val tickright : forall 'a ''n. C ''n, Has 'a; ''n >= 1 => bool -> 'a -> vector bool ''n -> bool
let rec tickleft true x _ : bool = keep x
and tickright true _ xs = test (xs : vector bool 1)
and tickleft _ x xs = tickright true x xs
and tickright _ x xs = tickleft true x xs
"]

private def bs := match (fixed.val[0]'(by decide)).decls[4]'(by decide) |>.val with
  | .value (.recursive _ rows) => rows
  | _ => []

private def layout : Layout header bs where
  order := ⟨by lem_rfl, fun j => (Clauses.head? _).get (by revert j; decide +kernel)⟩
  count := Probe.layout.count
  rest := Probe.layout.rest
  result := Probe.layout.result
  split := Probe.layout.split
  arity := by decide +kernel

/-- The erroneous annotation agrees at the inference sample. -/
private theorem rejects :
    (readRHS previous notes Probe.scope layout (some site) sample 1 ⟨0, by decide +kernel⟩
      [("xs", Probe.vec)] 128).toOption.isNone := by lem_rfl

/-- Exercise the alternative val reservation at a prefix where Has is
already installed, independently for a type predicate and for no predicate. -/
private def smaller := lem_files% ["smaller.lem" =>
"open import Mutual
val one : forall 'a. Has 'a => bool -> 'a -> bool
let rec one true x = keep x
and one _ x = one true x
val two : forall ''n. ''n >= 1 => bool -> vector bool ''n -> bool
let rec two false _ = true
and two _ xs = two false xs
"]

private abbrev one : Header 1 where
  name _ := "one"
  params := ⟨["a"], []⟩
  ranges := []
  dom _ := .bool
  cod _ := .arr (.param 0) .bool
  first _ := .ordinary ⟨⟨["Mutual", "Has"], [("keep", .arr (.param 0) .bool)], false⟩, 0⟩
  rest _ := []

private abbrev two : Header 1 false := .bare ⟨[], ["n"]⟩ [.le (.lit 1) (.var 0)]
  (fun _ => "two") (fun _ => .bool) (fun _ => .arr (.vector .bool (.var 0)) .bool)

private def reservation {b} (h : Header 1 b) (d : Surface.Decl) : Bool :=
  match eq : d.val with
  | .spec x ascii ty =>
    let q := h.spec 0
    let s := Probe.scope
    let pub := q.pending x.val ascii
    if no : Numeric.Class.Qualified.requested ty = false then
      match checkSpec q s.visible (Numeric.Class.Qualified.lookup s.visible notes (some site)) ty 128 with
      | .error _ => false
      | .ok sig =>
        let a := reserve Tick.cls Tick.extra.rules Tick.on q eq no sig.down
        let on := a.extension.rules_eq.trans Tick.on
        let next := Numeric.Adapter.Constrained.site Tick.ordinary Tick.mixed on
        pub.valid s && (checkSigned a.world (Tick.cls.readNotes on) (s.install pub d.val) h (some next) 0 128).isSome
    else false
  | _ => false

private theorem reserved : let ds := (smaller.val[0]'(by decide)).decls
    ds.any (reservation one) ∧ ds.any (reservation two) := ⟨by lem_rfl, by lem_rfl⟩

public def fixtures : List (String × String) :=
  [("mutual", Probe.file.source), ("client", (client.val[0]'(by decide)).source),
   ("smaller", (smaller.val[0]'(by decide)).source), ("fixed", (fixed.val[0]'(by decide)).source)]

run_cmd do
  for n in [``Clauses.Matrix.compiles, ``Header.allocation, ``Header.published_at,
      ``Specifies.admits_iff, ``pick_comp, ``Layout.original, ``Matrix.names, ``Matrix.lowers,
      ``Matrix.original_code, ``Matrix.typed, ``Matrix.eval_emitted, ``hit, ``miss, ``unfolds_iff, ``targets_iff,
      ``portable, ``source_iff, ``install, ``reserve, ``issued, ``agreement_iff, ``ofStructural, ``single_iff,
      ``Program.transfer_reference,
      ``Probe.unfolds, ``Probe.program, ``Probe.same, ``Probe.priority, ``Probe.matched, ``Probe.typed,
      ``Probe.targets, ``Probe.original, ``Probe.results, ``sourceOrder, ``outcomes, ``rejects, ``reserved] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Tests
