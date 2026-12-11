module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! Check the original PPC event builders, Cmm flags and predicate trees on both Standard profiles. -/

open Silmaril.Logic.Lem
open Elaboration

/-- Keep original file positions for diagnostics. -/
private def slice (src : String) (parts : List (Nat × Nat)) :=
  String.intercalate "\n" ((src.splitOn "\n").zipIdx.map fun (v, i) =>
    if parts.any (fun (a, b) => a ≤ i+1 && i+1 ≤ b) then v else "")

private def ppc (root : String) : IO Sources := do
  let get (name : String) (parts : List (Nat × Nat)) := do
    let text ← IO.FS.readFile (root ++ "/examples/ppcmem-model/" ++ name)
    pure (name, slice text parts)
  let fresh ← get "machineDefFreshIds.lem" [(32,33)]
  let num ← IO.FS.readFile (root ++ "/library/num.lem")
  let (bn, bt) ← get "bitwiseCompatibility.lem" [(16,16)]
  let value ← get "machineDefValue.lem" [(34,39),(52,54)]
  let ty ← get "machineDefTypes.lem" [(31,32),(34,35),(39,60),(63,64)]
  let builders ← get "machineDefInstructionSemantics.lem" [(30,44)]
  return [builders, ty, value, fresh, (bn, "open import Num" ++ bt), ("num.lem", slice num [(164,164)])]

private def client := "
open import MachineDefFreshIds MachineDefValue MachineDefTypes MachineDefInstructionSemantics
let inspect (t : nat) (u : nat) (a : nat) (v0 : nat) (x : nat) (y : nat) =
  let address = Flexible a in
  let data = Flexible v0 in
  let w = make_write_event t u address data in
  let v = make_write_release_event u t data address in
  let b = make_barrier_event x y DMB in
  let edited = <| w with w_value = address; w_isrelease = true |> in
  let sym = fun (z : value) -> match z with | Flexible n -> n | Rigid _ -> t end in
  ([w.w_thread; w.w_ioid; w.weiid.weiid_thread; w.weiid.weiid_ioid;
  sym w.w_addr; sym w.w_value; sym w.weiid.weiid_addr; sym w.weiid.weiid_value;
  v.w_thread; v.w_ioid; v.weiid.weiid_thread; v.weiid.weiid_ioid;
  sym v.w_addr; sym v.w_value; sym v.weiid.weiid_addr; sym v.weiid.weiid_value;
  b.b_thread; b.b_ioid; b.beiid.beiid_thread; b.beiid.beiid_ioid;
  sym edited.w_value; sym edited.weiid.weiid_value],
  [w.w_isrelease; v.w_isrelease; edited.w_isrelease;
  match b.b_barrier_type with | DMB -> true | _ -> false end])"

private def exports (t : Surface.Target) (ss : Sources) : Check (List Nat × List Bool) :=
  (Standard.linkSources t ss).bind fun d => do
    let b := d.development
    let _ := b.world.types
    let ty : Core.Ty 0 := .prod (.list .nat) (.list .bool)
    let test ← b.exported ⟨⟨default, "Probe"⟩, [⟨default, "inspect"⟩]⟩
      (.arr .nat (.arr .nat (.arr .nat (.arr .nat (.arr .nat (.arr .nat ty))))))
    return test.term.value b.world.runtime Fin.elim0 (2 : Nat) (3 : Nat) (5 : Nat) (7 : Nat) (11 : Nat) (13 : Nat)

private def cmm (cpp : String) : Sources :=
  let decl := slice cpp [(249,255)] ++ "\nlet original = " ++ slice cpp [(1011,1016)]
  [("cmm.lem", decl), ("probe.lem", "
open import Cmm
let changed = <| original with rf_flag = false; sc_flag = true |>
let flags = [original.rf_flag; original.mo_flag; original.sc_flag; original.lo_flag;
             original.ao_flag; original.tot_flag; changed.rf_flag; changed.mo_flag;
             changed.sc_flag; changed.lo_flag; changed.ao_flag; changed.tot_flag]")]

/-- Keep all Cmm type declarations through named_predicate_tree, including
the abstract types and their target directives. Test both introduction and
elimination at the original complete_execution abbreviation. -/
private def tree (t : Surface.Target) (cpp : String) : Check Bool :=
  (Standard.linkSources t [("cmm.lem", slice cpp [(174,284)])]).bind fun b =>
  let intro := "open import Cmm
    let x = Leaf (fun d -> match d with (_,_,rs) -> match rs with [] -> true | _ -> false end end)"
  let use := intro ++ "
    val readTree : named_predicate_tree -> complete_execution -> bool
    let readTree tree d = match tree with Leaf p -> p d | Node _ -> false end
    val pick : complete_execution -> bool
    let pick d = readTree x d"
  (Standard.linkAfter b [("probe.lem", use)]).bind fun good => do
    let g := good.development
    let _ := g.world.types
    let path := fun m x => (⟨⟨default, m⟩, [⟨default, x⟩]⟩ : Surface.Path)
    let arg := Surface.TypeNode.app (path "Cmm" "complete_execution") []
    let ⟨.prod a (.prod w (.list r)), _⟩ ← lowerTypeIn (publicNames g.exports) [] 4 ⟨default, arg⟩
      | reject default "expected the Cmm records and a relation list"
    let test ← g.exported (path "Probe" "pick") (.arr (.prod a (.prod w (.list r))) .bool)
    let eval := test.term.value g.world.runtime Fin.elim0
    let run := fun (xs : List (Core.Val Fin.elim0 r)) =>
      (show Bool from eval ((a.denote Fin.elim0).point, (w.denote Fin.elim0).point, xs))
    let unused := [("bad.lem", intro.replace "(_,_,rs)" "(_,(_,rs))")]
    return run [] && !run [(r.denote Fin.elim0).point] && (parseSources unused).isOk &&
      match Standard.linkAfter b unused with
      | .ok _ => false
      | .error d => d.span.start.file == "bad.lem" && d.message.contains "grouping"

public def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected a pinned Lem source tree")
  let p ← ppc root
  let cpp ← IO.FS.readFile (root ++ "/examples/cpp/cmm.lem")
  for t in [Surface.Target.hol, .isabelle] do
    unless ← IO.ofExcept (tree t cpp) do
      throw (IO.userError "Cmm predicate tree did not enforce the complete_execution triple")
    let probe (extra : String) := ("probe.lem", client ++ extra) :: p
    let events ← IO.ofExcept (exports t (probe ""))
    unless events == ([2,3,2,3,5,7,5,7,3,2,3,2,7,5,7,5,11,13,11,13,5,7], [false,true,true,true]) do
      throw (IO.userError s!"wrong event fields {repr events}")
    let flags ← IO.ofExcept ((Standard.linkSources t (cmm cpp)).bind fun d => do
      let b := d.development
      let _ := b.world.types
      let f ← b.exported ⟨⟨default, "Probe"⟩, [⟨default, "flags"⟩]⟩ (.list .bool)
      return (show List Bool from f.term.value b.world.runtime Fin.elim0))
    unless flags == [true,false,false,false,false,false,false,false,true,false,false,false] do
      throw (IO.userError s!"wrong usage flags {repr flags}")
    for bad in ["(w : write) = <| w with w_value = true |>", "(b : barrier) = <| b with w_thread = b.b_thread |>",
        "(w : write) = <| w with w_isrelease = true; w_isrelease = false |>"] do
      if (Standard.linkSources t (probe ("\nlet bad " ++ bad))).isOk then
        throw (IO.userError s!"accepted invalid event update {bad}")
  IO.println "PPC and Cmm on both profiles, 38 observed fields and 3 rejected updates per profile"
  IO.println "Both profiles evaluated a Cmm leaf at two executions and rejected an unused Leaf expecting a nested pair"
