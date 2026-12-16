module

import Silmaril.Dwarf.Types.Entries.Thms
meta import Silmaril.Dwarf.Types.Entries.Closure.Defs

/-! Validate a recursive C++ object starting with just its type DIE. -/

open Silmaril.Dwarf Silmaril.Dwarf.Types Silmaril.Dwarf.Types.Entries.Closure

private def load (dir : System.FilePath) : IO Info.Context := do
  let mut files := []
  for k in [Wire.Section.info, .abbrev, .str, .strOffsets] do
    let file := dir / k.name
    if ← file.pathExists then files := (k, ← IO.FS.readBinFile file) :: files
  let sections := fun k => files.lookup k
  match Info.decode .standard .little sections 0 .info with
  | .error e => throw (IO.userError (reprStr e))
  | .ok us => return ⟨{ units := us }, fun _ => sections, .little⟩

-- IDs, names, member order, qualifiers and referents come from the source
-- declarations. Sizes, alignments and offsets come from the independent probe.
private def compiler (data : List Nat) : Option Compiler := do
  let [u, au, n, an, p, ap, w, aw, l, al, h, ah, t, atw,
      v, next, other, peer, pa, pb, wa, wb] := data | none
  let field := fun name id off bytes => Member.mk (some name) id (8 * off) (8 * bytes) false
  let pair := fun size a b => Shape.record .structureType size [field "a" 1 a u, field "b" 1 b u]
  let shapes : ABI
    | 1 => some (.base .unsigned u)
    | 2 => some (.record .structureType n [
        field "value" 3 v p, field "next" 5 next l, field "other" 10 other h,
        field "peer" 11 peer t])
    | 3 => some (pair p pa pb)
    | 4 => some (pair w wa wb)
    | 5 => some (.modified .typedef (some l) 7)
    | 6 => some (.modified .const (some n) 2)
    | 7 => some (.pointer l (some 6))
    | 8 => some (.declaration .structureType)
    | 9 => some (.modified .volatile none 8)
    | 10 => some (.pointer h (some 9))
    | 11 => some (.pointer t (some 4))
    | _ => none
  let req := fun a => Entries.Layout.Requirement.mk .field .publicAccess (some a)
  let node := [(0x13, "Node")]
  let sized := fun label a fields => some (Fact.mk label (some (a, fields)))
  let facts : Nat → Option Fact
    | 1 => sized [(0x24, "unsigned int")] au []
    | 2 => sized node an [req ap, req al, req ah, req atw]
    | 3 => sized (node ++ [(0x13, "Pair")]) ap [req au, req au]
    | 4 => sized (node ++ [(0x13, "Twin")]) aw [req au, req au]
    | 5 => sized (node ++ [(0x16, "Link")]) al []
    | 6 => sized [] an []
    | 7 => sized [] al []
    | 8 => some ⟨[(0x13, "Hidden")], none⟩
    | 9 => some ⟨[], none⟩
    | 10 => sized [] ah []
    | 11 => sized [] atw []
    | _ => none
  return ⟨shapes, facts⟩

-- This is only a proposed mapping. No debug node causes a new compiler fact.
private def key (t : Table) (i : Nat) : Nat :=
  match (t.labels[i]?.bind List.getLast?).map Prod.snd with
  | some "unsigned int" => 1
  | some "Node" => 2
  | some "Pair" => 3
  | some "Twin" => 4
  | some "Link" => 5
  | some "Hidden" => 8
  | _ => match t.graph.lookup i with
    | some (.modified .const ..) => 6
    | some (.modified .volatile ..) => 9
    | some (.pointer _ (some j)) => match t.graph.lookup j with
      | some (.modified .const ..) => 7
      | some (.modified .volatile ..) => 10
      | some (.record ..) => 11
      | _ => 0
    | _ => 0

private def select (info : Info.Context) (name : String) : Except String Info.Target := do
  let c := Entries.Layout.context info #[] .low
  let [obj] := (catalogEntries info.catalog).filter fun d => d.die.tag == 0x34 &&
      (d.die.attribute 0x03).bind (c.name? d) == some name
    | throw s!"missing or ambiguous {name}"
  (typeOf info.catalog obj).mapError reprStr

private def check (info : Info.Context) (v : Nat) (ir : Compiler) : Except String Unit := do
  let root ← select info "root"
  let twin ← select info "twin"
  unless Entries.version root == v do throw "wrong edition"
  let requests := [(root, 2)]
  let tab ← (verify info requests .low key ir).mapError reprStr
  let some i := tab.id? root | throw "unbound root"
  let some n := tab.storage.sized.nodes[i]? | throw "missing storage"
  unless n.alignment == (if v == 5 then .declared 16 else .inferred 8) do
    throw "wrong alignment evidence"
  unless follow tab.graph.lookup i [1, 0, 0, 0] == some i do throw "lost qualified back edge"
  let some hidden := follow tab.graph.lookup i [2, 0, 0] | throw "lost declaration"
  unless key tab hidden == 8 && (project? tab.graph.lookup hidden []).isNone do
    throw "invented storage"
  for rs in [[(twin, 4), (root, 2)], [(root, 2), (twin, 4), (root, 2)]] do
    let all ← (verify info rs .low key ir).mapError reprStr
    unless all.targets.size == 11 && all.storage.unsized.size == 2 do throw "incorrect closure"
  let compare := fun compiler => tab.compare requests (key tab) compiler
  let redirect := fun j => if j == 11 then some (Shape.pointer 8 (some 3)) else ir.shapes j
  let .error .wrongShape := compare { ir with shapes := redirect }
    | throw "accepted wrong referent with equal layout"
  let rename := fun j => if j == 4 then ir.facts 3 else ir.facts j
  let .error .wrongFact := compare { ir with facts := rename }
    | throw "accepted wrong nominal identity"
  let missing := fun j => if j == 8 then none else ir.facts j
  let .error .missingCompiler := compare { ir with facts := missing }
    | throw "accepted missing declaration facts"
  for changed in [5, 9] do
    let invent := fun j => (ir.facts j).map fun f =>
      if j == changed then { f with requirements := some (1, []) } else f
    let .error .wrongFact := compare { ir with facts := invent }
      | throw "accepted a weakened alias or fabricated declaration alignment"
  let collapse := fun j => if key tab j == 4 then 3 else key tab j
  let .error .collapsedIdentity := tab.compare requests collapse ir
    | throw "collapsed same-layout types"

public def main (args : List String) : IO Unit := do
  let [dir, ver] := args | throw (IO.userError "expected directory and version")
  let some v := ver.toNat? | throw (IO.userError "invalid version")
  let lines ← IO.FS.lines (System.FilePath.mk dir / "abi")
  let some ir := (lines.toList.mapM String.toNat?).bind compiler
    | throw (IO.userError "invalid compiler facts")
  match check (← load dir) v ir with
  | .error msg => throw (IO.userError msg)
  | .ok () => IO.println s!"DWARF {v} verified recursive storage and rejected nominal mutations"
