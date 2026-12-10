module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare
import Silmaril.Logic.Lem.Library.Scalar.Defs
import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Types
meta import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Types
meta import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare
meta import Silmaril.Logic.Lem.Library.Scalar.Defs

/-! # Selected substitution and preservation of nominal typing -/

namespace Silmaril.Logic.Lem.Directives.Linker.Carriers.Tests
open Core Elaboration

private structure Mapping where
  key : Key
  rhs : Scheme
  expanded : Scheme

private def mappings (t : Surface.Target) (src : String) : Check (List Mapping) := do
  let [f] ← parseSources [("cmm.lem", src)] | reject default "expected one file"
  match Carriers.prepare t (Library.Scalar.types .unit) f with
  | .error e => .error e
  | .ok p =>
    (linkFilesWith _ p.groups.types (p.adapter t).hooks [f]).map fun _ =>
      let r := Expansion.table p.bindings
      p.bindings.reverse.map fun b =>
        let a := Expansion.type r (.named b.head (fun _ => 0) .param)
        ⟨b.head.modulePath ++ [b.head.name], ⟨b.head.arity, b.rhs⟩, ⟨b.head.arity, a⟩⟩

private def inspect (t : Surface.Target) (src : String) : Check (List (Key × Scheme)) :=
  (mappings t src).map fun rows => rows.map fun r => (r.key, r.rhs)

/-- Cmm.lem maps cvalue to location on both targets.
Check the actual saturated types, not just the number of declarations. -/
public def checkCmm (t : Surface.Target) (block : String) : Check Bool := do
  let rows ← mappings t block
  let string : Ty 0 := .named ⟨[], "string", 0, 0⟩ Fin.elim0 Fin.elim0
  let rhs (x : String) : Ty 0 :=
    if t == .hol then .named ⟨["Cmm"], x ++ "_hol", 0, 0⟩ Fin.elim0 Fin.elim0
    else .named ⟨["Cmm"], x ++ "_ocaml", 1, 0⟩ Fin.elim0 (fun _ => string)
  let expected : List (Key × Scheme) :=
    [("tid", "tid"), ("location", "location"), ("cvalue", "location")].map
      fun (x, y) => (["Cmm", x], ⟨0, rhs y⟩)
  return (rows.map fun r => (r.key, r.rhs)) == expected && rows.all fun r => r.expanded == r.rhs

private def poly := "type abstractPair 'a 'b
  declare hol target_rep type abstractPair 'x 'y = 'y * 'x
  declare isabelle target_rep type abstractPair 'x 'y = 'x * 'y"

#guard (inspect .hol poly).toOption ==
  some [(["Cmm", "abstractPair"], ⟨2, .prod (.param 1) (.param 0)⟩)]
#guard (inspect .isabelle poly).toOption ==
  some [(["Cmm", "abstractPair"], ⟨2, .prod (.param 0) (.param 1)⟩)]
#guard (inspect .hol "module M = struct type target = | Tag type a
    declare hol target_rep type a = target end
    type b declare hol target_rep type b = M.a type wrapped = Wrap of b").isOk

private def same := "type a declare hol target_rep type a = bool
  type b declare hol target_rep type b = bool "

#guard (inspect .hol (same ++ "val ok : a -> a let ok x = x")).isOk
#guard !(inspect .hol (same ++ "val bad : a -> b let bad x = x")).isOk
#guard !(inspect .hol (same ++ "val bad : a let bad = true")).isOk
#guard !(inspect .hol "type a declare hol target_rep type a = a").isOk
#guard !(inspect .hol "type a declare hol target_rep type a = b type b").isOk
#guard !(inspect .hol "type a declare isabelle target_rep type a = bool").isOk
#guard !(inspect .hol "type a declare hol target_rep type a = `foreign`").isOk
#guard !(inspect .hol "type a 'x declare hol target_rep type a = bool").isOk
#guard !(inspect .hol "type a 'x declare hol target_rep type a 'y = 'x").isOk
#guard !(inspect .hol "type a 'x 'y declare hol target_rep type a 'z 'z = 'z").isOk
#guard !(inspect .hol "type a declare hol target_rep type a = bool
    declare hol target_rep type a = nat").isOk
#guard !(inspect .hol (same ++ "declare hol target_rep type a = nat")).isOk

end Silmaril.Logic.Lem.Directives.Linker.Carriers.Tests
