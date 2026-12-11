module

import Silmaril.Logic.Lem.Library.Collections.Client.Primitives
import Silmaril.Logic.Lem.Library.Collections.Client.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Client.Defs
meta import Silmaril.Logic.Lem.Library.Collections.Unavailable.Defs

/-! Select spans of original collection declarations for kernel replay. -/

open Silmaril.Logic.Lem Elaboration Library.Collections
def roots := ["Set_helpers", "Set", "Set_extra", "Map", "Map_extra", "Relation"]
def owners := ["Basic_classes", "Maybe"] ++ roots

def requireOK {α : Type} : Check α → IO α
  | .ok x => return x
  | .error e => throw (IO.userError (reprStr e))

-- Retain the pinned type and class definitions, removing unrelated imports.
-- No value declarations, instances, theory representations or claims from
-- the dropped declarations are counted as linked.
def header (f : Surface.File) : Surface.File :=
  {f with decls := f.decls.filterMap fun d => match d.val with
    | .modules a ps =>
      let xs := ps.filter (fun p => owners.contains (dependency p))
      if xs.isEmpty then none else some {d with val := .modules a xs}
    | .classDef _ x .. => if ["Eq", "MapKeyType", "SetType"].contains x.val then some d else none
    | .types [x] =>
      if ["ordering", "maybe", "map", "rel_set", "rel_pred", "rel"].contains x.name.val then some d else none
    | _ => none}

def contexts {t reg out w v fs} : Files t reg w fs out v → List (String × Scope)
  | .nil .. => []
  | .cons x xs => (x.name, x.finalScope) :: contexts xs

-- Discover body-less specifications independently of the adapter table.
-- Check even printers of ordinary definitions, without installing those definitions.
def checkHeaders (t : Surface.Target) (fs : List Surface.File) : Check (List (String × Nat × Nat)) :=
  let hdr := fs.map header
  (Standard.linkFiles t hdr).bind fun ⟨p, d⟩ => do
    let mut sizes := []
    let mut keys := []
    for f in fs do
      let name := (moduleName f).getD ""
      unless roots.contains name do continue
      let some s := (contexts d.files).lookup name | reject default "missing scope"
      let classes := Classes.Adapter.inventory
        (p.classes.readNotes (w := d.world) d.files.extension.rules_eq) s.visible
      let activeNames := f.decls.flatMap fun x =>
        if active t x.val then (inactiveBindings x.val).getD [] else []
      let mut count := 0
      for decl in f.decls do
        let .spec x alt _ := decl.val | continue
        let k := s.key x.val
        let o := external? t k
        if activeNames.contains x.val || alt.any activeNames.contains then
          if o.isSome then reject decl.span s!"intercepted ordinary definition {k}"
        else
          let some op := o | reject decl.span s!"missing external {k}"
          let _ ← checkSource t s classes op decl
          if keys.contains k then reject decl.span s!"duplicate {k}"
          keys := k :: keys
          count := count + 1
      let mut printers := 0
      for decl in f.decls do
        let .directive (.termRep dst .function id xs rhs) := decl.val | continue
        unless dst == t do continue
        let some valDecl := f.decls.find? (fun d => match d.val with
          | .spec x alt _ => [alt.getD x.val] == components id
          | _ => false) | reject decl.span "printer without an original signature"
        let .spec x alt ty := valDecl.val | reject valDecl.span "expected a specification"
        let k := s.key x.val
        let some e := printerSlot? k | reject decl.span s!"missing printer signature {k}"
        let some pr := printer? t k | reject decl.span s!"missing printer {k}"
        unless matchesSite t s id xs rhs e pr do reject decl.span s!"incorrect printer {k}"
        let sig ← Classes.Source.signatureIn s.visible (Classes.Adapter.lookupClass s.visible classes.classes)
          (1 + (valDecl.span.stop.offset - valDecl.span.start.offset)) ty
        letI := sameProfile
        unless alt == e.ascii && decide (sig.qualified = e.profile) &&
          decide (project classes.context sig.qualified = e.selected) do
          reject decl.span s!"incorrect printer signature {k}"
        printers := printers + 1
      sizes := sizes ++ [(name, count, printers)]
    for op in catalog do
      if op.external t && !keys.contains op.slot.key then reject default s!"extra external {op.slot.key}"
    return sizes

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "pass the pinned Lem library directory")
  let sources ← owners.mapM fun name => do
    let filename := name.toLower ++ ".lem"
    return (filename, ← IO.FS.readFile (System.FilePath.mk dir / filename))
  let fs ← requireOK (parseSources sources)
  for t in [Surface.Target.hol, .isabelle] do
    let counts ← requireOK (checkHeaders t fs)
    let totals := counts.foldl (fun p (_, vals, printers) => (p.1 + vals, p.2 + printers)) (0, 0)
    unless totals == (if t == Surface.Target.hol then (55, 50) else (57, 57)) do
      throw (IO.userError s!"unexpected external signature and term printer counts {totals}")
    for name in owners do
      let some f := fs.find? (fun f => moduleName f == some name) | throw (IO.userError name)
      let ops := catalog.filter fun o => o.slot.owner == name && o.external t
      for d in f.decls do
        let hdr := (header {f with decls := [d]}).decls
        let kind := match d.val with
          | .spec x .. => (ops.find? (fun (o : Op) => o.slot.name == x.val)).map fun o =>
              if Library.Collections.Unavailable.eligible t o then "unavailable" else "call"
          | .directive (.termRep dst .function id ..) =>
            if dst == t && ops.any (fun (o : Op) => [o.slot.ascii.getD o.slot.name] == components id)
              then some "printer" else none
          | .directive (.typeRep dst id ..) =>
            if dst == t && name == "Map" && components id == ["map"] then some "header" else none
          | .backendModules .openImport ts _ =>
            if roots.contains name && selected t ts then some "header" else none
          | .modules .. => if !hdr.isEmpty then some "imports" else none
          | _ => if !hdr.isEmpty then some "header" else none
        if let some k := kind then
          let dest := if t == Surface.Target.hol then "hol" else "isabelle"
          IO.println s!"{dest} {name} {k} {d.span.start.offset} {d.span.stop.offset}"
