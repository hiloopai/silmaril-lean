module

public import Silmaril.Prelude.Bytes.Elab.Defs
public import Silmaril.Prelude.Bytes.Literal.Window.Thms
public import Silmaril.Prelude.SliceCert.Defs
public meta import Silmaril.Prelude.Bytes.Literal.Window.Defs
public meta import Silmaril.Prelude.SliceCert.Defs
public meta import Lean.Elab.Command
meta import Lean.OriginalConstKind

namespace Silmaril.KBytes.Literal

open Lean Lean.Elab Lean.Elab.Command Lean.Elab.Term

declare_syntax_cat kbytesWindow
syntax "(" num "," num ")" : kbytesWindow

/-- Give an existing `kbytes_def` source an opaque view with named block and byte-window
equations. The view identifier is relative to the enclosing namespace. -/
syntax "kbytes_literal " ident &" of_kbytes " ident
  &" blocks " "[" num,* "]" &" windows " "[" kbytesWindow,* "]" : command

/-- Obtain the registered proof of a block selection. -/
syntax "byte_cert% " ident &" block " num : term

/-- Obtain the registered proof of a byte window selection. -/
syntax "byte_cert% " ident &" window " num &" to " num : term

private meta inductive Selection where
  | block (index : Nat)
  | window (start stop : Nat)

/-- Checked byte selection over dense KBytes literals. -/
public meta def certProfile : SliceCert.Profile := ⟨`Silmaril.KBytes.Literal.checked, 1⟩

public meta def byteAddressSpace : Name := `Silmaril.KBytes.Literal.logicalBytes

private meta def Selection.path : Selection → SliceCert.Path
  | .block index => ⟨``block?, #[mkNatLit index]⟩
  | .window start stop => ⟨``window?, #[mkNatLit start, mkNatLit stop]⟩

private meta def Selection.bounds (width size : Nat) : Selection → Nat × Nat
  | .block index => (index * width, min (index * width + width) size)
  | .window start stop => (start, stop)

private meta def Selection.suffix : Selection → String
  | .block index => s!"_{index}"
  | .window start stop => s!"_{start}_to_{stop}"

private meta def Selection.get (source : Literal) : Selection → Option KBytes
  | .block index => source.block? index
  | .window start stop => source.window? start stop

private meta structure Source where
  name : Name
  width : Nat
  size : Nat
  chunks : Array Nat

private meta def readSource (id : Ident) : CoreM Source := do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let expected := m!"kbytes_literal: `{name}` must be a kbytes_def source with an eq_ofChunks theorem"
  let env ← getEnv
  let eqName := name ++ `eq_ofChunks
  let some info := env.find? eqName
    | throwErrorAt id expected
  unless wasOriginallyTheorem env eqName do throwErrorAt id expected
  let some (_, lhs, rhs) := info.type.eq?
    | throwErrorAt id expected
  let some (width, size, chunks) := rhs.app3? ``KBytes.ofChunks
    | throwErrorAt id expected
  unless lhs.isConstOf name && chunks.isConstOf (name ++ `chunks) do
    throwErrorAt id expected
  let (some width, some size) := (width.rawNatLit? <|> width.nat?, size.rawNatLit? <|> size.nat?)
    | throwErrorAt id expected
  let chunksDef ← getConstInfoDefn (name ++ `chunks)
  let some chunks := KBytes.Elab.natLits? chunksDef.value
    | throwErrorAt id "kbytes_literal: `{name}.chunks` must contain natural-number literals"
  return ⟨name, width, size, chunks⟩

private meta def certTerm (root : Syntax) (selection : Selection) : TermElabM Expr := do
  let rootName ← realizeGlobalConstNoOverloadWithInfo root
  SliceCert.lookupProof ⟨rootName, certProfile, selection.path, .segment⟩

elab_rules : term
  | `(byte_cert% $root block $index) => certTerm root (.block index.getNat)
  | `(byte_cert% $root window $start to $stop) => certTerm root (.window start.getNat stop.getNat)

private meta def natTerm (n : Nat) : TSyntax `term := ⟨Syntax.mkNumLit (toString n)⟩

private meta def treeTerm : KBytes → CommandElabM (TSyntax `term)
  | .leaf n val => `(KBytes.leaf $(natTerm n) $(natTerm val))
  | .node n left right => do
    `(KBytes.node $(natTerm n) $(← treeTerm left) $(← treeTerm right))

private meta def leProof (a b : Nat) : Expr :=
  let checked := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit a) (mkNatLit b) checked

private meta def selectionProof (root : Name) (size : Nat) (result rhs : Expr) :
    Selection → MetaM Expr
  | .block _ => Meta.mkEqRefl rhs
  | .window start stop => do
    let order := leProof start stop
    let fits := leProof (start + (stop - start)) size
    return mkAppN (mkConst ``window?_of_slice) #[mkConst root, mkNatLit start, mkNatLit stop,
      mkNatLit size, result, mkConst (root ++ `len_eq), order, fits, ← Meta.mkEqRefl result]

private meta def emitSelection (root : Name) (width size : Nat) (selection : Selection) (name : Name)
    (value : KBytes) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  elabCommand (← `(@[expose] public def $(mkIdent name) : KBytes := $(← treeTerm value)))
  unless ← MonadLog.hasErrors do
    let key : SliceCert.LookupKey := ⟨root, certProfile, selection.path, .segment⟩
    let valueName := ns ++ name
    let theoremName := ns ++ name.appendAfter "_eq"
    let boundsName := ns ++ name.appendAfter "_bounds"
    let (type, proof, rhs) ← liftTermElabM do
      let result := Lean.mkConst valueName
      let rhs ← Meta.mkAppM ``Option.some #[result]
      return (← Meta.mkEq key.lhs rhs, ← selectionProof root size result rhs selection, rhs)
    let (start, stop) := selection.bounds width size
    let extent := mkApp (mkConst ``logicalLen) (mkConst root)
    let boundsType := mkApp3 (mkConst ``SliceCert.BoundsHold) (mkNatLit start) (mkNatLit stop) extent
    let boundsProof := mkAppN (mkConst ``SliceCert.bounds_of_extent_eq) #[mkNatLit start,
      mkNatLit stop, extent, mkNatLit size, mkConst (root ++ `len_eq), leProof start stop, leProof stop size]
    -- Check conversion in the kernel, synchronously, before the index can contain the equation.
    liftCoreM do
      KBytes.Elab.addThm theoremName type proof
      KBytes.Elab.addThm boundsName boundsType boundsProof
      SliceCert.registerLookup key rhs theoremName
      SliceCert.registerNamed ⟨root, selection.path, byteAddressSpace⟩
        ⟨valueName, rhs, theoremName, ⟨start, stop, ``logicalLen, boundsName⟩⟩

private meta def emit (id : Ident) (sourceId : Ident)
    (selections : Array Selection) : CommandElabM Unit := do
  let .str .anonymous base := id.getId
    | throwErrorAt id "kbytes_literal requires a simple identifier in the current namespace"
  let ⟨sourceName, width, size, chunks⟩ ← liftCoreM <| readSource sourceId
  unless width > 0 do throwErrorAt sourceId "kbytes_literal: block size must be positive"
  unless chunks.size == (size + width - 1) / width do
    throwErrorAt id "kbytes_literal: wrong chunk count for {size} bytes with block size {width}"
  -- The landed constructor has 64 binary levels before its chain fallback.
  unless chunks.size ≤ 2 ^ 64 do throwErrorAt id "kbytes_literal: too many blocks for the balanced tree"
  for (val, i) in chunks.toList.zipIdx do
    let logicalWidth := min width (size - i * width)
    unless val == 0 || val.log2 / 8 < logicalWidth do
      throwErrorAt id "kbytes_literal: chunk {i} exceeds its {logicalWidth} logical bytes"
  -- Compute the selected values in elaboration. The emitted view points to the landed source.
  let tree := KBytes.ofChunks width size chunks.toList
  let some source := ofKBytes? tree width
    | throwErrorAt id "kbytes_literal: malformed KBytes tree"
  unless tree.len == size do throwErrorAt id "kbytes_literal: incorrect tree length"
  let ns ← getCurrNamespace
  let root := ns ++ id.getId
  let mut names := #[id.getId, id.getId ++ `len_eq]
  let mut parts := #[]
  for selection in selections do
    let name := Name.mkSimple (base ++ selection.suffix)
    let some value := selection.get source
      | throwErrorAt id "kbytes_literal: selection `{ns ++ name}` is outside the logical bounds"
    names := names.push name |>.push (name.appendAfter "_eq") |>.push (name.appendAfter "_bounds")
    parts := parts.push (selection, name, value)
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  for name in names do
    let qualified := ns ++ name
    if seen.contains qualified || env.contains qualified || env.contains (mkPrivateName env qualified) then
      throwErrorAt id "kbytes_literal: declaration name collision `{qualified}`"
    seen := seen.insert qualified
  try
    elabCommand (← `(public noncomputable def $id : Literal :=
      ⟨$(mkCIdent sourceName), $(natTerm width), by decide, $(mkCIdent (sourceName ++ `wf_true))⟩))
    unless ← MonadLog.hasErrors do
      let bytes := mkApp (mkConst ``Literal.bytes) (mkConst root)
      let len := mkApp (mkConst ``KBytes.len) bytes
      liftCoreM <| KBytes.Elab.addThm (root ++ `len_eq)
        (KBytes.Elab.eqExpr (mkConst ``Nat) len (mkNatLit size)) (mkConst (sourceName ++ `len_eq))
      for (selection, name, value) in parts do
        if ← MonadLog.hasErrors then break
        emitSelection root width size selection name value
    if ← MonadLog.hasErrors then setEnv env
  catch ex =>
    setEnv env
    throw ex

elab_rules : command
  | `(kbytes_literal $id of_kbytes $source
        blocks [$blocks,*] windows [$windows,*]) => do
    let ranges ← windows.getElems.mapM fun stx => match stx with
      | `(kbytesWindow| ($start, $stop)) => pure (Selection.window start.getNat stop.getNat)
      | _ => throwUnsupportedSyntax
    let selections := blocks.getElems.map (fun n => Selection.block n.getNat) ++ ranges
    emit id source selections

end Silmaril.KBytes.Literal
