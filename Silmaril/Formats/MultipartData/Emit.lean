module

public meta import Lean.Elab.Command

/-! # Emitting multipart data declarations

Frontends supply closed types and values. The emitter checks declaration names as a batch
and submits declarations to Lean in the supplied order.

`chunkedList` keeps every emitted body bounded. It splits a long list into leaf definitions
`owner.group_<i>`, each holding at most `groupSize` elements and `groupWeight` weight. It
joins them with right-nested `List.append` definitions `owner.branch_<level>_<j>`, each with
at most `groupSize` constant operands. The caller's definition then refers to one constant.
Construction and kernel checking of each body are bounded. Compilation is also bounded,
because it otherwise recurses once per term in a definition.
-/

public meta section
namespace Silmaril.Formats.MultipartData.Emit

open Lean Elab Command

inductive Kind where
  | defn
  /-- A theorem whose proof the kernel checks. It is not compiled. -/
  | thm

structure Definition where
  name : Name
  type : Expr
  value : Expr
  kind : Kind := .defn

/-- Emit public declarations, with transparent definitions. The kernel checks every body. -/
def definitions (defs : Array Definition) : CommandElabM Unit := do
  let mut names : NameSet := {}
  for d in defs do
    if names.contains d.name then
      throwError "multipart data: generated declaration name `{d.name}` is repeated"
    checkNotAlreadyDeclared d.name
    checkIfShadowingStructureField d.name
    names := names.insert d.name
  liftCoreM <| withExporting <| withOptions (Elab.async.set · false) do
    for d in defs do
      match d.kind with
      | .defn =>
        addAndCompile <| .defnDecl
          { name := d.name, levelParams := [], type := d.type, value := d.value
            hints := .regular 0, safety := .safe }
      | .thm =>
        addDecl <| .thmDecl { name := d.name, levelParams := [], type := d.type, value := d.value }
      enableRealizationsForConst d.name

/-- The largest number of elements in a leaf group, and of operands in a branch. -/
def groupSize : Nat := 16

/-- The largest total element weight in a leaf group. A frontend gives each element a weight
that bounds the size of its expression. -/
def groupWeight : Nat := 256

/-- A `List.cons` chain for elements in `Type`. -/
def consList (elemType : Expr) (elems : Array Expr) : Expr :=
  elems.foldr (fun e tail => mkApp3 (mkConst ``List.cons [0]) elemType e tail)
    (mkApp (mkConst ``List.nil [0]) elemType)

/-- Split weighted elements into consecutive groups, in order. A group closes before it would
exceed `groupSize` elements or `groupWeight` weight. A heavier element forms its own group. -/
def pack (elems : Array (Expr × Nat)) : Array (Array Expr) := Id.run do
  let mut groups : Array (Array Expr) := #[]
  let mut current : Array Expr := #[]
  let mut weight := 0
  for (e, w) in elems do
    if !current.isEmpty && (current.size == groupSize || weight + w > groupWeight) then
      groups := groups.push current
      current := #[]
      weight := 0
    current := current.push e
    weight := weight + w
  return if current.isEmpty then groups else groups.push current

/-- An expression of type `List elemType` for `elems`, in order. If the elements fit one
group, it is their `consList`. Otherwise it is a constant, and the leaf groups and
branches are pushed to the state in dependency order. Names are determined by `owner`
and the positions of groups. -/
def chunkedList (owner : Name) (elemType : Expr) (elems : Array (Expr × Nat)) :
    StateM (Array Definition) Expr := do
  let groups := pack elems
  if groups.size ≤ 1 then
    return consList elemType (groups[0]?.getD #[])
  let listType := mkApp (mkConst ``List [0]) elemType
  let mut level : Array Expr := #[]
  for h : i in [0:groups.size] do
    let name := owner ++ .mkSimple s!"group_{i}"
    modify (·.push { name, type := listType, value := consList elemType groups[i] })
    level := level.push (mkConst name)
  let mut depth := 1
  while 1 < level.size do
    let mut next : Array Expr := #[]
    for j in [0:(level.size + groupSize - 1) / groupSize] do
      let parts := level.extract (j * groupSize) ((j + 1) * groupSize)
      if parts.size == 1 then
        next := next.push parts[0]!
      else
        let value := parts.pop.foldr
          (fun part tail => mkApp3 (mkConst ``List.append [0]) elemType part tail) parts.back!
        let name := owner ++ .mkSimple s!"branch_{depth}_{j}"
        modify (·.push { name, type := listType, value })
        next := next.push (mkConst name)
    level := next
    depth := depth + 1
  return level[0]!

end Silmaril.Formats.MultipartData.Emit
