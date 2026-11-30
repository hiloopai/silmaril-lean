module

public import Silmaril.Cerberus.Link.Defs
public import Silmaril.Elf.Link.Translation.Defs
public import Silmaril.X86.Linking.Defs

/-! Symbol evidence for the C17 function fragment at a static ET_REL boundary.
ELF records bindings, visibility, symbols and relocations. The typed ABI
obligation is checked on the C side. -/

@[expose] public section
namespace Silmaril.Elf.Link.C17

open Silmaril.Cerberus.Link (Definition TranslationUnit View)
open Silmaril.Formats.ELF

inductive SymbolRole where
  | localDefinition
  | globalDefinition
  | undefined
  deriving DecidableEq, Repr

namespace Symbols

def nameBytes (name : String) : NameBytes :=
  name.toUTF8.data.toList.map UInt8.toBitVec

def definitionRow (d : Definition) : NameBytes × SymbolRole :=
  match d.key with
  | .internal _ n => (nameBytes n, .localDefinition)
  | .external n => (nameBytes n, .globalDefinition)

def symbolRows (object : ObjectFile) (index : Nat) (s : ObjectSymbol) :
    Option (List (NameBytes × SymbolRole)) := do
  let indexInFile := s.raw.sectionIndex
  if s.binding == 0 && (s.kind == 3 || s.kind == 4 || (index == 0 && s.name == [])) then
    return []
  guard (s.name ≠ [])
  if indexInFile == 0 then
    guard (s.binding == 1 && (s.kind == 0 || s.kind == 2))
    guard (object.relocations.any (fun r => r.symbol == index))
    return [(s.name, .undefined)]
  let part ← object.sections[indexInFile]?
  guard (s.kind == 2 && part.header.flags == 6 && 0 < s.raw.size &&
    s.raw.value + s.raw.size ≤ part.header.size)
  return [(s.name, if s.binding == 0 then .localDefinition else .globalDefinition)]

end Symbols

/-- Exact function symbol inventory for the restricted compiler receipt.
Undefined symbols need a relocation. Null, file and section metadata are omitted. -/
def Agrees (view : View) (object : ObjectFile) : Prop :=
  let expected := view.definitions.map Symbols.definitionRow ++
    view.requirements.map (fun r => (Symbols.nameBytes r.name, SymbolRole.undefined))
  let observed : Option (List (List (NameBytes × SymbolRole))) :=
    object.symbols.zipIdx.mapM fun (s, i) => Symbols.symbolRows object i s
  Silmaril.X86.Linking.Relocation.staticObject object = true ∧
    observed.any (fun rows => decide (rows.flatten.Perm expected)) = true

instance (view : View) (object : ObjectFile) : Decidable (Agrees view object) := by
  unfold Agrees
  infer_instance

/-- A supplied compilation association with independently checked parse
and symbol evidence. -/
structure ObjectReceipt (source : TranslationUnit) where
  bytes : Bytes
  object : ObjectFile
  parsed : (bytes, object) ∈ Translation.relocatableSyntax
  agrees : Agrees source.view object

end Silmaril.Elf.Link.C17
