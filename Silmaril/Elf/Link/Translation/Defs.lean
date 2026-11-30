module

public import Silmaril.Elf.Link.Dyn.Loader.Defs
public import Silmaril.Elf.Parse.Defs
public import Silmaril.Formats.ELF.Link.Defs
public import Silmaril.Semantics.ModuleTranslation.Link.Defs

/-! # Interpreting the link square for ELF artifacts

The static input is an ET_REL object AST and the result is a list of relocated
sections. The dynamic input is a pair of role-annotated ELF files used in an
explicit search scope. Its result is the executable's memory image.
-/

@[expose] public section

namespace Silmaril.Elf.Link.Translation

open Silmaril.Formats.ELF (Bytes Header ObjectFile readObject)
open Silmaril.Formats.ELF.Link (Layout AbsoluteSymbols LinkedSection Relocator)
open Silmaril.Semantics.ModuleTranslation (LinkSpec)
open Silmaril.X86 (Word)
open Silmaril.X86.Link (Blob)
open Silmaril.Process (Memory)

/-- Successful parses in the supported ELF64 little-endian ET_REL profile. -/
def relocatableSyntax : SetRel Bytes ObjectFile :=
  {p | readObject p.1 = some p.2}

/-- The ELF metadata interpretation of a file's bytes. -/
def elfSyntax : SetRel Blob File :=
  {p | Parses p.1 p.2}

/-- Both the placement of sections and the external absolute definitions are
inputs to this linker. -/
structure StaticPlacement where
  layout : Layout
  absolute : AbsoluteSymbols

/-- Interpret the existing static section linker as a witnessed binary relation.
The ISA supplies header admission and the relocation patch rule. -/
def staticSections (accepts : Header → Bool) (relocate : Relocator) :
    LinkSpec StaticPlacement ObjectFile ObjectFile (List LinkedSection) :=
  fun place => {p | Silmaril.Formats.ELF.Link.link accepts relocate [p.1.1, p.1.2]
    place.layout place.absolute = some p.2}

/-- Roles in a deployment. The main executable and a shared library can both
have e_type ET_DYN. -/
inductive Role where
  | executable
  | sharedLibrary
  deriving DecidableEq, Repr

/-- A parsed file with separate evidence that it can serve the indicated role
in the client's profile. -/
structure RoleELF (admits : Role → File → Prop) (role : Role) where
  bytes : Blob
  ast : File
  parsed : Parses bytes ast
  admitted : admits role ast

/-- Annotate ELF metadata with role evidence and retain its backing bytes. -/
def roleSyntax (admits : Role → File → Prop) (role : Role) :
    SetRel File (RoleELF admits role) :=
  {p | p.1 = p.2.ast}

/-- Search order, bases, IFUNC choices and lazy-binding inputs for the existing
executable loader model. The distinguished library can appear anywhere in
the scope after the main executable. -/
structure Deployment (admits : Role → File → Prop) where
  beforeLibrary : List (RoleELF admits .sharedLibrary × Word)
  afterLibrary : List (RoleELF admits .sharedLibrary × Word)
  executableBase : Word
  libraryBase : Word
  ifunc : Word → Option Word
  lazy : Bool
  resolver : Word

/-- The existing x86-64 executable loader relation, with page-aligned bases.
The scope is supplied as a witness, including libraries besides the
distinguished input. The output describes the executable's image in memory. -/
def loadedExecutable {admits : Role → File → Prop} :
    LinkSpec (Deployment admits) (RoleELF admits .executable) (RoleELF admits .sharedLibrary) Memory :=
  fun deployment => {p |
    let scope := [(p.1.1.bytes, deployment.executableBase)] ++
      deployment.beforeLibrary.map (fun (lib, base) => (lib.bytes, base)) ++
      [(p.1.2.bytes, deployment.libraryBase)] ++
      deployment.afterLibrary.map (fun (lib, base) => (lib.bytes, base))
    Dyn.ExeLoadedP (scope.map Prod.fst) (scope.map Prod.snd)
      deployment.ifunc deployment.lazy deployment.resolver p.2}

end Silmaril.Elf.Link.Translation
