module

public import Silmaril.Semantics.WebTiles.Data.Defs
public import Silmaril.Formats.Dasl.Masl.Defs

/-!
# Tiles Protocol: Data Passing over DRISL payloads

An instance of the abstract data-passing model (`Silmaril.Semantics.WebTiles.Data`) whose
payloads are DRISL data trees, the representation the MASL model uses
(`Silmaril.Formats.Dasl.Masl.Value`).

The specification only says that payloads are structured-cloned; it says nothing about DASL.
Two cloning parameters are given, as context choices rather than claims about the
specification:

* `transparentClone` copies every DRISL value, as a context that carries CIDs across the
  boundary would;
* `linkFreeClone` refuses values that contain a CID link, as a context might whose CID objects
  do not survive structured cloning (it drops class prototypes). It exercises the failure path.

No CAR, CAS, RASL, FISL or STAR machinery is involved: links are opaque values here.
-/

@[expose] public section

namespace Silmaril.Formats.WebTiles.Data

open Silmaril.Formats
open Silmaril.Semantics.WebTiles.Data

/-- Payloads on both sides are DRISL data trees. -/
abbrev Payload := Silmaril.Formats.Dasl.Masl.Value

inductive CloneError where
  | link
  deriving DecidableEq, Repr

/-- Does the tree contain a CID link? -/
def hasLink : {index : JsonIx} → RawSyn String Dasl.Masl.Scalar index → Bool
  | _, .scalar (.link _) => true
  | _, .scalar (.data _) => false
  | _, .list values => hasLink values
  | _, .map entries => hasLink entries
  | _, .nil => false
  | _, .cons head tail => hasLink head || hasLink tail
  | _, .objNil => false
  | _, .objCons _ value tail => hasLink value || hasLink tail

def transparentClone (value : Payload) : Except CloneError Payload := .ok value

def linkFreeClone (value : Payload) : Except CloneError Payload :=
  if hasLink value then .error .link else .ok value

/-- A binding over DRISL payloads with the same clone in both directions. -/
def binding {Handler Store : Type} (registry : Registry Handler Store)
    (clone : Payload → Except CloneError Payload) :
    Binding Handler Payload Payload CloneError Store :=
  ⟨registry, clone, clone⟩

/-- The start-up of the source's example: import the module; if that works, add the handler
    and call `listen`. `none` is the example's `catch` branch. -/
def startup {Module Handler : Type} (acquire : Acquire Module) (handler : Handler) :
    Option (Module × List (Event Handler Payload Payload)) :=
  (acquire modulePath).map fun module => (module, [.op (.addDataHandler handler), .op .listen])

end Silmaril.Formats.WebTiles.Data
