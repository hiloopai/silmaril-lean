module

public import Silmaril.Formats.Dasl.Masl.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.Masl

open Silmaril.Formats
open Silmaril.Formats.Cbor.Drisl

/-! The Web Tiles boundary from https://dasl.ing/tiles.html. Tiles instantiate
generic MASL Bundle Mode with a name and a `/` resource. AT publication uses a
blob reference object in `src`, while ordinary MASL and CAR use a tag-42 CID.
This module states those boundary checks without modelling browser behaviour. -/

def hasStringMember (entries : List (String × Value)) (name : String) : Bool :=
  (member entries name).bind string? |>.isSome

def hasRootResource (resources : List Resource) : Bool :=
  resources.any (fun resource => resource.path == "/")

def tileFields (entries : List (String × Value)) : Option (List Resource) := do
  let name ← member entries "name"
  let _ ← string? name
  let resources ← member entries "resources"
  resourceEntries resources

def tileManifest (value : Value) : Bool :=
  match objectEntries value with
  | none => false
  | some entries =>
      match tileFields entries with
      | some resources => validate value && hasRootResource resources
      | none => false

def cidRef? (value : Value) : Option Cid := do
  let entries ← objectEntries value
  let reference ← member entries "ref"
  let fields ← objectEntries reference
  let link ← member fields "$link"
  link? link

def atBlob (value : Value) : Bool :=
  match objectEntries value with
  | none => false
  | some entries =>
      (string? ((member entries "$type").getD (.scalar (.data (.string ""))))) ==
        some "blob" && (cidRef? value).isSome && ((member entries "size").bind integer?).isSome

def atResourceEntry (entry : String × Value) : Bool :=
  match objectEntries entry.2 with
  | none => false
  | some fields =>
      match member fields "src" with
      | some src => atBlob src
      | none => false

def atTileManifest (value : Value) : Bool :=
  match objectEntries value with
  | none => false
  | some entries =>
      match member entries "resources" with
      | some (.map resources) =>
          hasStringMember entries "name" &&
            resources.toEntries.any (fun entry => entry.1 == "/") &&
            resources.toEntries.all (fun entry => path entry.1 && atResourceEntry entry)
      | _ => false

end Silmaril.Formats.Dasl.Masl
