module

import Silmaril.Formats.Dasl.MaslSchema.Thms

/-! Kernel-checked counterexamples: each side condition of `Thms` is needed. Every document is
an ordered DRISL tree; the schema verdicts use `MaslBundle.authoring` at fuel 16 on its
instance. -/

namespace Silmaril.Formats.Dasl.MaslSchema.Examples

open Silmaril.Formats Silmaril.Formats.Cbor.Drisl Silmaril.Formats.JsonSchema
open Silmaril.Formats.Dasl Silmaril.Formats.Dasl.Masl

def cid : Masl.Cid := ⟨[1, 0x55, 0x12, 2, 0xab, 0xcd], by decide⟩

def str (text : String) : Value := .scalar (.data (.string text))
def lnk : Value := .scalar (.link cid)
def num (value : UInt64) : Value := .scalar (.data (.number (.integer (.uint value))))
/-- The DRISL float `1.0` (IEEE 754 binary64 `0x3FF0000000000000`). -/
def one : Value := .scalar (.data (.number (.float ⟨0x3FF0000000000000, by decide⟩)))
def objTail : List (String × Value) → RawSyn String Masl.Scalar .obj
  | [] => .objNil
  | (key, value) :: rest => .objCons key value (objTail rest)
def arrTail : List Value → RawSyn String Masl.Scalar .arr
  | [] => .nil
  | value :: rest => .cons value (arrTail rest)
def obj (entries : List (String × Value)) : Value := .map (objTail entries)
def arr (values : List Value) : Value := .list (arrTail values)

/-- The schema layer's strict authoring verdict. -/
def schema (v : Value) : Option Bool := MaslBundle.authoring MaslBundle.bundle 16 (inst v)

def bundleOf (extra : List (String × Value)) : Value :=
  obj (extra ++ [("resources", obj [("/", obj [("src", lnk), ("content-type", str "text/html")]),
    ("/app.js", obj [("src", lnk), ("sourcemap", str "/app.js.map")]),
    ("/app.js.map", obj [("src", lnk)])])])

/-! ## Agreement -/

example : validate (bundleOf [("name", str "Tile")]) = true := by decide +kernel
example : classify (bundleOf [("name", str "Tile")]) = some .bundle := by decide +kernel
example : schema (bundleOf [("name", str "Tile")]) = some true := by decide +kernel

/-- Both reject a dangling `sourcemap`; a consumer drops it, and both layers report that. -/
def dangling : Value := obj [("resources", obj [("/", obj [("src", lnk), ("sourcemap", str "/x")])])]
example : validate dangling = false := by decide +kernel
example : schema dangling = some false := by decide +kernel
example : MaslBundle.consumerDroppedTargets (inst dangling) = [("/", "sourcemap")] := by
  decide +kernel
example : (effective? dangling).map (·.resources.map (·.headers)) = some [[]] := by
  decide +kernel

/-! ## `drislVersionInteger`: JSON Schema compares numbers by value -/

def floatVersion : Value := bundleOf [("version", one)]
/-- `drislVersionInteger` recurses by well-founded recursion, which the kernel does not unfold,
so this one is the general lemma. -/
example : MaslBundle.drislVersionInteger floatVersion = false := drislVersionInteger_float _ _
example : validate floatVersion = false := by decide +kernel
example : schema floatVersion = some true := by decide +kernel
/-- The integer `1` is accepted by both. -/
example : validate (bundleOf [("version", num 1)]) = true := by decide +kernel
example : schema (bundleOf [("version", num 1)]) = some true := by decide +kernel

/-! ## `wellFormed?`: the schema reads the first of duplicate names -/

def duplicate : Value := bundleOf [("x-app", obj [("a", num 1), ("a", num 2)])]
example : wellFormed? duplicate = false := by decide +kernel
example : validate duplicate = false := by decide +kernel
example : schema duplicate = some true := by decide +kernel

/-! ## `ManifestValid`: MASL's authoring rules do not type App Manifest members -/

def numericName : Value := bundleOf [("name", num 5)]
example : validate numericName = true := by decide +kernel
example : classify numericName = some .bundle := by decide +kernel
example : schema numericName = some false := by decide +kernel

/-- An icon with a `type` field, which MASL says "must not be used". -/
def typedIcon : Value :=
  bundleOf [("icons", arr [obj [("src", str "/"), ("type", str "image/png")]])]
example : validate typedIcon = true := by decide +kernel
example : schema typedIcon = some false := by decide +kernel

/-! ## `imagesResolve`: an icon `src` must name a resource -/

def strayIcon : Value := bundleOf [("icons", arr [obj [("src", str "/missing.png")]])]
example : validate strayIcon = true := by decide +kernel
example : JsonSchema.validate dialect MaslBundle.bundle 16 (inst strayIcon) = some true := by
  decide +kernel
example : MaslBundle.imagesResolve (inst strayIcon) = false := by decide +kernel
example : schema strayIcon = some false := by decide +kernel

/-! ## `classify`: `bundle` describes Bundle Mode only -/

def single : Value := obj [("src", lnk), ("content-type", str "application/pdf")]
example : validate single = true := by decide +kernel
example : classify single = some .single := by decide +kernel
example : schema single = some false := by decide +kernel

/-! ## Web Tiles: `tile` against `tileManifest` -/

def schemaTile (v : Value) : Option Bool := MaslBundle.authoring MaslBundle.tile 16 (inst v)

example : tileManifest (bundleOf [("name", str "Tile")]) = true := by decide +kernel
example : schemaTile (bundleOf [("name", str "Tile")]) = some true := by decide +kernel
/-- Without a `name`, neither accepts a tile. -/
example : tileManifest (bundleOf []) = false := by decide +kernel
example : schemaTile (bundleOf []) = some false := by decide +kernel
/-- Without a `/` resource, neither accepts a tile. -/
def noRoot : Value := obj [("name", str "Tile"), ("resources", obj [("/a", obj [("src", lnk)])])]
example : tileManifest noRoot = false := by decide +kernel
example : schemaTile noRoot = some false := by decide +kernel

/-! ## Consumer and context layers differ from both authoring validators

A consumer ignores a non-link top-level `src` in Bundle Mode; both authoring layers reject it. -/

def stringSrc : Value := bundleOf [("src", str "not a link")]
example : validate stringSrc = false := by decide +kernel
example : schema stringSrc = some false := by decide +kernel
example : (effective? stringSrc).map (·.mode) = some .bundle := by decide +kernel

/-- The CAR header obligations are outside `bundle`: a valid bundle need not be a CAR header. -/
example : carHeaderValid (bundleOf []) = false := by decide +kernel
example : schema (bundleOf []) = some true := by decide +kernel

end Silmaril.Formats.Dasl.MaslSchema.Examples
