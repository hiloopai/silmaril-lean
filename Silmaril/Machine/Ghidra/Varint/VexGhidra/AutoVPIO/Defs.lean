module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Step
public import Lean.Data.Json

set_option autoImplicit false

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVPIO
open Lean
local instance : ToJson UInt8 := ⟨fun b => toJson b.toNat⟩
local instance : FromJson UInt8 := ⟨fun j => do
  let n ← j.getNat?
  unless n < 256 do throw "invalid byte"
  return n.toUInt8⟩

deriving instance ToJson, FromJson for Codec.Kind, Codec.Tag, Codec.Event, Codec.Layout, Codec.State
deriving instance ToJson, FromJson for Vex.Mode, Vex.Endian, Vex.Guest
deriving instance ToJson, FromJson for Vex.Raw.Expr, Vex.Raw.Stmt, Vex.Raw.Block
deriving instance ToJson for Codec.Fault, Vex.Fault, AutoVP.PCode.Node, AutoVP.PCode.Op

structure Input where
  blocks : List Vex.Raw.Block
  mode : Vex.Mode
  layout : Codec.Layout
  guest : Vex.Guest
  state : Codec.State
  pc : Nat
  fuel : Nat
  deriving FromJson, ToJson

def result : Except Vex.Fault (Vex.Guest × Codec.State) → Json
  | .ok pair => Json.mkObj [("ok", toJson pair)]
  | .error f => Json.mkObj [("error", toJson f)]

def translate (j : Json) : Except String Json := do
  let i : Input ← fromJson? j
  unless toJson i == j do throw "noncanonical input"
  let bs := AutoVP.PCode.program i.mode i.blocks
  let source := Vex.execute i.mode i.blocks i.layout i.fuel i.pc i.guest i.state
  let target := AutoVP.PCode.execute bs i.layout i.fuel i.pc i.guest i.state
  return Json.mkObj [("blocks", toJson bs), ("source", result source), ("target", result target)]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVPIO
