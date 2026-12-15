module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV.Defs

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoPV
open Codec

/-- Candidate reconstruction. Only 'recover' accepts an image. -/
def unpack : Body → List Op
  | .check _ (.wrTmp _ (.un op _ _ (.get a)) (.put d _ k)) => .unary op d a :: unpack k
  | .check _ (.wrTmp _ (.bin op _ (.get a) (.get b)) (.put d _ k)) =>
    .binary op d a b :: unpack k
  | .check _ (.load8 (.get a) (.put d _ k)) => .LOAD_RAM d a :: unpack k
  | .check _ (.storeLE (.get a) _ (.get x) k) => .STORE_RAM a x :: unpack k
  | .check _ (.exit (.get c) t _) => [.CBRANCH t c]
  | .jump t => [.BRANCH t]
  | .ret => linkage
  | .trap (.exit (.get c) t k) => .CBRANCH t c :: unpack k
  | .trap (.check _ (.exit _ t k)) => .BRANCH t :: unpack k
  | .trap (.wrTmp _ (.get x) k) => .RETURN x :: unpack k
  | _ => []

def recover (b : Block) : Option Instr :=
  let i := Instr.mk b.address b.length (unpack b.body)
  if compile i = b then some i else none
