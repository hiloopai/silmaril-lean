module

import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Thms

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
open Vex

-- 0x1000: e8fb0f0000
def direct : Vex.Raw.Block where
  address := 0x1000
  types := [64, 64, 64, 64, 64, 64]
  statements := [
    .mark 0x1000 5 0,
    .wrTmp 3 (.get 48 64),
    .wrTmp 2 (.op "Iop_Sub64" [.tmp 3, .const 64 0x8]),
    .put 48 (.tmp 2),
    .store .le (.tmp 2) (.const 64 0x1005),
    .wrTmp 4 (.op "Iop_Sub64" [.tmp 2, .const 64 0x80]),
    .abiHint (.tmp 4) 128 (.const 64 0x2000)
  ]
  next := .const 64 0x2000
  jumpKind := "Ijk_Call"
  ipOffset := 184

-- 0x2000: ffd0
def indirect : Vex.Raw.Block where
  address := 0x2000
  types := [32, 64, 64, 32, 64, 64, 64, 64, 64]
  statements := [
    .mark 0x2000 2 0,
    .wrTmp 4 (.get 16 64),
    .wrTmp 6 (.get 48 64),
    .wrTmp 5 (.op "Iop_Sub64" [.tmp 6, .const 64 0x8]),
    .put 48 (.tmp 5),
    .store .le (.tmp 5) (.const 64 0x2002),
    .wrTmp 7 (.op "Iop_Sub64" [.tmp 5, .const 64 0x80]),
    .abiHint (.tmp 7) 128 (.tmp 4)
  ]
  next := .tmp 4
  jumpKind := "Ijk_Call"
  ipOffset := 184

-- 0x3000: c3
def inner : Vex.Raw.Block where
  address := 0x3000
  types := [64, 64, 64, 64, 64]
  statements := [
    .mark 0x3000 1 0,
    .wrTmp 0 (.get 48 64),
    .wrTmp 1 (.load .le 64 (.tmp 0)),
    .wrTmp 2 (.op "Iop_Add64" [.tmp 0, .const 64 0x8]),
    .put 48 (.tmp 2),
    .wrTmp 3 (.op "Iop_Sub64" [.tmp 2, .const 64 0x80]),
    .abiHint (.tmp 3) 128 (.tmp 1)
  ]
  next := .tmp 1
  jumpKind := "Ijk_Ret"
  ipOffset := 184

-- 0x2002: c3
def outer : Vex.Raw.Block where
  address := 0x2002
  types := [64, 64, 64, 64, 64]
  statements := [
    .mark 0x2002 1 0,
    .wrTmp 0 (.get 48 64),
    .wrTmp 1 (.load .le 64 (.tmp 0)),
    .wrTmp 2 (.op "Iop_Add64" [.tmp 0, .const 64 0x8]),
    .put 48 (.tmp 2),
    .wrTmp 3 (.op "Iop_Sub64" [.tmp 2, .const 64 0x80]),
    .abiHint (.tmp 3) 128 (.tmp 1)
  ]
  next := .tmp 1
  jumpKind := "Ijk_Ret"
  ipOffset := 184

-- 0x1005: c3
def rootRet : Vex.Raw.Block where
  address := 0x1005
  types := [64, 64, 64, 64, 64]
  statements := [
    .mark 0x1005 1 0,
    .wrTmp 0 (.get 48 64),
    .wrTmp 1 (.load .le 64 (.tmp 0)),
    .wrTmp 2 (.op "Iop_Add64" [.tmp 0, .const 64 0x8]),
    .put 48 (.tmp 2),
    .wrTmp 3 (.op "Iop_Sub64" [.tmp 2, .const 64 0x80]),
    .abiHint (.tmp 3) 128 (.tmp 1)
  ]
  next := .tmp 1
  jumpKind := "Ijk_Ret"
  ipOffset := 184

-- End generated blocks.

private def blocks : List Block :=
  [⟨direct, some 0x1005⟩, ⟨indirect, some 0x2002⟩, ⟨inner, none⟩,
   ⟨outer, none⟩, ⟨rootRet, none⟩]

-- Three adjacent words in distinct permitted regions. Seed the caller's
-- return word at 32. Execution itself must supply both nested links.
private def layout : Codec.Layout := { buffer := 15, result := 24, rsp := 42 }
private def start : Machine :=
  ⟨{ rip := 0x1000, rax := 0x3000, rsp := 32 },
   { base := 16, bytes := Array.replicate 16 none ++
       #[some 99, some 0, some 0, some 0, some 0, some 0, some 0, some 0] }, [99]⟩

private def observe (s : Machine) :=
  (s.guest.rip, s.guest.rsp, s.expected,
   s.memory.events.toList.map fun e => (e.kind, e.addr, e.size, e.value))

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem accepted : ((blocks.mapM decodeRaw).map (List.map Code.last)) =
    some [.CALL 0x2000 0x1005, .CALLIND (.unique 4) 0x2002,
          .RETURN (.unique 1), .RETURN (.unique 1), .RETURN (.unique 1)] := by cbv

private theorem lifted_run : (execute layout blocks 5 start).map observe =
    .ok (99, 40, [], [(.store,24,8,0x1005), (.store,16,8,0x2002),
      (.load,16,8,0x2002), (.load,24,8,0x1005), (.load,32,8,99)]) := by cbv

#print axioms accepted
#print axioms lifted_run
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls
