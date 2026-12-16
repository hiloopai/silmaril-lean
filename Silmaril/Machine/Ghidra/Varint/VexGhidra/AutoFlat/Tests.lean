module
import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Thms
meta import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Defs

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat
open Vex AutoVP.PCode

private meta def same (x y : Except Fault (Guest × Codec.State)) : Bool :=
  match x,y with
  | .ok a,.ok b => decide (a = b)
  | .error a,.error b => decide (a = b)
  | _,_ => false

private meta def test (xs : List Op) : Bool :=
  let bs := [(0,xs),(0,[]),(1,[effect "RETURN" [dest 0]])]
  same (AutoFlat.execute (bs.map block) {} 2 0 {} {}) (AutoVP.PCode.execute bs {} 2 0 {} {})

#guard test [emit "COPY" ⟨"unique",7,8⟩ [constant 8 255],
  effect "CBRANCH" [constant 32 2,⟨"unique",7,8⟩], effect "invalid" [],
  effect "STORE" [dest 0,constant 64 16,⟨"unique",7,8⟩],
  emit "LOAD" (reg 16 64) [dest 0,constant 64 16], effect "BRANCH" [dest 1]]
#guard test [effect "BRANCH" [constant 32 0], effect "RETURN" [dest 1]]
#guard test [effect "BRANCH" [constant 32 100]]
#guard test [effect "BRANCH" [dest 0]]
#guard test [emit "unknown" (reg 16 64) [reg 999 8,reg 998 64]]
#guard test [effect "CALLOTHER" [constant 32 1,constant 64 8,constant 8 8]]
#guard test [emit "CALLOTHER" (reg 16 64)
  [constant 32 2,reg 999 1,constant 64 1234,constant 64 0,constant 64 0,dest 0]]
#guard test [emit "SUBPIECE" (reg 184 3) [constant 91 (2^90+512),constant 8 1],
  effect "RETURN" [dest 1]]

private meta def ret : Raw.Block :=
  { address := 1, types := [64,64,64,64], jumpKind := "Ijk_Ret", next := .tmp 1,
    statements := [.mark 1 1 0, .wrTmp 0 (.get 48 64), .wrTmp 1 (.load .le 64 (.tmp 0)),
      .wrTmp 2 (.op "Iop_Add64" [.tmp 0,.const 64 8]), .put 48 (.tmp 2),
      .wrTmp 3 (.op "Iop_Sub64" [.tmp 2,.const 64 128]), .abiHint (.tmp 3) 128 (.tmp 1)] }

private meta def base (m : Mode) (ss : List Raw.Stmt) : Bool :=
  let bs : List Raw.Block := [{address := 0, types := [8], statements := ss, next := .const 64 1},ret]
  same (AutoFlat.execute (roundTrip m bs) {} 2 0 {} {}) (Vex.execute m bs {} 2 0 {} {})

#guard base .withMemory [.store .le (.const 64 16) (.const 8 42),
  .wrTmp 0 (.load .le 8 (.const 64 16)), .put 16 (.op "Iop_8Uto64" [.tmp 0])]
#guard base .regOnly [.wrTmp 0 (.load .le 8 (.const 64 16))]
#guard base .regOnly [.put 16 (.ite (.const 1 0) (.const 64 17) (.const 64 23))]
#guard base .regOnly [.wrTmp 0 (.op "Iop_Shr8" [.const 8 1,.const 8 8])]
#guard base .regOnly [.exit (.const 1 1) 0 "Ijk_Boring" 184]

#print axioms program
#print axioms roundTrip_of
#print axioms roundTrip_correct

-- An ordinary stock jump outside the AutoPV image still lowers through AutoVP.
#guard
  let b : Raw.Block := { address := 0, types := [], statements := [.mark 0 2 0],
                         next := .const 64 5 }
  let bs := [b, { ret with address := 5, statements := .mark 5 1 0 :: ret.statements.drop 1 }]
  let expected : Except Fault (Guest × Codec.State) := Except.ok ({ rip := 5 }, {})
  same (Vex.execute .regOnly bs {} 2 0 {} {}) expected &&
    same (AutoVP.PCode.execute (AutoVP.PCode.program .regOnly bs) {} 2 0 {} {}) expected &&
    same (AutoFlat.execute (roundTrip .regOnly bs) {} 2 0 {} {}) expected

example (f : Frame) (v : Nat) : put f offRIP 32 v = .error (.badGuestAccess offRIP 32) := rfl
