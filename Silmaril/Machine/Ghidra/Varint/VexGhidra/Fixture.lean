module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex

/-! # Pinned LibVEX IRSB fixtures lifted from identical SQLite varint bytes

Generated verbatim by `tools/ghidra-varint/vex-ghidra/export_vex.py` using
`pyvex==9.2.179` / `archinfo==9.2.179` (`ArchAMD64()`, `opt_level=1`,
`strict_block_end=True`) directly from:
- `tools/ghidra-varint/length.hex` (33 bytes, SHA-256 `dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d`)
- `tools/ghidra-varint/codec/codec.hex` (784 bytes, SHA-256 `160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81`)
-/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture

def lengthBytesSha256 : String := "dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d"
def codecBytesSha256 : String := "160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81"

def lengthBlock0 : Vex.Raw.Block where
  address := 0x0
  types := [64, 64, 64, 64, 64, 8, 1, 64, 8, 8, 64, 64, 64, 64, 64, 64, 64, 1, 64, 64, 64, 64, 64, 64]
  statements := [
    .mark 0x0 4 0,
    .wrTmp 0 (.get 72 64),
    .wrTmp 3 (.op "Iop_Shr64" [.tmp 0, .const 8 0x7]),
    .wrTmp 7 (.op "Iop_Shr64" [.tmp 0, .const 8 0x6]),
    .put 144 (.const 64 0x24),
    .put 152 (.tmp 3),
    .put 160 (.tmp 7),
    .put 72 (.tmp 3),
    .mark 0x4 5 0,
    .put 16 (.const 64 0x1),
    .put 184 (.const 64 0x9),
    .mark 0x9 2 0,
    .wrTmp 21 (.get 168 64),
    .wrTmp 22 (.ccall "amd64g_calculate_condition" 64 [.const 64 0x4, .const 64 0x24, .tmp 3, .tmp 7, .tmp 21]),
    .wrTmp 17 (.op "Iop_64to1" [.tmp 22]),
    .exit (.tmp 17) 0x20 "Ijk_Boring" 184
  ]
  next := .const 64 0xb
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def lengthBlock11 : Vex.Raw.Block where
  address := 0xb
  types := [64, 32, 32, 32, 64, 64, 64, 64, 64, 8, 1, 64, 64, 64, 64, 64, 32, 64, 64, 64, 64, 64, 8, 8, 64, 64, 64, 64, 64, 64, 1, 64, 64, 64, 64, 64, 64]
  statements := [
    .mark 0xb 5 0,
    .wrTmp 14 (.get 16 64),
    .mark 0x10 3 0,
    .wrTmp 16 (.op "Iop_64to32" [.tmp 14]),
    .wrTmp 1 (.op "Iop_Add32" [.tmp 16, .const 32 0x1]),
    .wrTmp 20 (.op "Iop_32Uto64" [.tmp 1]),
    .put 16 (.tmp 20),
    .mark 0x13 4 0,
    .wrTmp 4 (.get 72 64),
    .wrTmp 7 (.op "Iop_Shr64" [.tmp 4, .const 8 0x7]),
    .wrTmp 21 (.op "Iop_Shr64" [.tmp 4, .const 8 0x6]),
    .put 144 (.const 64 0x24),
    .put 152 (.tmp 7),
    .put 160 (.tmp 21),
    .put 72 (.tmp 7),
    .put 184 (.const 64 0x17),
    .mark 0x17 2 0,
    .wrTmp 34 (.get 168 64),
    .wrTmp 35 (.ccall "amd64g_calculate_condition" 64 [.const 64 0x4, .const 64 0x24, .tmp 7, .tmp 21, .tmp 34]),
    .wrTmp 30 (.op "Iop_64to1" [.tmp 35]),
    .exit (.tmp 30) 0x19 "Ijk_Boring" 184
  ]
  next := .const 64 0x10
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def lengthBlock16 : Vex.Raw.Block where
  address := 0x10
  types := [32, 32, 32, 64, 64, 64, 64, 64, 8, 1, 32, 64, 64, 64, 64, 64, 8, 8, 64, 64, 64, 64, 64, 64, 1, 64, 64, 64, 64, 64, 64]
  statements := [
    .mark 0x10 3 0,
    .wrTmp 11 (.get 16 64),
    .wrTmp 10 (.op "Iop_64to32" [.tmp 11]),
    .wrTmp 0 (.op "Iop_Add32" [.tmp 10, .const 32 0x1]),
    .wrTmp 14 (.op "Iop_32Uto64" [.tmp 0]),
    .put 16 (.tmp 14),
    .mark 0x13 4 0,
    .wrTmp 3 (.get 72 64),
    .wrTmp 6 (.op "Iop_Shr64" [.tmp 3, .const 8 0x7]),
    .wrTmp 15 (.op "Iop_Shr64" [.tmp 3, .const 8 0x6]),
    .put 144 (.const 64 0x24),
    .put 152 (.tmp 6),
    .put 160 (.tmp 15),
    .put 72 (.tmp 6),
    .put 184 (.const 64 0x17),
    .mark 0x17 2 0,
    .wrTmp 28 (.get 168 64),
    .wrTmp 29 (.ccall "amd64g_calculate_condition" 64 [.const 64 0x4, .const 64 0x24, .tmp 6, .tmp 15, .tmp 28]),
    .wrTmp 24 (.op "Iop_64to1" [.tmp 29]),
    .exit (.tmp 24) 0x19 "Ijk_Boring" 184
  ]
  next := .const 64 0x10
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def lengthBlock25 : Vex.Raw.Block where
  address := 0x19
  types := [64, 64, 64, 64, 64]
  statements := [
    .mark 0x19 1 0,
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

def lengthBlock32 : Vex.Raw.Block where
  address := 0x20
  types := [64, 64, 64, 64, 64]
  statements := [
    .mark 0x20 1 0,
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

def vexLengthBlocks : List Vex.Raw.Block := [lengthBlock0, lengthBlock11, lengthBlock16, lengthBlock25, lengthBlock32]

def lengthBlock0Opt0 : Vex.Raw.Block where
  address := 0x0
  types := [64, 64, 64, 64, 64, 8, 1, 64, 8, 8, 64, 64, 64, 64, 64, 64, 64, 1, 64, 64, 64, 64, 64, 64]
  statements := [
    .mark 0x0 4 0,
    .wrTmp 0 (.get 72 64),
    .wrTmp 5 (.op "Iop_And8" [.const 8 0x7, .const 8 0x3f]),
    .wrTmp 2 (.tmp 0),
    .wrTmp 3 (.op "Iop_Shr64" [.tmp 2, .tmp 5]),
    .wrTmp 9 (.op "Iop_Sub8" [.tmp 5, .const 8 0x1]),
    .wrTmp 8 (.op "Iop_And8" [.tmp 9, .const 8 0x3f]),
    .wrTmp 7 (.op "Iop_Shr64" [.tmp 2, .tmp 8]),
    .wrTmp 4 (.tmp 7),
    .wrTmp 6 (.op "Iop_CmpNE8" [.tmp 5, .const 8 0x0]),
    .wrTmp 11 (.get 144 64),
    .wrTmp 10 (.ite (.tmp 6) (.const 64 0x24) (.tmp 11)),
    .put 144 (.tmp 10),
    .wrTmp 13 (.get 152 64),
    .wrTmp 12 (.ite (.tmp 6) (.tmp 3) (.tmp 13)),
    .put 152 (.tmp 12),
    .wrTmp 15 (.get 160 64),
    .wrTmp 14 (.ite (.tmp 6) (.tmp 4) (.tmp 15)),
    .put 160 (.tmp 14),
    .wrTmp 1 (.tmp 3),
    .put 72 (.tmp 1),
    .put 184 (.const 64 0x4),
    .mark 0x4 5 0,
    .wrTmp 16 (.op "Iop_32Uto64" [.const 32 0x1]),
    .put 16 (.tmp 16),
    .put 184 (.const 64 0x9),
    .mark 0x9 2 0,
    .wrTmp 18 (.get 144 64),
    .wrTmp 19 (.get 152 64),
    .wrTmp 20 (.get 160 64),
    .wrTmp 21 (.get 168 64),
    .wrTmp 22 (.ccall "amd64g_calculate_condition" 64 [.const 64 0x4, .tmp 18, .tmp 19, .tmp 20, .tmp 21]),
    .wrTmp 17 (.op "Iop_64to1" [.tmp 22]),
    .exit (.tmp 17) 0x20 "Ijk_Boring" 184,
    .put 184 (.const 64 0xb),
    .wrTmp 23 (.get 184 64)
  ]
  next := .tmp 23
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def codecBlock192 : Vex.Raw.Block where
  address := 0xc0
  types := [64, 64, 64, 1, 64, 64, 64, 64, 64, 64, 64, 1, 1]
  statements := [
    .mark 0xc0 4 0,
    .wrTmp 2 (.get 64 64),
    .put 144 (.const 64 0x8),
    .put 152 (.tmp 2),
    .put 160 (.const 64 0x7f),
    .put 184 (.const 64 0xc4),
    .mark 0xc4 2 0,
    .wrTmp 11 (.op "Iop_CmpLE64U" [.tmp 2, .const 64 0x7f]),
    .wrTmp 10 (.op "Iop_1Uto64" [.tmp 11]),
    .wrTmp 8 (.tmp 10),
    .wrTmp 12 (.op "Iop_64to1" [.tmp 8]),
    .wrTmp 3 (.tmp 12),
    .exit (.tmp 3) 0xf8 "Ijk_Boring" 184
  ]
  next := .const 64 0xc6
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def codecBlock198 : Vex.Raw.Block where
  address := 0xc6
  types := [64, 64, 64, 1, 64, 64, 64, 64, 64, 64, 64, 1, 1]
  statements := [
    .mark 0xc6 7 0,
    .wrTmp 2 (.get 64 64),
    .put 144 (.const 64 0x8),
    .put 152 (.tmp 2),
    .put 160 (.const 64 0x3fff),
    .put 184 (.const 64 0xcd),
    .mark 0xcd 2 0,
    .wrTmp 11 (.op "Iop_CmpLE64U" [.tmp 2, .const 64 0x3fff]),
    .wrTmp 10 (.op "Iop_1Uto64" [.tmp 11]),
    .wrTmp 8 (.tmp 10),
    .wrTmp 12 (.op "Iop_64to1" [.tmp 8]),
    .wrTmp 3 (.tmp 12),
    .exit (.tmp 3) 0xd8 "Ijk_Boring" 184
  ]
  next := .const 64 0xcf
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def codecBlock207 : Vex.Raw.Block where
  address := 0xcf
  types := [64]
  statements := [
    .mark 0xcf 5 0
  ]
  next := .const 64 0x0
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def codecBlock216 : Vex.Raw.Block where
  address := 0xd8
  types := [32, 32, 32, 64, 64, 64, 64, 64, 8, 1, 64, 32, 32, 32, 64, 64, 64, 64, 64, 32, 64, 64, 64, 64, 8, 8, 64, 64, 64, 64, 64, 64, 64, 64, 8, 32, 64, 64, 64, 8, 64, 64, 64]
  statements := [
    .mark 0xd8 3 0,
    .wrTmp 18 (.get 64 64),
    .mark 0xdb 3 0,
    .wrTmp 19 (.op "Iop_64to32" [.tmp 18]),
    .wrTmp 0 (.op "Iop_And32" [.tmp 19, .const 32 0x7f]),
    .wrTmp 22 (.op "Iop_32Uto64" [.tmp 0]),
    .put 64 (.tmp 22),
    .mark 0xde 4 0,
    .wrTmp 6 (.op "Iop_Shr64" [.tmp 18, .const 8 0x7]),
    .put 184 (.const 64 0xe2),
    .mark 0xe2 4 0,
    .wrTmp 33 (.get 72 64),
    .wrTmp 32 (.op "Iop_Add64" [.tmp 33, .const 64 0x1]),
    .wrTmp 34 (.get 64 8),
    .store .le (.tmp 32) (.tmp 34),
    .mark 0xe6 3 0,
    .wrTmp 35 (.op "Iop_64to32" [.tmp 6]),
    .wrTmp 11 (.op "Iop_Or32" [.tmp 35, .const 32 0xffffff80]),
    .put 144 (.const 64 0x13),
    .wrTmp 37 (.op "Iop_32Uto64" [.tmp 11]),
    .put 152 (.tmp 37),
    .put 160 (.const 64 0x0),
    .wrTmp 38 (.op "Iop_32Uto64" [.tmp 11]),
    .put 16 (.tmp 38),
    .put 184 (.const 64 0xe9),
    .mark 0xe9 2 0,
    .wrTmp 39 (.get 16 8),
    .store .le (.tmp 33) (.tmp 39),
    .mark 0xeb 5 0,
    .put 16 (.const 64 0x2),
    .put 184 (.const 64 0xf0),
    .mark 0xf0 1 0,
    .wrTmp 15 (.get 48 64),
    .wrTmp 16 (.load .le 64 (.tmp 15)),
    .wrTmp 17 (.op "Iop_Add64" [.tmp 15, .const 64 0x8]),
    .put 48 (.tmp 17),
    .wrTmp 41 (.op "Iop_Sub64" [.tmp 17, .const 64 0x80]),
    .abiHint (.tmp 41) 128 (.tmp 16)
  ]
  next := .tmp 16
  jumpKind := "Ijk_Ret"
  ipOffset := 184

def codecBlock248 : Vex.Raw.Block where
  address := 0xf8
  types := [64, 64, 64, 64, 8, 64, 64, 64]
  statements := [
    .mark 0xf8 3 0,
    .wrTmp 0 (.get 72 64),
    .wrTmp 4 (.get 64 8),
    .store .le (.tmp 0) (.tmp 4),
    .mark 0xfb 5 0,
    .put 16 (.const 64 0x1),
    .put 184 (.const 64 0x100),
    .mark 0x100 1 0,
    .wrTmp 1 (.get 48 64),
    .wrTmp 2 (.load .le 64 (.tmp 1)),
    .wrTmp 3 (.op "Iop_Add64" [.tmp 1, .const 64 0x8]),
    .put 48 (.tmp 3),
    .wrTmp 6 (.op "Iop_Sub64" [.tmp 3, .const 64 0x80]),
    .abiHint (.tmp 6) 128 (.tmp 2)
  ]
  next := .tmp 2
  jumpKind := "Ijk_Ret"
  ipOffset := 184

def codecBlock272 : Vex.Raw.Block where
  address := 0x110
  types := [64, 8, 8, 8, 64, 8, 64, 64, 64, 1, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 1]
  statements := [
    .mark 0x110 4 0,
    .wrTmp 0 (.get 72 64),
    .wrTmp 5 (.load .le 8 (.tmp 0)),
    .wrTmp 16 (.op "Iop_8Sto64" [.tmp 5]),
    .wrTmp 4 (.tmp 16),
    .put 16 (.tmp 4),
    .mark 0x114 3 0,
    .wrTmp 6 (.get 64 64),
    .put 24 (.tmp 6),
    .mark 0x117 5 0,
    .put 32 (.const 64 0x1),
    .mark 0x11c 2 0,
    .wrTmp 3 (.get 16 8),
    .put 144 (.const 64 0x11),
    .wrTmp 17 (.op "Iop_8Uto64" [.tmp 3]),
    .wrTmp 8 (.tmp 17),
    .put 152 (.tmp 8),
    .put 160 (.const 64 0x0),
    .put 184 (.const 64 0x11e),
    .mark 0x11e 6 0,
    .wrTmp 19 (.op "Iop_Shr64" [.tmp 8, .const 8 0x7]),
    .wrTmp 18 (.op "Iop_And64" [.tmp 19, .const 64 0x1]),
    .wrTmp 14 (.tmp 18),
    .wrTmp 20 (.op "Iop_64to1" [.tmp 14]),
    .wrTmp 9 (.tmp 20),
    .exit (.tmp 9) 0x124 "Ijk_Boring" 184
  ]
  next := .const 64 0x21f
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def codecBlock292 : Vex.Raw.Block where
  address := 0x124
  types := [64, 8, 8, 8, 64, 64, 64, 32, 8, 64, 32, 8, 64, 1, 64, 64, 64, 64, 64, 64, 32, 64, 32, 64, 64, 64, 64, 1]
  statements := [
    .mark 0x124 4 0,
    .wrTmp 5 (.get 72 64),
    .wrTmp 4 (.op "Iop_Add64" [.tmp 5, .const 64 0x1]),
    .wrTmp 8 (.load .le 8 (.tmp 4)),
    .wrTmp 20 (.op "Iop_8Sto32" [.tmp 8]),
    .wrTmp 7 (.tmp 20),
    .wrTmp 21 (.op "Iop_32Uto64" [.tmp 7]),
    .wrTmp 6 (.tmp 21),
    .put 32 (.tmp 6),
    .mark 0x128 3 0,
    .wrTmp 11 (.get 16 8),
    .wrTmp 22 (.op "Iop_8Uto32" [.tmp 11]),
    .wrTmp 10 (.tmp 22),
    .wrTmp 23 (.op "Iop_32Uto64" [.tmp 10]),
    .wrTmp 9 (.tmp 23),
    .put 16 (.tmp 9),
    .mark 0x12b 2 0,
    .wrTmp 3 (.get 32 8),
    .put 144 (.const 64 0x11),
    .wrTmp 24 (.op "Iop_8Uto64" [.tmp 3]),
    .wrTmp 12 (.tmp 24),
    .put 152 (.tmp 12),
    .put 160 (.const 64 0x0),
    .put 184 (.const 64 0x12d),
    .mark 0x12d 6 0,
    .wrTmp 26 (.op "Iop_Shr64" [.tmp 12, .const 8 0x7]),
    .wrTmp 25 (.op "Iop_And64" [.tmp 26, .const 64 0x1]),
    .wrTmp 18 (.tmp 25),
    .wrTmp 27 (.op "Iop_64to1" [.tmp 18]),
    .wrTmp 13 (.tmp 27),
    .exit (.tmp 13) 0x133 "Ijk_Boring" 184
  ]
  next := .const 64 0x228
  jumpKind := "Ijk_Boring"
  ipOffset := 184

def codecBlock543 : Vex.Raw.Block where
  address := 0x21f
  types := [64, 64, 64, 64, 64, 64, 32, 64, 64, 64]
  statements := [
    .mark 0x21f 3 0,
    .wrTmp 0 (.get 24 64),
    .wrTmp 4 (.get 16 64),
    .store .le (.tmp 0) (.tmp 4),
    .mark 0x222 2 0,
    .wrTmp 7 (.get 32 64),
    .wrTmp 6 (.op "Iop_64to32" [.tmp 7]),
    .wrTmp 5 (.op "Iop_32Uto64" [.tmp 6]),
    .put 16 (.tmp 5),
    .put 184 (.const 64 0x224),
    .mark 0x224 1 0,
    .wrTmp 1 (.get 48 64),
    .wrTmp 2 (.load .le 64 (.tmp 1)),
    .wrTmp 3 (.op "Iop_Add64" [.tmp 1, .const 64 0x8]),
    .put 48 (.tmp 3),
    .wrTmp 8 (.op "Iop_Sub64" [.tmp 3, .const 64 0x80]),
    .abiHint (.tmp 8) 128 (.tmp 2)
  ]
  next := .tmp 2
  jumpKind := "Ijk_Ret"
  ipOffset := 184

def codecBlock552 : Vex.Raw.Block where
  address := 0x228
  types := [32, 32, 64, 64, 64, 8, 1, 32, 32, 32, 32, 32, 32, 64, 64, 64, 64, 32, 64, 64, 64, 8, 8, 64, 64, 64, 64, 64, 64, 32, 64, 32, 64, 64, 64, 32, 64, 32, 64, 64, 64, 64, 64, 64, 32, 64, 64, 64]
  statements := [
    .mark 0x228 3 0,
    .wrTmp 18 (.get 16 64),
    .wrTmp 17 (.op "Iop_64to32" [.tmp 18]),
    .wrTmp 19 (.op "Iop_32Uto64" [.tmp 17]),
    .wrTmp 3 (.op "Iop_Shl64" [.tmp 19, .const 8 0x7]),
    .wrTmp 29 (.op "Iop_64to32" [.tmp 3]),
    .wrTmp 30 (.op "Iop_32Uto64" [.tmp 29]),
    .mark 0x22b 5 0,
    .wrTmp 31 (.op "Iop_64to32" [.tmp 30]),
    .wrTmp 9 (.op "Iop_And32" [.tmp 31, .const 32 0x3f80]),
    .wrTmp 34 (.op "Iop_32Uto64" [.tmp 9]),
    .mark 0x230 2 0,
    .wrTmp 35 (.op "Iop_64to32" [.tmp 34]),
    .wrTmp 38 (.get 32 64),
    .wrTmp 37 (.op "Iop_64to32" [.tmp 38]),
    .wrTmp 10 (.op "Iop_Or32" [.tmp 35, .tmp 37]),
    .put 144 (.const 64 0x13),
    .wrTmp 39 (.op "Iop_32Uto64" [.tmp 10]),
    .put 152 (.tmp 39),
    .put 160 (.const 64 0x0),
    .wrTmp 40 (.op "Iop_32Uto64" [.tmp 10]),
    .mark 0x232 5 0,
    .put 32 (.const 64 0x2),
    .put 184 (.const 64 0x237),
    .mark 0x237 3 0,
    .wrTmp 13 (.get 24 64),
    .store .le (.tmp 13) (.tmp 40),
    .mark 0x23a 2 0,
    .put 16 (.const 64 0x2),
    .put 184 (.const 64 0x23c),
    .mark 0x23c 1 0,
    .wrTmp 14 (.get 48 64),
    .wrTmp 15 (.load .le 64 (.tmp 14)),
    .wrTmp 16 (.op "Iop_Add64" [.tmp 14, .const 64 0x8]),
    .put 48 (.tmp 16),
    .wrTmp 46 (.op "Iop_Sub64" [.tmp 16, .const 64 0x80]),
    .abiHint (.tmp 46) 128 (.tmp 15)
  ]
  next := .tmp 15
  jumpKind := "Ijk_Ret"
  ipOffset := 184

def vexCodecShortBlocks : List Vex.Raw.Block := [codecBlock192, codecBlock198, codecBlock207, codecBlock216, codecBlock248, codecBlock272, codecBlock292, codecBlock543, codecBlock552]

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
