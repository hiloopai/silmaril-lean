module

public import Silmaril.Wasm.Execution.ForthEngine.Defs
public import Silmaril.Wasm.Execution.Core.Store
public import Silmaril.Wasm.Numerics.Profile

/-! # Demand-driven memory growth for a single zero-based slot index -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Room

/-- Record zero holds the header. Each page holds 4096 records. -/
def required (i : Cell) : Nat := (i.toNat + 1) / 4096 + 1

def requiredCode (need : Expr) : Expr := need ++
  [.intConst .i32 1, .intBinOp .i32 .add, .intConst .i32 12, .intBinOp .i32 (.shr .unsigned),
   .intConst .i32 1, .intBinOp .i32 .add]

def growCode (need : Expr) : Expr := requiredCode need ++
  [.memorySize ⟨0⟩, .intBinOp .i32 .sub, .memoryGrow ⟨0⟩, .intConst .i32 (-1), .intRelOp .i32 .eq]

/-- Check memory zero and push 0 on grant, 1 on refusal. The caller checks
`i < maxSlots`. On the growth path `need` runs twice, both times before growth. -/
def emit (need : Expr) : Expr := requiredCode need ++
  [.memorySize ⟨0⟩, .intRelOp .i32 (.le .unsigned),
   .if_ (.value (.num (.int .i32))) [.intConst .i32 0] (growCode need)]

/-- A sufficient memory is kept unchanged. Growth follows the Core allocation
profile and the declared memory limits. A refusal preserves the original store. -/
inductive Grant (P : Numerics.Profile) (ma : Nat) (mi : Core.MemInst) (i : Cell) :
    Option Core.MemInst → Prop where
  | enough (h : required i ≤ mi.pages) : Grant P ma mi i (some mi)
  | grow {mi'} (h : mi.pages < required i)
      (hg : mi.grow? (required i - mi.pages) = some mi')
      (hp : P.growMaySucceed .memory ma mi.pages (required i - mi.pages)) :
      Grant P ma mi i (some mi')
  | fail (h : mi.pages < required i)
      (hp : P.growMayFail .memory ma mi.pages (required i - mi.pages) ∨
        mi.grow? (required i - mi.pages) = none) : Grant P ma mi i none

def postStore {H : Type} (s : Core.Store H) (ma : Nat) : Option Core.MemInst → Core.Store H
  | some mi' => s.setMem ma mi'
  | none => s

def flag : Option Core.MemInst → Cell
  | some _ => 0
  | none => 1

end Silmaril.Wasm.Execution.ForthEngine.Room
