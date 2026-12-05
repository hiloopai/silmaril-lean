module

public import Silmaril.Compiler.C.WordDiamond.Thms
public import Silmaril.Semantics.ModuleTranslation.Defs

/-! The candidate checked by the cfront fixture and used at each IR rung. -/

@[expose] public section
namespace Silmaril.Compiler.C.WordDiamond.Example

open Silmaril.Machine.Lir (Memory)
open Silmaril.Machine.SeaOfNodes.Diamond
open Silmaril.SSA.SeaOfNodes.Diamond
open Silmaril.Semantics

def symbol : String := "word_diamond"

def body : Body :=
  ⟨⟨.eq, .first, .second⟩, ⟨.add, .first, .second⟩, ⟨.sub, .first, .second⟩⟩

def source : Module where
  functions := [(symbol, body)]
  uniqueSymbols := by decide

theorem source_lookup : source.find? symbol = some body := rfl

def diamond : RTL.WordDiamond Producers := body.toDiamond

theorem lowered : body.LowersTo diamond := rfl

def rtl := RTL.lowerFunc diamond

def ssa := LambdaSSA.lower diamond

def mlir := MLIR.lower diamond

theorem rtl_wellFormed : rtl.WellFormed := by decide

theorem ssa_typed :
    ssa.HasType (LambdaSSA.initialContext RTL.inputs) [LambdaSSA.sortCode RTL.word] :=
  LambdaSSA.lower_hasType diamond

-- The true edge supplies the addition; the false edge supplies the subtraction.
example : rtl.block? 1 = some ⟨[], [], .jump 3 [.node 1]⟩ := rfl
example : rtl.block? 2 = some ⟨[], [], .jump 3 [.node 2]⟩ := rfl

-- Equal inputs exercise wrapping addition, while unequal inputs exercise wrapping subtraction.
theorem equal_inputs (mem : Memory) :
    (RTL.lower diamond).oracle 0 [0xffffffffffffffff, 0xffffffffffffffff] mem
      [0xfffffffffffffffe] mem :=
  (rtl_returns_iff lowered _ _ _ _ _).mpr rfl

theorem unequal_inputs (mem : Memory) :
    (RTL.lower diamond).oracle 0 [0, 1] mem [0xffffffffffffffff] mem :=
  (rtl_returns_iff lowered _ _ _ _ _).mpr rfl

/-- The C-facing signature behind the two word ports and one word result. -/
inductive Signature where
  | ulongBinary
  deriving DecidableEq

/-- One signature under the fixed SysV LP64 ABI and pure total return contract. -/
def interface : ModuleTranslation.Interface Empty Signature Unit Unit where
  types := []
  state := []
  imports := []
  definitions := source.functions.map fun (name, _) => ⟨name, .ulongBinary, (), ()⟩

theorem interface_wellFormed : interface.WellFormed := by decide

def sourceBodies : ModuleTranslation.BodyFamily Signature := ⟨fun _ => Body⟩

def diamondBodies : ModuleTranslation.BodyFamily Signature := ⟨fun _ => RTL.WordDiamond Producers⟩

def sourceModule : ModuleTranslation.Module interface sourceBodies where
  body slot := source.functions[slot.val]'(by simpa [interface] using slot.isLt) |>.2

def diamondModule : ModuleTranslation.Module interface diamondBodies where
  body slot := (sourceModule.body slot).toDiamond

def functionRow : interface.Def := ⟨0, by decide⟩

theorem lookup_source : sourceModule.findBody? symbol = some ⟨functionRow, body⟩ := rfl

theorem lookup_diamond : diamondModule.findBody? symbol = some ⟨functionRow, diamond⟩ := rfl

theorem module_lowers :
    (sourceModule, diamondModule) ∈ ModuleTranslation.Module.rel
      (ModuleTranslation.BodyFamily.graph fun _ => Body.toDiamond) interface :=
  fun _ => rfl

end Silmaril.Compiler.C.WordDiamond.Example
-- route probe for #8218 (do not merge)
