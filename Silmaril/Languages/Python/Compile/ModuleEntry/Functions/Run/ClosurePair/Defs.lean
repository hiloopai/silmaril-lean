module

public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

/-! A straight-line factory readback for two freshly defined fast locals.
The check certifies the code shape, not that its execution reaches the return. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair

open Core.Closure (Layout)
open Core.Closure.Executor (Body Operand)

def afterStore {layout : Layout} (known : Fin layout.locals → Bool)
    (slot : Fin layout.locals) (value : Operand layout) : Fin layout.locals → Bool :=
  fun name => if name = slot then match value with | .closure .. => true | _ => false else known name

/-- A true mark refers to a direct closure store, not a parameter, alias,
return from another call, or a stale mark before a local was overwritten. -/
inductive Returns {layout : Layout} : Body layout → (Fin layout.locals → Bool) → Prop where
  | pair {known left right} (distinct : left ≠ right) (first : known left = true) (second : known right = true) :
      Returns (.ret (.tuple [.read (.local left), .read (.local right)])) known
  | localStore {known slot value tail} (rest : Returns tail (afterStore known slot value)) :
      Returns (.store (.local slot) value tail) known
  | globalStore {known name value tail} (rest : Returns tail known) :
      Returns (.storeGlobal name value tail) known
  | assertion {known test tail} (rest : Returns tail known) :
      Returns (.assert test tail) known

def check {layout : Layout} : (body : Body layout) → (known : Fin layout.locals → Bool) →
    Option (PLift (Returns body known))
  | .ret (.tuple [.read (.local left), .read (.local right)]), known =>
      if ok : left ≠ right ∧ known left = true ∧ known right = true then
        some ⟨.pair ok.1 ok.2.1 ok.2.2⟩
      else none
  | .store (.local slot) value tail, known =>
      (check tail (afterStore known slot value)).map fun built => ⟨.localStore built.down⟩
  | .storeGlobal _ _ tail, known => (check tail known).map fun built => ⟨.globalStore built.down⟩
  | .assert _ tail, known => (check tail known).map fun built => ⟨.assertion built.down⟩
  | _, _ => none

/-- The captured runner can keep the frame's namespace owner fixed for
these reads and stores. No selected operand dispatches another call or
modifies the namespace dictionary. -/
def capturedOperand {layout : Layout} : Operand layout → Bool
  | .read _ | .readGlobal _ | .literal _ | .closure .. => true
  | .binaryInt _ left right => capturedOperand left && capturedOperand right
  | _ => false

/-- This extra admission is used only with `check`, which independently
certifies the two distinct returned closure slots. -/
def capturedBody {layout : Layout} : Body layout → Bool
  | .ret (.tuple [.read (.local _), .read (.local _)]) => true
  | .store (.local _) value tail | .storeGlobal _ value tail | .assert value tail =>
    capturedOperand value && capturedBody tail
  | _ => false

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.ClosurePair
