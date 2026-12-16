module

public import Silmaril.SSA.RestrictiveExits.Precise
public import Silmaril.SSA.RestrictiveExits.Clients

/-! A store with a local continuation in Neel Krishnaswami's standard model. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Cell

open _root_.SSA _root_.SSA.Ref _root_.SSA.Std
open scoped ProdAlg

/-- A genuine formula family. The cell's address depends on the environment. -/
def formula : FmlIn (thr ℕ) ctx := (BodyIn.pt loc zero).fml 0

def jump {Γ : Ctx sig} : Reg sig Γ ret := .app .stoup .unit

def target {Γ : Ctx sig} : Lbl sig Γ ret ret := .fst (.pair .stoup .stoup)

def block {Γ : Ctx sig} : Reg sig Γ ret := .slet target jump

/-- Store zero, bind the selected continuation, then jump. -/
def store : Reg sig ctx ret := .op .write (.pair loc zero) block

/-- Inline the continuation at the jump. -/
def inlined : Reg sig ctx ret := .op .write (.pair loc zero) (.app target .unit)

/-- Simplify the projection as well. -/
def simplified : Reg sig ctx ret := .op .write (.pair loc zero) jump

end Silmaril.SSA.RestrictiveExits.Cell
