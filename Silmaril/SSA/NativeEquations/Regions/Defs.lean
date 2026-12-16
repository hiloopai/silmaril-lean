module

public import Silmaril.SSA.NativeEquations.Words.Thms
public import Silmaril.SSA.NativeEquations.Regions.Model
public import Silmaril.SSA.Krishnaswami.Lex.RulesUni.Thms

/-! # The same one-label CFG in Neel Krishnaswami's lexical syntax and LambdaSSA -/

@[expose] public section

namespace SSA.NativeEquations

/-- Initialize once, enter the local label and forward its payload back to it. -/
def selfLoop {S : Sig} {Γ L : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) : Rgn S Γ L :=
  .let_ a (.wh [A] (.br .z (.var .z)) (Rgn.Blocks.one (.br .z (.var .z))))

namespace Words

variable {P E : Type}

/-- Lexical SSA with no iteration in the expression. -/
def lexical (fs : List (P ⊕ E)) (spin : Bool) : Rgn (sig P E) [] [.unit] :=
  if spin then selfLoop (calls fs) else send .z (calls fs)

open Silmaril.Isotope

def regionCalls : List (P ⊕ E) → LambdaSSA.Tm (P ⊕ E)
  | [] => .unit
  | f :: fs => .let₁ (.op f .unit) (regionCalls fs)

/-- Local and outward jumps use the same numbering as in `lexical`. -/
def region (fs : List (P ⊕ E)) (spin : Bool) : LambdaSSA.Region (P ⊕ E) :=
  .let₁ (regionCalls fs) (if spin then .cfg (.br 0 (.var 0)) 1 (fun _ => .br 0 (.var 0))
    else .br 0 (.var 0))

end Words
end SSA.NativeEquations
