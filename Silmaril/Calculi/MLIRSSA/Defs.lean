module

public import Silmaril.SSA.MLIRSSA.Thms
public import Silmaril.Calculi.SSABridge.Regions.Thms

/-! Execution of pure MLIR in native λSSA through Neel Krishnaswami's λ_iter. -/

@[expose] public section

namespace Silmaril.MLIRSSA

open MLIR.Institution
open Isotope (Value)
open Calculi.SSABridge (Op toIter toRegion)
open SSA.IndexedProducts (fold)

/-- Preserve the sort of each atom even if carriers overlap. -/
abbrev Atom {S : MLIR.Institution.Signature false} (M : Model S) := Sigma M.carrier

/-- The native value layout follows the same fold as the type. -/
abbrev pack {α : Type} {n : Nat} (v : Fin n → Value α) : Value α :=
  fold .unit .pair v

variable {S : MLIR.Institution.Signature false} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

def encode (M : Model S) (env : Assignment M.carrier Γ) : Value (Atom M) :=
  pack fun i => .atom ⟨Γ i, env i⟩

/-- The graph of one whole operation. Ill-typed native inputs have no transition. -/
def instr (M : Model S) : Op (sig S) → Value (Atom M) → Unit → Value (Atom M) → Unit → Prop
  | .pure o, x, _, y, _ =>
    ∃ args, x = encode M args ∧ y = encode M (M.op o.op args (fun r => Fin.elim0 r))
  | .imp f, _, _, _, _ => nomatch f

/-- Finite native evaluation of a pure intrinsic term. -/
def Returns {X : SSA.Sig} {Ξ : SSA.Ctx X} {A : X.Ty} {α : Type}
    (step : Op X → Value α → Unit → Value α → Unit → Prop)
    (env : Isotope.LetIter.Semantics.BoundEnv α Ξ.length)
    (t : SSA.Tm X .pure Ξ A) (v : Value α) : Prop :=
  Isotope.LetIter.Semantics.Eval step Empty.elim env (toIter t) () v ()

def region (b : Block S Γ Δ) : Isotope.LambdaSSA.Region (Op (sig S)) :=
  toRegion (block b)

/-- All finite exits, including their labels. Only the first input slot is in scope. -/
def exits (M : Model S) (Γ : Fin n → S.Ty) (r : Isotope.LambdaSSA.Region (Op (sig S)))
    (env : Assignment M.carrier Γ) (label : Nat) (v : Value (Atom M)) : Prop :=
  Isotope.LambdaSSA.Semantics.Region.Eval (instr M) (fun _ => encode M env) r () label v ()

end Silmaril.MLIRSSA
