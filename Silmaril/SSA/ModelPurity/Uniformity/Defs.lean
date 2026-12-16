module

public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Purity.Thms

/-!
# Admissible maps for EEC† uniformity

Neel Krishnaswami, *SSA v2*, `notes/lambda-iter-and-eec.md` §7(1)
and `notes/proofs.md` §8.12. Work with the original equations.
-/

@[expose] public section

namespace Silmaril.SSA.ModelPurity

open _root_.SSA EEC

variable {S : Sig}

/-- Test a side condition up to derivable equality in the original theory. -/
def closure (U : Side S) : Side S where
  ret h := ∃ p, U.ret p ∧ CEq U h p
  lab h := ∃ p, U.lab p ∧ CEq U h p

/-- Uniformity conditions are ordered by inclusion in each direction. -/
structure Included (U W : Side S) : Prop where
  ret : ∀ {Γ : EEC.Ctx S} {R R' : RTy S.Base} (h : Cmp S Γ (some R.toC) R'.toC),
    U.ret h → W.ret h
  lab : ∀ {Γ : EEC.Ctx S} {L' L : LTy S.Base} (h : Cmp S Γ (some L'.toC) L.toC),
    U.lab h → W.lab h

open CategoryTheory

universe v u

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    {M : ElgotModel V}

/-- For this model, both tests quantify over all reindexings and all
value-like inputs. They also apply to terms with loops or effects. -/
def semantic (I : EEC.Interp S M) : Side S where
  ret {_ R R'} t := Model.Pres (I.codeD R.toC) (I.codeD R'.toC) (I.interpC t)
  lab {_ L' L} t := Model.Pres (N := M.toModel.dual) (I.codeL L.toC) (I.codeL L'.toC) (I.interpC t)

/-- A linear application that reduces to the identity. -/
def appliedId (Γ : EEC.Ctx S) (P : CTy S.Base) : Cmp S Γ (some P) P :=
  .lapp (.llam .stoup) .stoup

/-- Krishnaswami's example, specialized to a unit input.
Unpack the incoming return and run an arbitrary thunk from the context. -/
def runThunk (B : VTy S.Base) : Cmp S [.U (.F B)] (some (.F .unit)) (.F B) :=
  .lettens .stoup (.letstar .stoup (.force (.var (.s .z))))

end Silmaril.SSA.ModelPurity
