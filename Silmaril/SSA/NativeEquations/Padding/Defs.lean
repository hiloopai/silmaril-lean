module

public import Silmaril.SSA.NativeEquations.Loops.Thms
public import Silmaril.SSA.Isotope.LetIter.RequestFeedback.Thms

/-! # Pure state padding for heterogeneous feedback requests

Use Neel Krishnaswami's type codes directly as the native type formers.
Each instruction has its own state and result type.
-/

@[expose] public section

namespace SSA.NativeEquations.Padding

variable {B E : Type} (X Y : E → Ty B)

/-- A right reply supplies the state of the next call. -/
abbrev sig := requests E X (fun f => .sum (Y f) (X f))

/-- Use the very same type codes on both sides of the comparison. -/
@[instance_reducible] def formers (B : Type) : Silmaril.TypeFormers (Ty B) where
  unit := .unit
  product := .prod
  empty := .zero
  coprod := .sum

@[instance_reducible] def types : Silmaril.HasTy E (Ty B) :=
  ⟨X, fun f => .sum (Y f) (X f)⟩

@[instance_reducible] def effects (E : Type) : Silmaril.HasEff E Bool := ⟨fun _ => true⟩

variable {Γ : Ctx (sig X Y)} (f : E)

def step : Tm (sig X Y) .imp (X f :: Γ) (.sum (Y f) (X f)) :=
  Tm.eop (S := sig X Y) f (.var .z)

def pad : Tm (sig X Y) .pure (X f :: Γ) (.prod (X f) .unit) :=
  .pair (.var .z) .unit

/-- Project the first field and reattach unit on the repeat branch only. -/
def paddedStep : Tm (sig X Y) .imp (.prod (X f) .unit :: Γ) (.sum (Y f) (.prod (X f) .unit)) :=
  .case (.eop f (.letpair (.var .z) (.var (.s .z)))) (.inl (.var .z))
    (.inr (.pair (.var .z) .unit))

end SSA.NativeEquations.Padding
