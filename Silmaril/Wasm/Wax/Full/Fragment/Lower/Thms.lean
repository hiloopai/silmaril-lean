module

public import Silmaril.Wasm.Wax.Full.Fragment.Lower.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.Thms

@[expose] public section

/-! # Lowering commutation for the Wax Core Fragment: theorems -/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm

/-- `LoweringSound` is `LowerAgreesOn` at every fragment module. -/
theorem loweringSound_iff {ε : Type} (fullLower : Full.Module Loc → Except ε Wasm.Module) :
    LoweringSound fullLower ↔ ∀ m, LowerAgreesOn fullLower m :=
  ⟨fun h m w hw y hy => h y m w hy hw, fun h y m w hy hw => h m w hw y hy⟩

/-- Lowering commutation implies it for the validated lowering. -/
theorem LowerAgreesOn.valid {ε : Type} {fullLower : Full.Module Loc → Except ε Wasm.Module}
    {m : Wax.Module} (h : LowerAgreesOn fullLower m) : LowerValidAgreesOn fullLower m := by
  intro w hw y hy
  unfold Wax.lowerValid at hw
  cases hl : Wax.lower m with
  | error e => simp [hl, bind, Except.bind] at hw
  | ok w' =>
    simp only [hl, bind, Except.bind] at hw
    split at hw <;> simp_all [pure, Except.pure]
    exact h w hl y hy

end Silmaril.Wasm.Wax.Full.Fragment
