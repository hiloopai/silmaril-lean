module

public import Silmaril.Calculi.Forth.Variants.Maps.Integer
meta import Silmaril.Calculi.Forth.Variants.Device.Defs
meta import Silmaril.Calculi.Forth.Variants.Instrument

/-! # Recorded devices, interpreter composition and failure of reflection -/

namespace Silmaril.Calculi.Forth.Variants

open CategoryTheory Institution

-- Observe each primitive that replied, including the final fault.
#guard match Device.parse "key emit 0 @" with
  | .error _ => false
  | .ok p =>
    let h := instrument (m := Id) Device.handler (fun op _ _ log => op :: log)
    let im := Indexed.compile p
    match im.run (Device.rules p).test h 32 ⟨[], ({ input := [65] }, [])⟩ with
    | .inl (.error .invalidOperand st) =>
      st.stack == [0] && st.world.1.output == #[65] &&
        decide (st.world.2 = [.fetch, .emit, .key])
    | _ => false

-- A counter on the integer machine can be forgotten before extending
-- the primitive alphabet. The composed square works on all saved frames.
example (p : Concrete.Program) (n : Nat) :
    let D := Dialect.pure (integer p) Device.World
    let count := fun _ _ _ (i : Nat) => i + 1
    let f := D.eraseRecord count ≫ Device.inclusion p
    ∀ c : (D.recorded count).Config,
      Effects.run (Device.rules (Device.lift p)) Device.handler n (Transport.config f.map f.world c) =
        Transport.result f.map f.world (Effects.run D.rules (D.recorded count).handler n c) := by
  intro D count f c
  exact Dialect.runM_map f c n

-- A literal equation that is true in the quotient and false before it.
example (p : Concrete.Program) :
    (Signed.model 8 p).Sat legacy (.eq [.lit (0 : Int)] [.lit (256 : Int)]) ∧
      ¬ (Signed.modularModel 8 p).Sat legacy (.eq [.lit (0 : Int)] [.lit (256 : Int)]) := by
  rw [Signed.literal_eq_iff, Signed.modular_literal_eq_iff]
  decide

end Silmaril.Calculi.Forth.Variants
