module

public import Silmaril.SSA.PowersetComparison.Ghost.Defs

import Silmaril.Proofs.SSA.PowersetComparison.Ghost

/-! New syntax and contract proofs for Neel Krishnaswami's powerset note §5.3. -/

public section

namespace Silmaril.SSA.PowersetComparison.Logical

open _root_.SSA SSA.SepAlg AssertionPowerset Silmaril.Relational.UB

variable {H X Y : Type} [SepAlg H] (R : X → Y → Set H)

/-- Both optional instructions have framed contracts for arbitrary predicates. -/
theorem valid : (spec R).Valid :=
  Proofs.valid R

/-- Saturating the test gives the proposed assume instruction with the same diamond. -/
theorem possible_up (P : Set H) : Ghost.possible (up P) = Ghost.possible P :=
  Proofs.possible_up P

/-- The term implements the exact state-preserving relation, including
an empty set of possible targets. -/
theorem represents (x : X) : (spec R).run guess .unit x = Ghost.relate R x :=
  Proofs.represents R x

/-- Derive the assume rule with the ghost set fixed before the call. -/
theorem test_rule {Γ : Ctx sig} {L : sig.LTy} {γ : (spec R).Env Γ}
    (v : Tm sig .pure Γ (sig.esrc .test)) {r : Reg sig (.unit :: Γ) L}
    {F : Set H} {Q : Post H ((spec R).Exit L)} {b : Bool}
    (k : (spec R).Der b r (γ, .unit) .unit
      (F ∩ Ghost.possible (R ((spec R).interp.interpP v γ).1 ((spec R).interp.interpP v γ).2)) Q) :
    (spec R).Der b (.op .test v r) γ .unit F Q :=
  Proofs.test_rule R v k

/-- A derivable transport of loop inputs, with no extensionality rule.
The premise only uses the possible-extension test on the owned part. -/
theorem typed (P : Post H X) (Q : Post H Y)
    (h : ∀ x y, P x ∩ Ghost.possible (R x y) ⊆ Q y) :
    (spec R).Typed guess (fun _ => P) (fun _ => Q) :=
  Proofs.typed R P Q h

end Silmaril.SSA.PowersetComparison.Logical
