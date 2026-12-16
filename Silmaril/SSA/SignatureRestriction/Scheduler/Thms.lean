module

public import Silmaril.SSA.SignatureRestriction.Closed.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Scheduler

/-! Compare the actual closed SC scheduler, modulo private-name renaming. -/

public section

namespace SSA.SignatureRestriction

open Nom Machine
open RAV (PRelab)

variable {𝔸 W X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} {hf : f.RetBij} {M : Machine 𝔸 U W}
  {σ σ' : St 𝔸 S X} {τ τ' : St 𝔸 U X} {w w' : W} {B : Finset 𝔸}

/-- All four SC scheduler observations agree, even on faulting or unsafe states. -/
theorem scheduled (hE : M.Equivariant) (h : PRelab f hf σ τ) (w : W) :
    (∀ o, (M.restrict f).withSched.ExitsTo (run σ) w o ↔ M.withSched.ExitsTo (run τ) w o) ∧
    ((M.restrict f).withSched.Faults (run σ) w ↔ M.withSched.Faults (run τ) w) ∧
    ((M.restrict f).withSched.Diverges (run σ) w ↔ M.withSched.Diverges (run τ) w) ∧
    ((M.restrict f).withSched.Blocked (run σ) w ↔ M.withSched.Blocked (run τ) w) :=
  Proofs.scheduled hE h w

/-- Equality of the released outcome sets. Blocking is separate in `scheduled`. -/
theorem out_eq (hE : M.Equivariant) (h : PRelab f hf σ τ) (w : W) :
    (M.restrict f).withSched.out (run σ) w = M.withSched.out (run τ) w :=
  Proofs.out_eq hE h w

end SSA.SignatureRestriction
