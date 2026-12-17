module

public import Silmaril.SSA.Refinement.RunUniformity.Derivation.Defs
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Derivation

/-!
# The remaining condition for all revised SC derivations

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunUniformity
open Nom Pool SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {R : Bool → CRuleD16 → Prop}

/-- Soundness of every derivation, including nested uniformity, is
equivalent to the finite delay criterion on the enabled syntactic
instances of the outer rule. No semantic square premise is needed. -/
theorem sound_iff_budgets :
    Sound A R ↔ ∀ x : OuterSquare A R, Transfers x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) :=
  Proofs.sound_iff_budgets (A := A) (R := R)

/-- Any failure of soundness forces an enabled instance whose premise
is both derivable and true on runs. There is one common schedule
with a delay obstruction for two different starts. -/
theorem unsound_iff_delay :
    ¬ Sound A R ↔ ∃ x : OuterSquare A R, UniformDer.Square (poolEq A) x.K x.M x.M' x.t x.t' x.h ∧
      DelayFailure x.M (.fix x.s x.t) (x.h.ssubst (.fix x.s x.t')) x.h :=
  Proofs.unsound_iff_delay (A := A) (R := R)

end SSA.RunOrder.SC.Std
