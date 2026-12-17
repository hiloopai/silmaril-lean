module

public import Silmaril.SSA.RunEffectRules.Choice.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms

public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms
import Silmaril.Proofs.SSA.RunEffects.DetChoice.Absorption

/-!
# Reversing choice absorption in Neel Krishnaswami's order on SC runs

Independent proof for *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.11. Determinacy of the upper trees suffices for joint nonblocking.
The absorption equation already supplies both endpoint triples.
-/

public section

namespace SSA.RunEffects.DetChoice

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r u : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- The upper region needs only pointwise determinacy and absence of
autonomous divergence. Neither branch needs an explicit effect annotation. -/
theorem choice_iff_of_no_div (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (nd : Judgment.NoAutonomousDivergence u P)
    (det : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.DetR I.Mt T.sem D (u.den γ) q.1) :
    PoolRelRuns.Reg L (CTm.choice r u) u P ↔ PoolRelRuns.Reg L r u P :=
  Proofs.choice_iff_of_no_div he hi hw hl h0 nd det

end SSA.RunEffects.DetChoice
