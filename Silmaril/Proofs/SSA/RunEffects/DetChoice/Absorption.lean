module

public import Silmaril.SSA.RunEffectRules.Choice.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms

/-!
# Reversing choice absorption in Neel Krishnaswami's order on SC runs

Independent proof for *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.11. Determinacy of the upper trees suffices for joint nonblocking.
The absorption equation already supplies both endpoint triples.
-/

public section

namespace SSA.RunEffects.DetChoice.Proofs

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r u : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem choice_iff_of_no_div (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (nd : Judgment.NoAutonomousDivergence u P)
    (det : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.DetR I.Mt T.sem D (u.den γ) q.1) :
    PoolRelRuns.Reg L (CTm.choice r u) u P ↔ PoolRelRuns.Reg L r u P := by
  have eq := ceqReg_pool_runs_iff_le (L := L) (r := r) (r' := u) (P := P) he hi hw h0 hl
  refine ⟨fun absorb => eq.mpr ⟨absorb, ?_⟩, fun h => (eq.mp h).1⟩
  obtain ⟨vr, vu, le⟩ := (ceqReg_pool_runs_le_iff' he hi hw h0 hl).mp absorb
  refine (ceqReg_pool_runs_le_iff' he hi hw h0 hl).mpr ⟨vu, vr, ?_⟩
  intro γ q mem D hg hp
  have upper := det γ q mem D hg hp
  have nonblock := Pool.DetR.nbR hw (Model.mt_equivariant he) T.sem_smul
    (Model.mt_not_blocked h0) (supports_denD u γ hg) upper
  have total : Refinement.NoFault.RunTotal I.Mt T.sem Set.univ (fun _ => ∅) D (u.den γ) q.1 := by
    intro E _ K a t H o _ inc st stop fit b
    exact ⟨nd γ q mem E K a t H o (hg.trans inc) (hp.trans inc) st stop fit b,
      Reserved.NbR.iff_nb.mp nonblock E K a t H o inc st stop fit Refinement.Observations.dead rfl b⟩
  exact (Reserved.DetR.rigid hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_persAct hl hw) (Model.mt_not_blocked h0) T.sem_smul upper total (le γ q mem D hg hp)).2

end SSA.RunEffects.DetChoice.Proofs
