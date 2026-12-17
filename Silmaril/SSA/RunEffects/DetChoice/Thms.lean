module

public import Silmaril.SSA.RunEffectRules.Choice.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms
public import Silmaril.SSA.RunEffects.DetLoop.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms
import Silmaril.Proofs.SSA.RunEffects.DetChoice.Absorption
import Silmaril.Proofs.SSA.RunEffects.DetChoice.Progress

/-!
# Reversing choice absorption in Neel Krishnaswami's order on SC runs

Independent proof for *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.11. Determinacy of the upper trees suffices for joint nonblocking.
The absorption equation already supplies both endpoint triples.
See `docs/ssa/ssa-v2/deterministic-choice.md` and `NOTICES/KrishnaswamiSSA`.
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

/-- At every admitted input, total-mode safety rules out autonomous
divergence after any finite interaction. No model laws are needed. -/
theorem no_div (valid : CValidRegT L u P) : Judgment.NoAutonomousDivergence u P :=
  Proofs.no_div valid

/-- At a total deterministic upper branch, absorption and equality coincide.
The upper triple may have a different exit contract. The right and left
effects need not promise nonblocking. -/
theorem choice_iff (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    {U : LTyR T.parts Γ l} {δ : Fx}
    (valid : CValidRegT U u P) (eff : CEffRegR U u P δ) (det : δ.has .det) :
    CEqRegRuns (EqSemRuns.pool T he hi hw hl) L (CTm.choice r u) u P ↔
      CEqRegRuns (EqSemRuns.pool T he hi hw hl) L r u P :=
  choice_iff_of_no_div he hi hw hl h0 (no_div valid) fun γ q mem D hg hp =>
    (eff .det det γ q mem D hg hp).2

/-- Krishnaswami's exact choice condition, for the SC pool equality of
any designated model meeting its usual action laws and I0. -/
theorem pool (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅) :
    (EqSemRuns.pool T he hi hw hl).DetSoundOrder :=
  fun _ _ _ total eff det _ eq => (choice_iff he hi hw hl h0 total eff det).mp eq

open Designated.SC.Std

/-- On the full standard SC heap the choice rule holds at either
flag, for the pool equality on runs. -/
theorem standard : (poolEqRuns A).DetSoundOrder :=
  pool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked

/-- Supply all three determinacy premises of the author's standard
soundness theorem. The other rule-gated laws remain explicit. -/
theorem soundOrder {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (law : ∀ b, R b .law → (poolEqRuns A).SatOrder (eff A) (ax A) b)
    (unif : ∀ b, R b .fixUnif → (poolEqRuns A).Unif)
    (ro : ∀ b, R b .roInv → (scTot (thr A)).RoInvAtR .tot)
    {j : CJudg (thr A) (eff A)}
    (h : SSA.RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) R j) :
    j.SemOrder fun _ => poolEqRuns A :=
  SSA.SC.Std.CDerOn.soundOrder_std DetSeq.standard DetLoop.standard law (fun _ _ => standard) unif ro h

end SSA.RunEffects.DetChoice
