module

public import Silmaril.SSA.RAErasedRuns.Defs
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms
import Silmaril.Proofs.SSA.RAErasedRuns.Judgment

/-! Interpreting Neel Krishnaswami's run judgments with partial RA safety by erasure. -/

public section

namespace SSA.RAErasedRuns

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (R : RAV.Over I.Mt Mem) {T : ThrModel I.toInterpretation N}
  {Sg : Specs I.toInterpretation} (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {r u : CTm T Γ ξ l .reg} {t v : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {𝓔 : CEffAlg T} {E : Bool → SSA.SC.EqSemRuns T} {j : CJudg T 𝓔}
  {Ax : CAx T} {K : Bool → SSA.Ref.CRuleD16 → Prop}

/-- Safe typings and safety of both endpoints of an equation coincide exactly. -/
theorem safe_iff : Specified.Ref.CJudg.SafeIn (safety R hs) j ↔ j.SafeRuns :=
  Proofs.safe_iff R hs

/-- Native RA safety implies erased-run safety at every judgment.
At a partial typing the converse can fail. -/
theorem of_native (h : j.RSafe R) : Specified.Ref.CJudg.SafeIn (safety R hs) j :=
  (safe_iff R hs).2 ((CJudg.rSafe_iff R j).1 h).safeRuns

/-- Equations use the supplied SC equality at their flag. Effects use
Krishnaswami's inductive deterministic run predicate. -/
theorem sem_iff :
    V4b3f8f5b.Ref.CJudg.SemInOrder (safety R hs) E j ↔ V4b3f8f5b.Ref.CJudg.SemOrder E j :=
  Proofs.sem_iff R hs

/-- Partial read-only invariance needs only the rule's lockset-free
condition. No requirement on first-segment exits is needed. -/
theorem partial_inv : V4b3f8f5b.Ref.SafeRel.RoInvAtR (raRuns R T) .part :=
  fun valid eff ro free φ => (region_iff R).2
    (V4b3f8f5b.Ref.scRuns_roInvAtR R.sc_w1 ((region_iff R).1 valid) eff ro free φ)

/-- Total invariance has exactly its SC obligation. -/
theorem total_inv_iff :
    V4b3f8f5b.Ref.SafeRel.RoInvAtR (raTot R T) .tot ↔ V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot :=
  ⟨fun law => fun v e ro f φ => (raTot_validReg_sc R).1 (law ((raTot_validReg_sc R).2 v) e ro f φ),
    fun law => fun v e ro f φ => (raTot_validReg_sc R).2 (law ((raTot_validReg_sc R).1 v) e ro f φ)⟩

/-- Safety of a holding is downward closed along the SC order on its erasure. -/
theorem sub_leRet :
    (raRuns R T).Sub fun D c d ρ => Pool.LeRet I.Mt T.sem D c d (eraseL R ρ.2).1 :=
  fun known le h => scRuns_sub_leRet R.sc_w1 ((raSectRuns R T).kn known) le h

/-- Both safety and run effects descend along one-way refinement.
The result needs no prior safety proof for the replacement. -/
theorem region_of_le {δ : Fx}
    (le : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset A, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.LeRet I.Mt T.sem D (u.den γ) (r.den γ) q.1)
    (h : (raRuns R T).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P δ) :
    (raRuns R T).ValidReg L u P ∧ V4b3f8f5b.SC.CEffRegR L u P δ :=
  ⟨Designated.Ref.SafeRel.ValidReg.sub_le (sub_leRet R)
    (fun γ _ hρ D hD k => le γ _ hρ D hD ((raSectRuns R T).kn k)) h.1, h.2.of_le R.sc_w1 le⟩

/-- Subsumption preserves the effect selected by each label input. -/
theorem label_of_le
    (le : ∀ (γ : I.env Γ) (x : I.lab k), ∀ q ∈ M.at γ x, ∀ D : Finset A,
      supp γ ∪ supp x ⊆ D → supp q.1 ⊆ D → Pool.LeRet I.Mt T.sem D (v.den γ x) (t.den γ x) q.1)
    (h : (raRuns R T).ValidLab L t M ∧ V4b3f8f5b.SC.CEffLabR L t M) :
    (raRuns R T).ValidLab L v M ∧ V4b3f8f5b.SC.CEffLabR L v M :=
  ⟨Designated.Ref.SafeRel.ValidLab.sub_le (sub_leRet R)
    (fun γ x _ hρ D hD k => le γ x _ hρ D hD ((raSectRuns R T).kn k)) h.1, h.2.of_le R.sc_w1 le⟩

/-- Instantiate Krishnaswami's simultaneous order theorem. Only total
read-only invariance is left among the moded safety premises. -/
theorem sound (act : 𝓔.ActValid) (i0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (laws : ∀ b, K b .law → V4b3f8f5b.SC.EqSemRuns.SatOrder (E b) 𝓔 Ax b)
    (ord : K false .eqEffectReg ∨ K false .eqEffectLab → (E false).InOrder)
    (det : ∀ b, K b .det → V4b3f8f5b.SC.EqSemRuns.DetSoundOrder (E b))
    (unif : ∀ b, K b .fixUnif → (E b).Unif) (named : ∀ b, K b .fixUnifN → (E b).UnifN)
    (tot : ∀ b, K b .roInv → V4b3f8f5b.Ref.SafeRel.RoInvAtR (scTot T) .tot)
    (d : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax K j) :
    V4b3f8f5b.Ref.CJudg.SemInOrder (safety R hs) E j :=
  V4b3f8f5b.Ref.CDerOn.soundInOrder _ E (mach_equivariant_of_over R) (mach_noInvent_of_over R)
    R.sc_w1 (mach_localAct_of_over R) hs act i0 laws ord det unif named
    (fun b h μ => by cases μ; exact partial_inv R; exact (total_inv_iff R).2 (tot b h)) (fun _ => (safe_iff R hs).1) d

end SSA.RAErasedRuns
