module

public import Silmaril.SSA.RunInvariance.ReadOnly.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.SoundRuns.Thms

/-!
# Read-only invariance and typing at the SC run relation

Neel Krishnaswami's `invariant-safety.md` §4 (K3) leaves the safety clause
of `roInv` open. See [the guide](../../../../docs/ssa/ssa-v2/run-invariance.md).
-/

public section

namespace SSA.RunInvariance.Proofs

open Nom SepAlg Guarded.Ref Guarded.SC
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Es : EffSem I}
  {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → Ref.CRuleD16 → Prop}

/-- K3 with segment effects. Given run validity, `CEffReg Es L r P δ` and `δ.ro`,
the exit assertion holds at the entry token. For the order-based partial
rule, decision 69 requires the added assertion to ignore the lockset. -/
theorem scRuns_roInv (hW : NomSepAlg.W1 𝔸 W) : (scRuns T).RoInv Es := by
  intro Γ ξ l L P F' F r δ hv he hro φ
  rw [scRuns_validReg] at hv ⊢
  rintro γ q ⟨q₁, f, ⟨hP, hF'⟩, hf, hj⟩ D hγ hq
  have h₁ := (supp_left_of_join hW hj).trans hq
  have hr := validRuns_ro_frame hW (hv γ q₁ hP D hγ h₁)
    (he .ro hro γ q₁ hP D hγ h₁) h₁ hj.1
  refine hr.conseq ?_ (fun _ => subset_rfl)
  rintro K y ⟨_, hy, hL, _⟩
  obtain ⟨O, hO⟩ := q.2.exists_set
  refine ⟨O, ?_⟩
  rw [hy, hO, LTyR.at_seq, LTyR.at_star, LTyR.at_and]
  exact ⟨q₁, f, ⟨hL, hF'⟩, hf, hj⟩

/-- Direct soundness at the moded run relation with `roInv` available.
Only typing-side effect equality is excluded. -/
theorem semIn_runs (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) :
    j.SemIn (scRunsSafety hE hI hW hL hS) (fun _ => EqSem.ofSafe T hE hW) Es := by
  exact CDerOn.soundRuns (fun _ => EqSem.ofSafe T hE hW) hE hI hW hL hS hG
    (fun b _ => EqSem.ofSafe_sat hE hW Es b) (fun h => (h.elim hR hR').elim)
    (fun _ _ => EqSem.ofSafe_detSound hE hW Es) (fun _ _ => EqSem.ofSafe_unif hE hW)
    (fun _ _ => EqSem.Unif.unifN (EqSem.ofSafe_unif hE hW)) (fun _ _ => scRuns_roInv hW)
    (fun h => (h.elim hR hR').elim) h

/-- A typed region in either mode is valid on runs and satisfies its effect.
The partial case uses the run relation throughout the typing proof. -/
theorem reg_validRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) :
    (scRuns T).ValidReg L r P ∧ CEffReg Es L r P (𝓔.fx ε) := by
  obtain ⟨hv, he⟩ := semIn_runs hE hI hW hL hS hG hR hR' h
  refine ⟨?_, he⟩
  cases μ with
  | part => exact hv
  | tot => exact (scRunsSafety hE hI hW hL hS).forgetReg hv

/-- The corresponding typing result for a label term, at every input exit. -/
theorem lab_validRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (hG : EffGens Es Sg 𝓔) (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)
    {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) :
    (scRuns T).ValidLab L t M ∧ CEffLab Es L t M := by
  obtain ⟨hv, he⟩ := semIn_runs hE hI hW hL hS hG hR hR' h
  refine ⟨?_, he⟩
  cases μ with
  | part => exact hv
  | tot => exact (scRunsSafety hE hI hW hL hS).forgetLab hv

/-- A judgement already sound in SC has its meaning at the run relation.
Composing with `CDerOn.sound` allows typing-side effect equality under
that theorem's equality hypotheses, without a converse from runs to SC. -/
theorem semIn_runs_of_sem (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hS : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {E : Bool → EqSem T}
    {j : CJudg T 𝓔} (h : j.Sem E Es) :
    j.SemIn (scRunsSafety hE hI hW hL hS) E Es := by
  cases j with
  | reg μ L r P ε =>
    cases μ with
    | part => exact ⟨fun γ => scPart_validAt_runs (h.1 γ), h.2⟩
    | tot => exact h
  | lab μ L t M =>
    cases μ with
    | part => exact ⟨fun γ e => scPart_validAt_runs (h.1 γ e), h.2⟩
    | tot => exact h
  | eqReg => exact fun _ => h
  | eqLab => exact fun _ => h

end SSA.RunInvariance.Proofs
