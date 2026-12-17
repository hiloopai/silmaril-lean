module

public import Silmaril.SSA.RunEffects.ExitTags.Thms
public import Silmaril.SSA.Refinement.Outer.Progress.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.Conc.EffSafe.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffStd.Thms
import Silmaril.Proofs.SSA.RunEffects.SegmentBridge

/-!
# From standard segment predicates to effects on runs

Silmaril proves (E5) of **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.2. The predicates
of the standard segment interpretation suffice. No converse or
transfer for an arbitrary interpretation of the predicates is assumed.
-/

public section

namespace SSA.RunEffects.Reserved

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {μ : Mode} {L L' : LTyR T.parts Γ l} {N : LTyR T.parts Γ k}
  {r r' : CTm T Γ ξ l .reg} {t t' : CTm T Γ ξ l (.lab k)} {P : CAssn T Γ}
  {δ δ' : Fx} {π : Pred} {γ : I.env Γ} {D : Finset A} {q : LPart A W T.Fml}
  {c d : T.Tr (I.lab l)}

  {he : I.mach.Equivariant} {hi : I.mach.NoInvent} {hw : NomSepAlg.W1 A W}
  {hl : ∀ a, I.mach.LocalAct a} (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
include h0

/-- In fact the segment witness needs no additional reserved names. -/
theorem fixed_of_segments (known : supp q.1 ⊆ D)
    (h : EffAt (EffSem.std he hi hw hl) π L γ D c q) : At π L γ D c q :=
  Proofs.segment_at h0 known h

theorem EffAtR.of_segments (known : supp q.1 ⊆ D)
    (h : EffAt (EffSem.std he hi hw hl) π L γ D c q) : EffAtR π L D c q :=
  EffAtR.of_fixed (fixed_of_segments h0 known h)

theorem CEffReg.of_segments (h : Designated.SC.CEffReg (EffSem.std he hi hw hl) L r P δ) :
    CEffReg L r P δ :=
  fun π hp γ q hq D hd hk => EffAtR.of_segments h0 hk (h π hp γ q hq D hd hk)

theorem CEffLab.of_segments (h : Designated.SC.CEffLab (EffSem.std he hi hw hl) L t N) :
    CEffLab L t N :=
  fun π γ e hp q hq D hd hk => EffAtR.of_segments h0 hk (h π γ e hp q hq D hd hk)

/-- Any semantically valid SC typing in either mode migrates. This also
applies to the output of an earlier soundness theorem under its hypotheses. -/
theorem Typed.of_segments {𝓔 : CEffAlg T} {j : CJudg T 𝓔}
    (ty : j.IsTy) (h : j.Valid (EffSem.std he hi hw hl)) : Typed j :=
  Proofs.typed_segment h0 ty h

include he hi hw hl in
/-- Migrate the guarded historical derivation without assuming any equation
laws. These are exactly the two outer exclusions of `CDerOn.valid_std`. -/
theorem Typed.of_derivation {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
    {R : Bool → SSA.Ref.CRuleD16 → Prop} {j : CJudg T 𝓔}
    (valid : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (gens : 𝓔.ActValid)
    (reg : ¬ R false .eqEffectReg) (lab : ¬ R false .eqEffectLab) (ty : j.IsTy)
    (h : CDerOn Sg 𝓔 Ax R j) : Typed j :=
  Typed.of_segments h0 ty (CDerOn.valid_std he hi hw hl valid gens reg lab h)

end SSA.RunEffects.Reserved
