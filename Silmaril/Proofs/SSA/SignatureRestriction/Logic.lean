module

public import Silmaril.SSA.SignatureRestriction.SC.Thms
public import Silmaril.SSA.SignatureRestriction.Specification.Thms
public import Silmaril.SSA.SignatureTransport.Logic.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EffStd.Thms

/-! Transfer model obligations and apply the guarded calculus in the reduct. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref
open SSA.Ref (TyDen EnvDen rebase)

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {s t : Sig} {B : s.BaseDes} {C : t.BaseDes} {N : s.ThrDes}
  (h : Sig.Hom s t) (I : Designated.Ref.Model 𝔸 C W)
  (hf : h.eop B.flip.op = C.flip.op) (hl : h.base B.loc = C.loc)

variable (T : ThrModel I.toInterpretation (h.thr N))
  {Γ : Ctx s} {ξ : Comp Γ} {L : s.LTy} {P : s.CTy}

local notation "I₀" => reduct h I hf hl
local notation "T₀" => threads h I hf hl T

open Designated.SC
open scoped ProdAlg
open SignatureTransport (Grades argument)

local notation "p" => restriction h I hf hl
local notation "a" => annotations h I hf hl T

variable {E : CEffAlg (threads h I hf hl T)} {G : CEffAlg T}

/-- A grade bound at even one target precondition per call implies the action
predicate test. This semantic use of the bound needs no weakening rule. -/
theorem reports_of_bound (u : Grades p T E G)
    (bound : ∀ {Δ : Ctx s} k (v : Tm s .pure Δ (s.esrc k)), ∃ H : CAssn T (h.ctx Δ),
      G.le H (G.act (h.eop k) (argument h k v)) (u.grade (E.act k v))) (π : Pred) :
    Reports h I hf hl T E G π := by
  intro Δ k v hv
  obtain ⟨H, hb⟩ := bound k v
  exact ⟨_, argument h k v, G.pred_le _ H _ _ hb (u.pred hv)⟩

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ b, I.mach.LocalAct b)
  {Sg : Specs (reduct h I hf hl).toInterpretation} {Ug : Specs I.toInterpretation}
  (c : ∀ k, Contract h I hf hl (Sg.sp k) (Ug.sp (h.eop k)))
  (fr : ∀ k, Sg.fresh k → Ug.fresh (h.eop k)) (hu : ∀ j, (Ug.sp j).Valid (Ug.fresh j))

local notation "e₀" => equivariant h I hf hl hE
local notation "i₀" => noInvent h I hf hl hI
local notation "l₀" => localActions h I hf hl hL

include c fr hu in
theorem specs_valid (k : s.EOp) : (Sg.sp k).Valid (Sg.fresh k) := by
  exact spec_valid h I hf hl (c k) (fr k) (hu _)

include c fr hu in
/-- Soundness in the restricted SC model and safety of the X1 image.
This use of T1 does not require a target derivation or target axiom images. -/
theorem valid_in_reduct {Ax : CAx T₀} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hr : Reports h I hf hl T E G .ro) (hd : Reports h I hf hl T E G .det) (hg : G.ActValid)
    (nr : ¬ R false .eqEffectReg) (nl : ¬ R false .eqEffectLab)
    {j : CJudg T₀ E} (d : Lockset.Ref.CDerOn Sg.lift E Ax R j) :
    j.Valid (EffSem.std e₀ i₀ hW l₀) ∧
      ∀ u : ∀ {Δ : Ctx s}, E.E Δ → G.E (h.ctx Δ), ((a).image u j).Safe := by
  have hv := d.valid_std e₀ i₀ hW l₀ (specs_valid h I hf hl c fr hu)
    (actValid h I hf hl T hr hd hg) nr nl
  exact ⟨hv, fun u => (judgment_safe_iff h I hf hl T u j).mpr hv.1⟩

end SSA.SignatureRestriction.Proofs
