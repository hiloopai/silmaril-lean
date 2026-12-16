module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EqTEqSound.Thms
public import Silmaril.SSA.SignatureRestriction.SC.Thms
public import Silmaril.SSA.SignatureRestriction.Specification.Thms
public import Silmaril.SSA.SignatureTransport.Logic.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EffStd.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.Logic

/-! Transfer model obligations and apply the guarded calculus in the reduct. -/

public section

namespace SSA.SignatureRestriction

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
    Reports h I hf hl T E G π :=
  Proofs.reports_of_bound h I hf hl T u bound π

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ b, I.mach.LocalAct b)
  {Sg : Specs (reduct h I hf hl).toInterpretation} {Ug : Specs I.toInterpretation}
  (c : ∀ k, Contract h I hf hl (Sg.sp k) (Ug.sp (h.eop k)))
  (fr : ∀ k, Sg.fresh k → Ug.fresh (h.eop k)) (hu : ∀ j, (Ug.sp j).Valid (Ug.fresh j))

local notation "e₀" => equivariant h I hf hl hE
local notation "i₀" => noInvent h I hf hl hI
local notation "l₀" => localActions h I hf hl hL

include c fr hu in
theorem specs_valid (k : s.EOp) : (Sg.sp k).Valid (Sg.fresh k) :=
  Proofs.specs_valid h I hf hl c fr hu k

include c fr hu in
/-- Soundness in the restricted SC model and safety of the X1 image.
This use of T1 does not require a target derivation or target axiom images. -/
theorem valid_in_reduct {Ax : CAx T₀} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hr : Reports h I hf hl T E G .ro) (hd : Reports h I hf hl T E G .det) (hg : G.ActValid)
    (nr : ¬ R false .eqEffectReg) (nl : ¬ R false .eqEffectLab)
    {j : CJudg T₀ E} (d : Lockset.Ref.CDerOn Sg.lift E Ax R j) :
    j.Valid (EffSem.std e₀ i₀ hW l₀) ∧
      ∀ u : ∀ {Δ : Ctx s}, E.E Δ → G.E (h.ctx Δ), ((a).image u j).Safe :=
  Proofs.valid_in_reduct h I hf hl T hE hI hW hL c fr hu hr hd hg nr nl d

local notation "sourceT" => EqSem.ofTEq T₀ e₀ i₀ hW
local notation "sourceEs" => EffSem.std e₀ i₀ hW l₀
local notation "targetT" => EqSem.ofTEq T hE hI hW
local notation "targetEs" => EffSem.std hE hI hW hL
local notation "mapR" => term h I hf hl T
local notation "mapL" => label h I hf hl T
local notation "mapP" => pre h I hf hl T

/-- Exact criterion for all inner laws. Test only the images of user axioms
with two valid sides. The built-in inner laws follow in the reduct. -/
theorem innerSat_iff (Ax : CAx T₀) :
    (sourceT).Sat sourceEs E Ax false ↔
      ∀ {Δ : Ctx s} {η : Comp Δ} {K : s.LTy} {J : LTyR (T₀).parts Δ K}
        {r u : CTm T₀ Δ η K .reg} {H : CAssn T₀ Δ}, Ax J r u H →
        CValidReg (mapL J) (mapR r) (mapP H) → CValidReg (mapL J) (mapR u) (mapP H) →
        TEqAt (mapL J) (mapR r) (mapR u) (mapP H) :=
  Proofs.innerSat_iff h I hf hl T hE hI hW hL Ax

/-- The axiom component of X1 suffices for restriction of inner law satisfaction. -/
theorem innerSat {Ax : CAx T₀} {Ay : CAx T}
    (images : ∀ {Δ : Ctx s} {η : Comp Δ} {K : s.LTy} {J : LTyR (T₀).parts Δ K}
      {r u : CTm T₀ Δ η K .reg} {H : CAssn T₀ Δ},
      Ax J r u H → Ay (mapL J) (mapR r) (mapR u) (mapP H))
    (sat : (targetT).Sat targetEs G Ay false) :
    (sourceT).Sat sourceEs E Ax false :=
  Proofs.innerSat h I hf hl T hE hI hW hL images sat

include c fr hu in
/-- Guarded T1 for arbitrary rules. Use `innerSat_iff` to check the conditional
axioms in the target. The flag-true laws need no test for typing validity. -/
theorem valid_of_innerSat {Ax : CAx T₀} {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hr : Reports h I hf hl T E G .ro) (hd : Reports h I hf hl T E G .det) (hg : G.ActValid)
    (laws : R false .law → (sourceT).Sat sourceEs E Ax false)
    {j : CJudg T₀ E} (d : Lockset.Ref.CDerOn Sg.lift E Ax R j) :
    j.Valid sourceEs ∧ ∀ u : ∀ {Δ : Ctx s}, E.E Δ → G.E (h.ctx Δ), ((a).image u j).Safe :=
  Proofs.valid_of_innerSat h I hf hl T hE hI hW hL c fr hu hr hd hg laws d

end SSA.SignatureRestriction
