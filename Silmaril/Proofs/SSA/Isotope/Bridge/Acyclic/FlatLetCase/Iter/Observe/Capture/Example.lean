module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Capture.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Example.Thms

/-! # Proofs: a read-only capture selects the spin or the second ordered exit -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CaptureExample

open SSA.FiniteSum (append)
open ForwardExample (QOp exitD)
open ClassifyExample (unitJump)
open LetCase.Structural.Finite.Stop.PureAtom (CVal)
open Silmaril.Isotope.Semantics (BoundEnv)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem valσ_eq (ρ : BoundEnv (CVal Unit QOp) capβ) :
    valσ capβ ρ = fun _ => valTm UU (ρ 0) := by
  funext i
  fin_cases i
  rfl

theorem spec_block1 (ρ : BoundEnv (CVal Unit QOp) capβ) :
    (capG.bsubst (valσ capβ ρ)).block 1 = .case (valTm UU (ρ 0)) (.br 1 .unit) (.br 3 .unit) := by
  rw [valσ_eq]
  simp [FiniteCFG.bsubst, capG, capRow1, Flat.bsubst, LetCase.LocallyNameless.Tm.upSub]
  show (valTm UU (ρ 0)).lift = valTm UU (ρ 0)
  generalize ρ 0 = x
  rcases x with u | u <;> rfl

theorem spec_block0' (ρ : BoundEnv (CVal Unit QOp) capβ) :
    (capG'.bsubst (valσ capβ ρ)).block 0 =
      .let₁ (.op .query (.inl .unit)) (.case (valTm UU (ρ 0)) (.br 3 .unit) (.br 1 .unit)) := by
  rw [valσ_eq]
  simp [FiniteCFG.bsubst, capG', capRow0', Flat.bsubst, LetCase.LocallyNameless.Tm.upSub]
  show (valTm UU (ρ 0)).lift.lift = valTm UU (ρ 0)
  generalize ρ 0 = x
  rcases x with u | u <;> rfl

open LetIter.LocallyNameless (HasType Equiv)
open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal)

theorem cap_visible : ∀ f : QOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem cap_total (ch : Choice Unit QOp) : ChoiceTotal false ch := fun f hf => (cap_visible f hf).elim

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty Unit))

theorem spin_fwd : SilentFwd spinG capR rowSilent where
  unit _ _ := rfl
  fwd s hs := by
    fin_cases s
    · cases hs
    · exact ⟨1, .unit, rfl, rfl⟩

theorem exit_fwd : SilentFwd exitG capR rowSilent where
  unit _ _ := rfl
  fwd s hs := by
    fin_cases s
    · cases hs
    · exact ⟨3, .unit, rfl, rfl⟩

theorem qExit_fwd : SilentFwd qExitG capR rowSilent where
  unit _ _ := rfl
  fwd s hs := by
    fin_cases s
    · cases hs
    · exact ⟨1, .unit, rfl, rfl⟩

theorem visible_row0 {G : FiniteCFG QOp 2 2 0} (h0 : oneRequestBlock (G.block 0) = true) :
    ∀ j, rowSilent j = false → oneRequestBlock (G.block j) = true := by
  intro j hj
  fin_cases j
  · exact h0
  · cases hj

/-- The certificate after `κ = inl` in `capG`, or `κ = inr` in `capG'`. -/
def certSpin : ClassCert Unit QOp (false : Bool) exitD where
  rows := 2
  g := spinG
  R := capR
  w := spinGW
  silent := rowSilent
  spin := 1
  fwd := spin_fwd
  hspin := fun _ _ => rfl
  enum := fun _ => .unit
  visible := visible_row0 rfl
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  hi := by decide
  hv := rfl
  da := .unit
  val := PUnit.unit
  ha := fun _ => rfl

/-- The certificate after `κ = inr` in `capG`. Nothing diverges. -/
def certExit : ClassCert Unit QOp (false : Bool) exitD where
  rows := 2
  g := exitG
  R := capR
  w := exitGW
  silent := rowSilent
  spin := 1
  fwd := exit_fwd
  hspin := fun c h => by
    revert h
    fin_cases c <;> decide
  enum := fun _ => .unit
  visible := visible_row0 rfl
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  hi := by decide
  hv := rfl
  da := .unit
  val := PUnit.unit
  ha := fun _ => rfl

/-- The certificate after `κ = inl` in `capG'`. -/
def certX : ClassCert Unit QOp (false : Bool) exitD where
  rows := 2
  g := qExitG
  R := capR
  w := qExitGW
  silent := rowSilent
  spin := 1
  fwd := qExit_fwd
  hspin := fun _ _ => rfl
  enum := fun _ => .unit
  visible := visible_row0 rfl
  entryRow := 0
  entryArg := .unit
  hentry := rfl
  hi := by decide
  hv := rfl
  da := .unit
  val := PUnit.unit
  ha := fun _ => rfl

/-- The certificates of `capG`, chosen by the capture. -/
def capC (ρ : BoundEnv (CVal Unit QOp) capβ) : ClassCert Unit QOp (false : Bool) exitD :=
  Sum.elim (fun _ => certSpin) (fun _ => certExit) (ρ 0)

/-- The certificates of `capG'`, chosen by the capture. -/
def capC' (ρ : BoundEnv (CVal Unit QOp) capβ) : ClassCert Unit QOp (false : Bool) exitD :=
  Sum.elim (fun _ => certX) (fun _ => certSpin) (ρ 0)

theorem capβ_enum : ∀ i, IsEnum (capβ.get i) := fun i => by
  fin_cases i
  exact .coprod .unit .unit

/-- `case (inl ()) l r` reduces to `l`: `caseBeta`, then `letBeta`. -/
theorem case_inl_unit {m : Nat} {γ : BoundCtx (Ty Unit) m} {l r : Flat QOp (2 + 2) (m + 1)}
    (wl : Body QOp (append capR exitD) (γ.snoc Un) l) (wr : Body QOp (append capR exitD) (γ.snoc Un) r)
    (l₁ : Flat QOp (2 + 2) m) (hl : Equiv (false : Bool) Γ₀ γ (.let₁ .unit (flatTm l)) (flatTm l₁)
      (flatTy capR exitD)) :
    Equiv (false : Bool) Γ₀ γ (flatTm (.case (.inl .unit) l r : Flat QOp (2 + 2) m)) (flatTm l₁) (flatTy capR exitD) :=
  (Equiv.caseBetaL (pureEff := (false : Bool)) (B := Un) (.unit : HasType QOp Γ₀ γ .unit Un)
    wl.iterD.toHasType wr.iterD.toHasType).trans hl

theorem case_inr_unit {m : Nat} {γ : BoundCtx (Ty Unit) m} {l r : Flat QOp (2 + 2) (m + 1)}
    (wl : Body QOp (append capR exitD) (γ.snoc Un) l) (wr : Body QOp (append capR exitD) (γ.snoc Un) r)
    (r₁ : Flat QOp (2 + 2) m) (hr : Equiv (false : Bool) Γ₀ γ (.let₁ .unit (flatTm r)) (flatTm r₁)
      (flatTy capR exitD)) :
    Equiv (false : Bool) Γ₀ γ (flatTm (.case (.inr .unit) l r : Flat QOp (2 + 2) m)) (flatTm r₁) (flatTy capR exitD) :=
  (Equiv.caseBetaR (pureEff := (false : Bool)) (A := Un) (.unit : HasType QOp Γ₀ γ .unit Un)
    wl.iterD.toHasType wr.iterD.toHasType).trans hr

theorem let_unit_br {m : Nat} {γ : BoundCtx (Ty Unit) m} (t : Fin (2 + 2)) (h : append capR exitD t = Un) :
    Equiv (false : Bool) Γ₀ γ (.let₁ .unit (flatTm (.br t .unit : Flat QOp (2 + 2) (m + 1))))
      (flatTm (.br t .unit : Flat QOp (2 + 2) m)) (flatTy capR exitD) := by
  have e := Equiv.letBeta (pureEff := (false : Bool)) .unit .unit (unitJump (γ := γ.snoc Un) capR t h).iterD.toHasType
  have hi : (flatTm (.br t .unit : Flat QOp (2 + 2) (m + 1))).instantiate .unit =
      flatTm (.br t .unit : Flat QOp (2 + 2) m) := by
    clear e h
    fin_cases t <;> rfl
  rw [hi] at e
  exact e

open LambdaSSA.Region (packedExitType)

local notation "PE" => packedExitType (List.ofFn exitD)

/-- **`capG`, specialized and normalized, is its certificate.** -/
theorem capHC (ρ : BoundEnv (CVal Unit QOp) capβ) :
    Equiv (false : Bool) Γ₀ BoundCtx.nil (graphTm (capG.bsubst (valσ capβ ρ)) capR)
      (graphTm (capC ρ).g (capC ρ).R) PE := by
  have h1 := spec_block1 ρ
  rcases hρ : ρ 0 with u | u
  · have e : capC ρ = certSpin := by simp [capC, hρ]
    rw [e]
    refine graphTm_block_congr' (capW.bsubst (valDS capβ capβ_enum ρ)) rfl fun k => ?_
    by_cases hk : k = 0
    · subst hk
      exact .refl qSpin0W.iterD.toHasType
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [h1, hρ]
      exact case_inl_unit (unitJump capR 1 rfl) (unitJump capR 3 rfl) _ (let_unit_br 1 rfl)
  · have e : capC ρ = certExit := by simp [capC, hρ]
    rw [e]
    refine graphTm_block_congr' (capW.bsubst (valDS capβ capβ_enum ρ)) rfl fun k => ?_
    by_cases hk : k = 0
    · subst hk
      exact .refl qSpin0W.iterD.toHasType
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [h1, hρ]
      exact case_inr_unit (unitJump capR 1 rfl) (unitJump capR 3 rfl) _ (let_unit_br 3 rfl)

/-- **`capG'`, specialized and normalized, is its certificate.** -/
theorem capHC' (ρ : BoundEnv (CVal Unit QOp) capβ) :
    Equiv (false : Bool) Γ₀ BoundCtx.nil (graphTm (capG'.bsubst (valσ capβ ρ)) capR)
      (graphTm (capC' ρ).g (capC' ρ).R) PE := by
  have h0 := spec_block0' ρ
  have hq : HasType QOp Γ₀ ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
      (Morphism.CaseIter.embed (.op .query (.inl .unit) : LetCase.LocallyNameless.Tm Empty QOp 1)) UU :=
    Morphism.CaseIter.embed_hasType (.op (.inl .unit))
  rcases hρ : ρ 0 with u | u
  · have e : capC' ρ = certX := by simp [capC', hρ]
    rw [e]
    refine graphTm_block_congr' (capW'.bsubst (valDS capβ capβ_enum ρ)) rfl fun k => ?_
    by_cases hk : k = 0
    · subst hk
      rw [h0, hρ]
      exact .let₁ (.refl hq) (case_inl_unit (unitJump capR 3 rfl) (unitJump capR 1 rfl) _ (let_unit_br 3 rfl))
    · have hk1 : k = 1 := by omega
      subst hk1
      exact .refl (unitJump capR 1 rfl).iterD.toHasType
  · have e : capC' ρ = certSpin := by simp [capC', hρ]
    rw [e]
    refine graphTm_block_congr' (capW'.bsubst (valDS capβ capβ_enum ρ)) rfl fun k => ?_
    by_cases hk : k = 0
    · subst hk
      rw [h0, hρ]
      exact .let₁ (.refl hq) (case_inr_unit (unitJump capR 3 rfl) (unitJump capR 1 rfl) _ (let_unit_br 1 rfl))
    · have hk1 : k = 1 := by omega
      subst hk1
      exact .refl (unitJump capR 1 rfl).iterD.toHasType

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CCall CEvent CObs choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)
open SpinExample (argL)
open PruneExample (mrun_unitJump_local' mrun_unitJump_exit')

local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

/-- **The converse, instantiated** on the two capture-routed programs. -/
theorem cap_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase capW.typed) (FiniteCFG.HasType.erase capW'.typed) ↔
      ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QOp) capβ,
        obs PE ((region (choicePrimitive false ch) (encEnv ρ) capG.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv ρ) capG'.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) :=
  Witness.regionValidity_iff_obs_capture cap_visible capW capW' _ _ capβ_enum capC capC' capHC capHC'

/-- The valuation `κ = inl ()`. -/
def ρL : BoundEnv (CVal Unit QOp) capβ :=
  Fin.cases (motive := fun i => CVal Unit QOp (capβ.get i)) (Sum.inl PUnit.unit) (fun j => j.elim0)

/-- The exchange `query(inl ()) ↦ inl ()`. -/
abbrev eL : CEvent Unit QOp :=
  ⟨QOp.query, argL, (Sum.inl PUnit.unit : CVal Unit QOp (instrTrg (τ := Ty Unit) QOp.query))⟩

theorem spinG_rows : SpinRowsSyn spinG rowSilent := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · fin_cases j
    · rfl
    · cases hj
  · fin_cases j
    · cases hj
    · exact ⟨1, .unit, rfl, rfl, rfl⟩

theorem qExitG_rows : SpinRowsSyn qExitG rowSilent := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · fin_cases j
    · rfl
    · cases hj
  · fin_cases j
    · cases hj
    · exact ⟨1, .unit, rfl, rfl, rfl⟩

/-- After the request, `spinG` never exits. -/
theorem qSpin0_no_exit (ch : Choice Unit QOp) (b : CVal Unit QOp PE) :
    ((Except.ok (Sum.inl b : CVal Unit QOp (flatTy capR exitD)), FreeMonoid.of eL) :
        Except (CCall Unit QOp) (CVal Unit QOp (flatTy capR exitD)) × FreeMonoid (CEvent Unit QOp)) ∉
      (mrun (choiceModel false ch) qSpin0W.letD (env₀.snoc PUnit.unit)).outcomes := by
  simp only [mrun, qSpin0W, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rw [eval_visible' cap_visible]
  intro hm
  rcases (mem_pending_bind' (c := (⟨QOp.query, argL⟩ : CCall Unit QOp)) _ _ _).mp hm with ⟨he, -⟩ | ⟨y, v, hv, hw⟩
  · cases he
  · obtain ⟨-, rfl⟩ := (of_eq_of_mul_iff' _ _ _).mp hw
    obtain ⟨s', hs'⟩ := mrun_unitJump_local' (n := 2) capR 1 rfl (by decide) (choiceModel false ch)
      (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := Un) (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil) PUnit.unit) y)
    simp only [mrun] at hs'
    rw [hs'] at hv
    have hv' : ((Except.ok (Sum.inl b : CVal Unit QOp (flatTy capR exitD)), (1 : FreeMonoid (CEvent Unit QOp))) :
        Except (CCall Unit QOp) (CVal Unit QOp (flatTy capR exitD)) × FreeMonoid (CEvent Unit QOp)) =
        (Except.ok (Sum.inr s'), 1) := hv
    simp at hv'

/-- After the request, `qExitG` exits. -/
theorem qExit0_exit (ch : Choice Unit QOp) :
    ∃ b : CVal Unit QOp PE, ((Except.ok (Sum.inl b : CVal Unit QOp (flatTy capR exitD)), FreeMonoid.of eL) :
        Except (CCall Unit QOp) (CVal Unit QOp (flatTy capR exitD)) × FreeMonoid (CEvent Unit QOp)) ∈
      (mrun (choiceModel false ch) qExit0W.letD (env₀.snoc PUnit.unit)).outcomes := by
  obtain ⟨b, hb⟩ := mrun_unitJump_exit' (n := 2) capR 3 rfl (by decide) (choiceModel false ch)
    (BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := Un) (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil) PUnit.unit)
      (Sum.inl PUnit.unit))
  refine ⟨b, ?_⟩
  simp only [mrun, qExit0W, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rw [eval_visible' cap_visible]
  refine (mem_pending_bind' (c := (⟨QOp.query, argL⟩ : CCall Unit QOp)) _ _ _).mpr
    (Or.inr ⟨Sum.inl PUnit.unit, 1, ?_, (mul_one _).symm⟩)
  simp only [mrun] at hb
  rw [hb]
  rfl

/-- Observations of a capture-routed program at a valuation are those of
its certificate. -/
theorem obs_cert {blocks : Nat} {G : FiniteCFG QOp blocks 2 1} {RG : Fin blocks → Ty Unit}
    (wG : Witness G capβ RG exitD) (C : BoundEnv (CVal Unit QOp) capβ → ClassCert Unit QOp (false : Bool) exitD)
    (hC : ∀ ρ, Equiv (false : Bool) Γ₀ BoundCtx.nil (graphTm (G.bsubst (valσ capβ ρ)) RG)
      (graphTm (C ρ).g (C ρ).R) PE) (ch : Choice Unit QOp) (ρ : BoundEnv (CVal Unit QOp) capβ) :
    obs PE ((region (choicePrimitive false ch) (encEnv ρ) G.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        (C ρ).g.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  (obs_specialize' (cap_total ch) wG capβ_enum ρ).symm.trans
    ((wG.bsubst (valDS capβ capβ_enum ρ)).region_obs_eq_of_abortEquiv (cap_total ch) (C ρ).w (.equiv (hC ρ)) env₀)

/-- **The capture selects the spin or the second ordered exit, and the two
programs make the opposite selection**: they are not valid. -/
theorem cap_invalid :
    ¬ RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase capW.typed)
      (FiniteCFG.HasType.erase capW'.typed) := by
  intro hv
  let ch₀ : Choice Unit QOp := fun _ _ => none
  have h := cap_iff.mp hv ch₀ (cap_total ch₀) ρL
  rw [obs_cert capW capC capHC, obs_cert capW' capC' capHC'] at h
  obtain ⟨b, hb⟩ := qExit0_exit ch₀
  have hm := (Witness.region_exit_one_iff (cap_total ch₀) qExitGW (SpinRowsSyn.spinRows' cap_visible qExitGW qExitG_rows)
    (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl) b eL).mpr (by exact hb)
  change _ ∈ obs PE ((region (choicePrimitive false ch₀) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
    qExitG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) at hm
  change obs PE ((region (choicePrimitive false ch₀) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
    spinG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) = obs PE
      ((region (choicePrimitive false ch₀) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        qExitG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) at h
  rw [← h, Witness.region_exit_one_iff (cap_total ch₀) spinGW (SpinRowsSyn.spinRows' cap_visible spinGW spinG_rows)
    (i := 0) (a := .unit) rfl (by decide) .unit (v := ()) (fun _ => rfl)] at hm
  exact qSpin0_no_exit ch₀ b hm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CaptureExample
