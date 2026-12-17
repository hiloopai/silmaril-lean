module

import Silmaril.SSA.SignatureRestriction.RunOrder.Strict.Thms
import Silmaril.SSA.SignatureRestriction.Example.Thms
import Silmaril.SSA.SignatureRestriction.RunOrder.ContextsPlus.Thms
import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Standard.Thms

/-! The revised outer law creating and destroying a fresh lock, under a contraction. -/

open SSA SSA.Designated.Ref SSA.Designated.SC
open SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open SSA.RunOrder.Ref (CDerOn)
open scoped SSA.ProdAlg

noncomputable section

local notation "p" => restriction (B := baseDes) merge heap rfl rfl
local notation "G" => Designated.SC.Std.eff ℕ
local notation "Ay" => Designated.SC.Std.ax ℕ
local notation "specs" => Designated.SC.Std.specs ℕ
local notation "E" => SignatureTransport.Restriction.effects (N := thrDes) p std G
local notation "a" => SignatureTransport.Restriction.annotations (N := thrDes) p std

private def ghosts : SignatureTransport.Restriction.GhostSort (h := merge) (N := thrDes) std (specs).lift where
  sort _ := .unit
  eqn _ := rfl

private def rules (b : Bool) (c : SSA.Ref.CRuleD16) : Prop :=
  c = .stoup ∨ c = .app ∨ c = .newlock ∨ c = .destroy ∨ (b = true ∧ c = .law)

private abbrev Der := CDerOn ((p).specs (N := thrDes) std ghosts) E ((p).axioms (N := thrDes) std Ay) rules

private def inv {Γ : Ctx sig} : FmlIn thr Γ where
  «at» _ := ⟨.emp, 0⟩
  at_smul _ _ := rfl
  lv := 0
  lvl_at _ := rfl

private def preL {Γ : Ctx sig} : CAssn thr Γ := inv.assn.star .emp
private def result {Γ : Ctx sig} : LTyR thr.parts Γ (.arr .unit) := .arr .unit preL Fx.one
private def done {Γ : Ctx sig} {ξ : Comp Γ} : CTm thr Γ ξ (.arr .unit) .reg :=
  .app .stoup .unit
private def roundTrip : CTm thr [] .nil (.arr .unit) .reg :=
  .newlock inv (.destroy (.var .z) done.wk)

private theorem jump {Γ : Ctx sig} {ξ : Comp Γ} :
    Der (.reg .part result (done (ξ := ξ)) preL Fx.one) := by
  have hs : Der (.lab (ξ := ξ) .part result .stoup result) := .stoup (by simp [rules]) .part
  exact .app (by simp [rules]) .part hs .unit (Fx.one_le _)

private theorem left :
    Der (.reg .part result roundTrip preL (Fx.nbOnly.both (Fx.nbOnly.both Fx.one))) := by
  unfold Der roundTrip preL
  refine .newlock (rules := rules) (𝓔 := E) (R := inv) (F := .emp) (ε := Fx.nbOnly.both Fx.one) (by simp [rules]) .part
    (fun _ _ => Designated.SC.Std.thr_precise _) (by simp) ?_
  exact .destroy (rules := rules) (𝓔 := E) (R := inv.wk) (F := .emp) (ε := Fx.one) (by simp [rules]) .part jump

private def equation : CJudg thr E := .eqReg true result roundTrip done preL

private theorem derivation : Der equation :=
  .law (by simp [rules]) (.newlockDestroy inv done) (fun _ h => h) left jump

example : CDerOn (specs).lift G Ay rules ((a).image id equation) :=
  (p).transportRun (N := thrDes) std ghosts G Ay rules derivation

local notation "e₀" => equivariant (B := baseDes) merge heap rfl rfl SSA.Std.equivariantD16
local notation "i₀" => noInvent (B := baseDes) merge heap rfl rfl SSA.Std.noInventD16
local notation "l₀" => localActions (B := baseDes) merge heap rfl rfl SSA.Std.localActD16

-- The revised table is available even though its historical counterpart fails on this target.
private theorem sound : CValidReg result roundTrip preL ∧ CValidReg result (done (ξ := .nil)) preL ∧
    PoolEqAtR roundTrip done preL ∧
    PoolEqAtR ((a).term roundTrip) ((a).term done) ((a).assn preL) := by
  obtain ⟨x, y⟩ := Revised.strict_sem (N := thrDes) p std ghosts G Ay SSA.Std.equivariantD16
    SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 Designated.SC.Std.specs_valid
    (Designated.SC.Std.eff_actValid ℕ) (by simp [rules]) (fun _ => RunOrder.SC.Std.sat_poolEq_proved)
    (by simp [rules]) (by simp [rules]) derivation
  obtain ⟨hr, hu, he⟩ := (ceqReg_poolR_iff e₀ i₀ Heap.w1 l₀).mp x
  exact ⟨hr, hu, he,
    ((ceqReg_poolR_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16).mp y).2.2⟩

-- Even contexts using heap operations absent from the source cannot distinguish the two images.
example : (Viewed.restricted p (RAV.overT ℕ)).CtxEq thr.sem (regTy result preL) ∅
      (regFill roundTrip) (regFill (done (ξ := .nil))) ∧
    (RAV.overT ℕ).CtxEq std.sem (regTy ((a).label result) ((a).assn preL)) ∅
      (regFill ((a).term roundTrip)) (regFill ((a).term (done (ξ := .nil)))) :=
  Revised.ra_contexts (N := thrDes) p std (RAV.overT ℕ) sound.1 sound.2.1 sound.2.2.1

-- With I0 on the target, neither language can distinguish possible deadlock either.
open Refinement.ClosedOverPlus in
example : CtxEq (Viewed.restricted p (RAV.overT ℕ)) thr.sem (regTy result preL) ∅
      (regFill roundTrip) (regFill (done (ξ := .nil))) ∧
    CtxEq (RAV.overT ℕ) std.sem (regTy ((a).label result) ((a).assn preL)) ∅
      (regFill ((a).term roundTrip)) (regFill ((a).term (done (ξ := .nil)))) :=
  Revised.ra_contexts_eq_plus (N := thrDes) p std (RAV.overT ℕ) Designated.SC.Std.not_blocked
    sound.1 sound.2.1 sound.2.2.1

end
