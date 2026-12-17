module

import Silmaril.SSA.SignatureRestriction.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.Eff.Thms

/-! A derivation in the strict restriction of Neel Krishnaswami's standard SC heap. -/

open SSA SSA.Designated.Ref SSA.Designated.SC
open SSA.SignatureRestriction SSA.SignatureRestriction.Coins
open scoped SSA.ProdAlg

local notation "p" => restriction (B := baseDes) merge heap rfl rfl
local notation "G" => Designated.SC.Std.eff ℕ
local notation "specs" => Designated.SC.Std.specs ℕ

private def ghosts : SignatureTransport.Restriction.GhostSort (h := merge) (N := thrDes) std (specs).lift where
  sort _ := .unit
  eqn _ := rfl

example (k : Bool) : ((strictSpecs (N := thrDes) p std ghosts).sp k).Valid ((specs).fresh (merge.eop k)) :=
  strict_valid (N := thrDes) p std ghosts Designated.SC.Std.specs_valid k

example : ((p).effects (N := thrDes) std G).ActValid :=
  strict_actValid (N := thrDes) p std G (Designated.SC.Std.eff_actValid ℕ)

-- The typed first projection reduces to the exit label. Both flags
-- and either interpretation of the outer equations are permitted.
private def rules (_ : Bool) (r : SSA.Ref.CRuleD16) : Prop :=
  r = .stoup ∨ r = .pair ∨ r = .fst ∨ r = .andBeta1

local notation "E" => SignatureTransport.Restriction.effects (N := thrDes) p std G

private noncomputable def project (b : Bool) : CJudg thr E :=
  .eqLab (ξ := .nil) b exits (.fst (.pair .stoup .stoup)) .stoup exits

local notation "e₀" => equivariant (B := baseDes) merge heap rfl rfl SSA.Std.equivariantD16
local notation "i₀" => noInvent (B := baseDes) merge heap rfl rfl SSA.Std.noInventD16
local notation "l₀" => localActions (B := baseDes) merge heap rfl rfl SSA.Std.localActD16
local notation "a" => SignatureTransport.Restriction.annotations (N := thrDes) p std

example (runs b : Bool) :
    let src := EqSem.pick (EqSem.pool thr e₀ i₀ Heap.w1 l₀) (EqSem.poolR thr e₀ i₀ Heap.w1 l₀) runs
    let dst := EqSem.pick (EqSem.pool std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16)
      (EqSem.poolR std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16) runs
    (project b).Sem ((EqSem.ofTEq thr e₀ i₀ Heap.w1).pick src) (EffSem.std e₀ i₀ Heap.w1 l₀) ∧
      ((a).image (H := G) id (project b)).Sem
        ((EqSem.ofTEq std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1).pick dst)
        (EffSem.std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16) := by
  let Ay : CAx std := fun _ _ _ _ => False
  have hs : Lockset.Ref.CDerOn ((p).specs (N := thrDes) std ghosts) E ((p).axioms (N := thrDes) std Ay) rules
      (.lab (ξ := .nil) .part exits .stoup exits) := .stoup (by simp [rules]) .part
  have hd : Lockset.Ref.CDerOn ((p).specs (N := thrDes) std ghosts) E ((p).axioms (N := thrDes) std Ay) rules (project b) :=
    .andBeta1 (by simp [rules]) (.fst (by simp [rules]) .part (.pair (by simp [rules]) .part hs hs)) hs
  exact strict_sem (N := thrDes) p std ghosts G Ay SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 Designated.SC.Std.specs_valid (Designated.SC.Std.eff_actValid ℕ) runs
    (by simp [rules]) (by simp [rules]) (by simp [rules]) (by simp [rules]) hd
