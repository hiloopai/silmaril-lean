module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Erasure
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Defs
public import Silmaril.SSA.HavocResponse.Free.Defs
import Silmaril.SSA.OuterSoundness.Sound
import Silmaril.SSA.HavocResponse.Thms

/-! # Compare the reset and bare removal with the original moving frames -/

public section
noncomputable section

namespace SSA.UnboundedRemoval.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {ε : Fx}

variable {s : CTm (thr 𝔸) Γ k .reg}

open Nom SepAlg
local notation "I" => model 𝔸

private theorem agrees (hd : PrecisePart Q) :
    AgreeAt (CTm.havoc Q (remove Q s)) (remove Q s) ((liftA T Q).star F) := by
  intro γ q hq n hD hpD
  let U := (Q.wk (A := .unit)).fam γ
  let x : (I).T PUnit := Tree.bind ((I).exhale .unit U) fun _ => Tree.ret PUnit.unit
  let y : (I).T PUnit := Tree.bind ((I).exhale .unit U) fun _ =>
    Tree.bind ((I).inhale .unit U) fun _ => x
  let k := (CTm.lam (s.wk (A := .unit))).den γ
  have hu : supp (𝔸 := 𝔸) PUnit.unit ⊆ n := by
    rw [supp_punit]
    exact Finset.empty_subset _
  have hU : supp U ⊆ n := ((Q.wk (A := .unit)).supp_fam γ).trans hD
  have h : (remove Q s).den γ = Tree.bind x.thrF k := by
    rw [remove, den_exhale]
    simp only [x, Tree.thrF_bind, Tree.bind_assoc, Tree.thrF_ret, Tree.ret_bind]
    rfl
  refine ⟨PUnit, inferInstance, y, x, k, ?_, h, ?_, ?_, funSupports_lam (s.wk (A := .unit)) γ hD, fun _ _ => ?_⟩
  · rw [den_havoc, h]
    simp only [Model.havocT, y, Tree.thrF_bind, Tree.bind_assoc]
    rfl
  · exact Machine.supports_havoc_exhale_ret (El := TyDen (base 𝔸)) (t' := .unit) (t := .unit) hU hU hu
  · exact Machine.supports_exhale_ret (El := TyDen (base 𝔸)) (t := .unit) hU hu
  · obtain ⟨p, g, hm, _, j⟩ := state_mem_star hq
    exact Machine.agreeNom_havoc_exhale (El := TyDen (base 𝔸)) (t' := .unit) (t := .unit)
      (𝓠' := U) (𝓠 := U) Std.noInvent Heap.w1 Std.w2 (fun a _ ha => ⟨a, ha⟩) (hd γ) (hd γ)
      (e := PUnit.unit) hU hU (supp_state_sub hpD) hu ⟨p, g, hm, trivial, j⟩

theorem erase_semantics (hd : PrecisePart Q) (h : D (.reg .part L s F ε)) :
    TEqAt L (CTm.havoc Q (remove Q s)) (remove Q s) ((liftA T Q).star F) ∧
      PoolEqAt (CTm.havoc Q (remove Q s)) (remove Q s) ((liftA T Q).star F) := by
  have t := remove_type hd h
  have a := (OuterSoundness.region (CDer.reflReg (b := true) (ContextsComparison.UpTo.typing closed hd t))).1
  have b := (OuterSoundness.region (CDer.reflReg (b := true) t)).1
  have w := agrees (s := s) (F := F) hd
  exact ⟨w.teqAt Std.equivariant Std.noInvent Heap.w1 (locksPrecise_of_precise thr_precise) a b,
    w.poolEqAt poolBridge_std Std.equivariant Std.noInvent Heap.w1 Std.localAct a b⟩

theorem no_test (b : Bool) : ¬ eraseTest (HavocResponse.Free.footprint 𝔸) b := by
  intro h
  have t : eraseTest (HavocResponse.Free.footprint 𝔸) true := h.thr
  apply HavocResponse.Free.not_universal 𝔸 true
  intro F k L r ε d
  exact past_of_erase (f := SEOp.free) (by intro e; cases e) (HavocResponse.Free.precise 𝔸) t d

end SSA.UnboundedRemoval.Proofs
