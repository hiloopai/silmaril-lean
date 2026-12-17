module

public import Silmaril.SSA.SignatureRestriction.Example.Defs
public import Silmaril.SSA.SignatureRestriction.SC.Thms

/-! Concrete checks on the standard heap and the observation policy. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom Designated.Ref Designated.SC Coins
open scoped ProdAlg

local notation "mapped" => term (B := baseDes) (N := thrDes) merge heap rfl rfl std

theorem different : coin false ≠ coin true := by
  intro e
  cases e

theorem same_image : mapped (coin false) = mapped (coin true) := by
  simp only [coin, term, SignatureTransport.Annotations.term]
  rfl

theorem coins_equal : PoolEqAt (coin false) (coin true) .emp := by
  apply (poolEqAt_iff (N := thrDes) (B := baseDes) merge heap rfl rfl std _ _ _).mp
  erw [same_image, poolEqAt_iff_le]
  exact ⟨PoolLeAt.refl _ _, PoolLeAt.refl _ _⟩

private theorem flip_den (γ : model.env []) :
    (coin false).den γ = Tree.thrF (Tree.op model.flipS.ch) := by
  simp only [coin, CTm.den]
  refine Eq.trans ?_ (Tree.bind_ret (Tree.thrF (Tree.op model.flipS.ch)))
  apply congrArg (Tree.bind _)
  funext a
  exact congrArg Tree.ret (model.val_lg_z .nil γ a)

theorem coin_valid : CValidReg exits (coin false) .emp := by
  intro γ q hq D _ _
  rw [flip_den]
  refine (model.flipS.safeD_flip (sem := thr.sem) (fun _ => ∅) D q.1).conseq ?_ (fun _ => subset_rfl)
  rintro _ ⟨_, p⟩ hp
  obtain rfl : p = q.1 := hp
  simp only [Assn.emp, Set.mem_singleton_iff] at hq
  subst q
  exact ⟨∅, rfl⟩

theorem coin_contract (k : Bool) : (Coins.spec k).Valid False := by
  refine spec_valid (k := k) (B := baseDes) merge heap rfl rfl ?_ id Designated.SC.Std.flipSpec_valid
  intro a b w hw
  refine ⟨PUnit.unit, hw, ?_, fun _ => subset_rfl⟩
  have hu : supp (𝔸 := ℕ) (PUnit.unit : PUnit) = ∅ :=
    Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))
  have hb : supp (𝔸 := ℕ) b = ∅ :=
    Finset.subset_empty.mp (supp_subset (by intro π _; cases b <;> rfl))
  erw [hb]
  change supp (𝔸 := ℕ) (PUnit.unit : PUnit) ∪ supp (PUnit.unit : PUnit) ∪ supp w =
    supp (PUnit.unit : PUnit) ∪ ∅ ∪ supp w
  rw [hu]

/-- The original sequential reduct alone does not preserve observation permissions. -/
theorem guard_matters :
    let raw := closedModel.restrict merge baseDes rfl rfl
    let J := reduct (B := baseDes) merge closedModel rfl rfl
    ∃ P : Fam ℕ (J.ty .unit) (Heap ℕ), raw.Observable .unit P ∧ ¬ J.Observable .unit P := by
  exact ⟨⟨fun _ => Set.univ, ∅, fun _ _ _ => Set.smul_set_univ⟩, trivial, id⟩

/-- Both coin instructions agree even as segments beside named observers. -/
theorem coins_inner : TEqAt exits (coin false) (coin true) .emp := by
  apply (teqAt_iff (N := thrDes) (B := baseDes) merge heap rfl rfl std
    SSA.Std.noInventD16 Heap.w1 _ _ _ _).mp
  erw [← same_image]
  apply (ceqReg_ofTEq_iff_teqAt SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1).mp
  exact CEqReg.refl SSA.Std.equivariantD16 Heap.w1
    ((validReg_iff (N := thrDes) (B := baseDes) merge heap rfl rfl std _ _ _).mpr coin_valid)

local notation "coinMap" => actions (B := baseDes) merge heap rfl rfl
local notation "coinReplies" => actionReplies (B := baseDes) merge heap rfl rfl
local notation "Result" => model.lab (LTy.arr (Ty.sum Ty.unit Ty.unit))

local notation "emptyPart" => (SepAlg.emp (self := NomSepAlg.toSepAlg ℕ) : Part ℕ (Heap ℕ) (SSA.Std.Fml ℕ))

local notation "T" => thrSigF ℕ (SSA.Std.Fml ℕ) model.sig
local notation "P" => (SSA.Std.Fml.mk SSA.Std.Body.emp 0 : SSA.Std.Fml ℕ)
local notation "spawn" => (ActSig.Act.mk (Sum.inr ThrKind.fork) (P, P) : ActSig.Act T)
local notation "stop" => Machine.stopTree ℕ (SSA.Std.Fml ℕ) model.sig Result

private noncomputable def afterFork (choose : ℕ → Bool) : (T).R spawn → thr.Tr Result
  | .inl i => (coin (choose i)).den PUnit.unit
  | .inr _ => stop

private theorem empty_stop (D : Finset ℕ) :
    model.Mt.SafeDRev thr.sem (fun _ => ∅) (fun _ => thr.sem P) D stop emptyPart :=
  (Machine.teq_stopRev (M := model.Mt) (sem := thr.sem) (Sp := fun _ => thr.sem P)
    (p := emptyPart) (by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset D) rfl).unfold.safe

private theorem fork_fixed (π : FinPerm ℕ) : π • spawn = spawn := rfl

private theorem coin_fixed (k : Bool) (π : FinPerm ℕ) :
    π • ((coin k).den PUnit.unit) = (coin k).den PUnit.unit := by
  apply (coin k).supports_den PUnit.unit
  have hu : supp (𝔸 := ℕ) (PUnit.unit : PUnit) = ∅ :=
    Finset.subset_empty.mp (supp_subset (fun _ _ => rfl))
  erw [hu]
  simp

private theorem fork_safe : model.Mt.SafeDRev thr.sem (fun _ => Set.univ) (fun _ => ∅) ∅
    (Tree.node spawn (afterFork fun _ => false)) emptyPart := by
  refine Machine.safeD_forkRev ?_ (Designated.SC.Std.thr_precise P) (pc := emptyPart) rfl
    (SepAlg.join_emp (self := NomSepAlg.toSepAlg ℕ) emptyPart) ?_
  · refine Pool.supports_node_fun (fun π _ => fork_fixed π) ?_ subset_rfl
    intro π hπ r
    cases r with
    | inl i => exact coin_fixed false π
    | inr u => exact (empty_stop ∅).unfold.sup π hπ
  · intro i _
    refine ⟨empty_stop _, fun pp' _ => ?_⟩
    change model.Mt.SafeDRev _ _ _ _ ((coin false).den PUnit.unit) pp'
    rw [flip_den]
    exact (model.flipS.safeD_flip (sem := thr.sem) _ _ pp').conseq
      (fun _ _ _ => Set.mem_univ _) (fun _ => subset_rfl)

private theorem switch_image :
    Tree.relabel coinMap coinReplies (Tree.node spawn (afterFork fun i => i == 0)) =
    Tree.relabel coinMap coinReplies (Tree.node spawn (afterFork fun _ => false)) := by
  erw [Tree.relabel_thr, Tree.relabel_thr]
  apply congrArg (Tree.node _)
  funext r
  cases r with
  | inr u => rfl
  | inl i =>
    simp only [afterFork]
    cases i == 0
    · rfl
    · have ht := den (N := thrDes) (B := baseDes) merge heap rfl rfl std (coin true) PUnit.unit
      have hf := den (N := thrDes) (B := baseDes) merge heap rfl rfl std (coin false) PUnit.unit
      erw [same_image] at hf
      exact ht.trans hf.symm

private theorem switch_support :
    Supports (↑({0} : Finset ℕ) : Set ℕ) (Tree.node spawn (afterFork fun i => i == 0)) := by
  refine Pool.supports_node_fun (fun π _ => fork_fixed π) ?_ subset_rfl
  intro π hπ r
  cases r with
  | inr u => exact (empty_stop {0}).unfold.sup π hπ
  | inl i =>
    have h0 := hπ 0 (Finset.mem_singleton_self 0)
    change π • ((coin (i == 0)).den PUnit.unit) = (coin (π i == 0)).den PUnit.unit
    rw [coin_fixed]
    have eq : (π i == 0) = (i == 0) := by
      by_cases hi : i = 0
      · simp [hi, h0]
      · have hn : π i ≠ 0 := fun he => hi (π.toPerm.injective (he.trans h0.symm))
        simp [hi, hn]
    rw [eq]

private theorem switch_unsupported :
    ¬ Supports (↑(∅ : Finset ℕ) : Set ℕ) (Tree.node spawn (afterFork fun i => i == 0)) := by
  intro hs
  let π := FinPerm.swap 0 1
  have h := hs π (by simp)
  rw [Tree.smul_node_fixed π (fork_fixed π)] at h
  have he := congrFun (Tree.node_inj h) (.inl 0)
  have hr : π⁻¹ • (.inl 0 : (T).Ret (.inr .fork)) = .inl 1 := by
    change Sum.inl (π⁻¹ 0) = Sum.inl 1
    simp [π]
  erw [hr] at he
  change π • ((coin false).den PUnit.unit) = (coin true).den PUnit.unit at he
  rw [coin_fixed] at he
  simp only [coin, CTm.den, Interpretation.act, actT, Tree.op] at he
  erw [Tree.thrF_node, Tree.thrF_node, Tree.bind_node, Tree.bind_node] at he
  have eq := congrArg ActSig.Act.kind (Tree.node_act_inj he)
  cases eq

/-- A fork tests its new thread id against atom zero to pick a coin.
Merging the opcodes hides that atom, so equality at the type in the image
does not imply source safety at the empty known set. -/
theorem root_support_matters :
    ∃ t : thr.Tr Result, Supports (↑({0} : Finset ℕ) : Set ℕ) t ∧
      ¬ model.Mt.SafeDRev thr.sem (fun _ => Set.univ) (fun _ => ∅) ∅ t emptyPart ∧
      heap.Mt.TEqRev std.sem (fun _ => Set.univ) (fun _ => ∅) ∅
        (Tree.relabel coinMap coinReplies t) (Tree.relabel coinMap coinReplies t) emptyPart := by
  refine ⟨Tree.node spawn (afterFork fun i => i == 0), switch_support,
    fun s => switch_unsupported s.unfold.sup, ?_⟩
  rw [switch_image]
  apply Machine.TEqRev.refl (Model.mt_noInvent SSA.Std.noInventD16 Heap.w1) Heap.w1
    monotone_const monotone_const (by rw [NomSepAlg.supp_emp])
  apply safe coinReplies
  erw [← threadMachine (B := baseDes) merge heap rfl rfl]
  exact fork_safe

end SSA.SignatureRestriction.Proofs
