module

public import Silmaril.SSA.Refinement.NaturalOrder.TransferDefs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Steps
import Silmaril.SSA.Refinement.NaturalOrder.Sequence

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section

namespace SSA.Refinement.NaturalOrder

open Nom SepAlg Machine Outbox.N5
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {l : A} {P : Finset A → Set (X × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

namespace N6.Proofs

open NaturalOrder.Proofs

theorem supports_transfer {F : Std.Fml A} {r : Program A X}
    (hf : Supports (↑D : Set A) F) (hr : Supports (↑D : Set A) r) :
    Supports (↑D : Set A) (transfer F r) := by
  refine Pool.supports_node_fun ?_ ?_ (Finset.Subset.refl D)
  · exact fun π hπ => congrArg (fun f => (⟨.inr .fork, (f, f)⟩ : (Tsig).Act)) (hf π hπ)
  · intro π hπ x
    cases x with
    | inl a =>
      change π • Pool.joinN a r = Pool.joinN (π a) r
      rw [Pool.joinN, Pool.joinN, Tree.smul_node, hr π hπ]
      rfl
    | inr _ => exact Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π) π hπ

private theorem safe_transfer {F : Std.Fml A} {r : Program A X} {p : Resources A}
    (hf : Supports (↑D : Set A) F) (hp : p ∈ sem F) (hr : Supports (↑D : Set A) r)
    (h : ∀ K, D ⊆ K → ∀ q ∈ sem F, (M).SafeDRev sem P Sp K r q) :
    (M).SafeDRev sem P Sp D (transfer F r) p := by
  refine safeD_forkRev (supports_transfer hf hr) (Std.precise F) hp (join_emp p) fun a _ => ⟨?_, ?_⟩
  · exact safeD_stopRev (Tree.supports_node_const (fun _ _ => rfl) (fun π _ => Tree.smul_bot π)) hp
  · intro u hj
    have hjoin : Supports (↑(insert a D) : Set A) (Pool.joinN a r) :=
      Tree.supports_node_const (fun π hπ => congrArg (fun x => (⟨.inr .join, x⟩ : (Tsig).Act))
        (hπ a (Finset.mem_insert_self ..))) (hr.mono (Finset.coe_subset.mpr (Finset.subset_insert ..)))
    refine safeD_joinRev hjoin hj fun q hq w hw => ?_
    have he := join_func hw (join_comm (join_emp q))
    subst w
    exact h _ ((Finset.subset_insert ..).trans Finset.subset_union_left) q hq

private theorem support_test (hl : l ∈ D) : Supports (↑D : Set A) (test l) := by
  have hs : Supports (↑D : Set A) (bad l) := by
    refine Tree.supports_node_const ?_ (Tree.supports_node_const ?_ (fun π _ => Tree.smul_ret π _))
    · exact fun π hπ => congrArg (fun x => (⟨.inl (.inl Std.SEOpD16.free), x⟩ : (Tsig).Act)) (hπ l hl)
    · exact fun π hπ => congrArg (fun x => (⟨.inl (.inl Std.SEOpD16.read), x⟩ : (Tsig).Act)) (hπ l hl)
  refine Pool.supports_node_fun ?_ ?_ (Finset.Subset.refl D)
  · exact fun π hπ => congrArg (fun x => (⟨.inl (.inl Std.SEOpD16.read), x⟩ : (Tsig).Act)) (hπ l hl)
  · intro π hπ v
    change Val A at v
    change π • (if v = .num 0 then Tree.ret .unit else bad l) =
      if π • v = .num 0 then Tree.ret .unit else bad l
    cases v with
    | num n => simp only [Val.smul_num]; split <;> first | exact Tree.smul_ret π _ | exact hs π hπ
    | name x => exact hs π hπ

theorem safe_test (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => {z | z.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (test l) (part l (.num 0)) := by
  refine safe_read (support_test hl) fun _ _ _ => ?_
  exact safeD_retRev (fun π _ => Tree.smul_ret π _) rfl

theorem narrow (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => {z | z.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (transfer (zero l) (test l)) (part l (.num 0)) := by
  refine safe_transfer (fun _ hπ => congrArg zero (hπ l hl)) rfl (support_test hl) ?_
  rintro K hK _ rfl
  exact safe_test (hK hl)

theorem not_safe {Q : Finset A → Set (PUnit × Resources A)} :
    ¬ (M).SafeDRev sem Q Sp D (N6.program l) (part l (.num 0)) := by
  intro hs
  obtain ⟨prec, pc, pp, hp, hj, hf⟩ := hs.unfold.fork (occupied l) (occupied l) _ rfl
  have he := prec _ _ _ hp (show part l (.num 0) ∈ sem (occupied l) from ⟨_, rfl⟩)
    ⟨_, join_comm hj⟩ ⟨_, join_comm (join_emp _)⟩
  subst pc
  have he' := join_cancel (join_comm hj) (join_comm (join_emp _))
  subst pp
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  have hd := join_comm (join_emp (hdl (Heap A) a (occupied l)))
  have h1 := after_join ((hf a ha).2 _ hd) hd ⟨.num 1, rfl⟩ (join_comm (join_emp (part l (.num 1))))
  obtain ⟨K, hbad⟩ := after_read h1
  have st : (M).ActStep (Std.freeAD16 l) (Heap.single l (.num 1)) ∅ .unit emp :=
    actStep (Std.step_free_iffD16.mpr ⟨Std.mem_dom_single .., rfl, (Std.erase_single ..).symm⟩)
  obtain ⟨_, hend⟩ := after_base hbad st
  have hn := (hend.unfold.base (.inl Std.SEOpD16.read) l _ rfl _ _ (join_emp _)).1
  obtain ⟨v, h⟩ := Std.read_ne_noneD16 (fun h => hn ((Std.mt_stepD16 ..).trans h))
  cases h

theorem exchange (hl : l ∈ D) :
    Pool.EquivSRev M sem (fun _ => ∅) D (transfer (occupied l) (Tree.ret .unit : Code A))
      (Tree.ret .unit) (part l (.num 0)) := by
  let r : Code A := Tree.ret .unit
  have hr (K : Finset A) : Supports (↑K : Set A) r := fun π _ => Tree.smul_ret π _
  have hs : (M).SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (transfer (occupied l) r) (part l (.num 0)) :=
    safe_transfer (fun _ hπ => congrArg occupied (hπ l hl)) ⟨_, rfl⟩ (hr _)
      (fun _ _ _ _ => safeD_retRev (hr _) trivial)
  have eq : transfer (occupied l) r = Tree.node ⟨.inr .fork, (occupied l, occupied l)⟩
      (Pool.fjK (fun _ => ⊥) r r) := by
    simp only [r, transfer, Pool.fjK, Tree.ret_bind]
  change Pool.EquivSRev M sem _ _ (transfer _ r) r _
  rw [eq] at hs ⊢
  have h := Pool.EquivSRev.fork_join Heap.w1 Std.mt_equivariantD16 (Std.thr A).sem_smul
    (Tree.childStops_ret PUnit.unit) hs (by rw [Tree.ret_bind]; exact safeD_retRev (hr _) trivial)
  simpa only [Tree.ret_bind] using h

theorem decompose : N6.program l =
    (transfer (occupied l) (Tree.ret .unit : Code A)).bind (fun _ => test l) := by
  unfold N6.program transfer
  erw [Tree.bind_node]
  congr 1
  funext x
  cases x <;> simp only [Sum.elim_inl, Sum.elim_inr, Pool.joinN, Pool.stopN, Tree.bind_node,
    Tree.ret_bind, Tree.bot_bind]

theorem runs (hl : l ∈ D) :
    Outbox.Valid M sem (fun _ => {z | z.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (N6.program l) (part l (.num 0)) := by
  have eq := exchange hl
  have hr : Outbox.Valid M sem (fun _ => {z | z.2 ∈ sem (zero l)}) (fun _ => ∅)
      D (Tree.ret .unit : Code A) (part l (.num 0)) :=
    Outbox.valid_of_safe monotone_const monotone_const (safeD_retRev (fun π _ => Tree.smul_ret π _) rfl)
  have hv := Outbox.valid_constant eq.1 monotone_const hr
  rw [decompose]
  refine valid_bind eq.1.safe ?_ hv.returns ?_ ?_
  · refine Tree.childStops_fork (fun _ => Tree.childStops_node (by intro h; cases h)
      (fun _ => Tree.childStops_ret _)) (Tree.noRet_node (fun _ => Tree.noRet_bot))
  · rintro K hK _ _ rfl
    exact safe_test (hK hl)
  · rw [← decompose]
    exact supports_transfer (fun _ hπ => congrArg occupied (hπ l hl)) (support_test hl)

end N6.Proofs
end SSA.Refinement.NaturalOrder
