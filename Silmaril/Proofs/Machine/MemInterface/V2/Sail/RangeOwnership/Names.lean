module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Slots

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
open _root_.SSA Nom SepAlg Pool RAModelBridge
open Silmaril.X86.MemoryModel.Tso MixedScheduler RaceUB
open scoped Pointwise ProdAlg

variable {X : Type} [Nominal Nat X] {s s' : Parts Nat X} {g : Piece} {o : Rights}
  {root : Nat} {q q' : Site X} {w w' : Heap Nat} {D B : Finset Nat} {m m' : Mem}

/- The support argument specializes RAModelBridge's simulation of
Krishnaswami's `Pool.Rel.forward` to standard scheduler steps on natural names. -/

variable {K D' N : Finset Nat} {t : Nat} {u : Scheduler Nat X}

private theorem result_names {a : (Sig Nat).Act} {b : (Sig Nat).Ret a.kind}
    (hs : (Std.model Nat).Mt.ActStep a w B b w') (ha : supp a ⊆ K) (hw : supp w ⊆ K) :
    supp (b, w') ⊆ K ∪ B := by
  obtain ⟨O, hst, ho, _⟩ := hs
  have h := Std.mt_noInvent a w O hst _ ho
  rw [Res.supp_mk] at h
  intro x hx
  by_cases he : x ∈ B
  · exact Finset.mem_union_right _ he
  · exact Finset.mem_union_left _ (Finset.union_subset ha hw (h (Finset.mem_sdiff.mpr ⟨hx, he⟩)))

private theorem learned_names (h : Pool.Step (Std.model Nat).Mt (Std.thr Nat).sem s g t B N s')
    (hs : Supports (↑K : Set Nat) s) (hw : supp w ⊆ K)
    {τ : Tok Nat (Std.Fml Nat)} (hf : FitsAt (Std.thr Nat).sem s g (w, τ)) : N ⊆ K ∪ B := by
  cases h with
  | @base k v κ p e z B b w' h' ht he hj ha hj' =>
    have hv : supp (⟨k, v⟩ : (Sig Nat).Act) ⊆ K := by
      rw [ActSig.supp_act]
      exact supp_subset (SSA.Tree.supports_node_arg (S := thrSigF Nat (Std.Fml Nat) (Sig Nat)) (k := .inl k)
        (Cfg.supports_thr hs ht).2.1)
    obtain rfl := (fitsAt_base hf ht he hj hj' (κ b)).1
    exact Finset.union_subset (hw.trans Finset.subset_union_left) (result_names ha hv hw)
  | join _ h | acquire _ h | destroy _ h =>
    exact (h.given_subset (Cfg.supports_tbl hs)).trans Finset.subset_union_left
  | fork | newlock => exact Finset.subset_union_right
  | _ => exact Finset.empty_subset _

theorem reserve (hr : Rel (Std.model Nat).Mt (Std.thr Nat).sem root g D u w s)
    (hD : D ⊆ K) (hs : Supports (↑K : Set Nat) s) (hw : supp w ⊆ K)
    (h : GStep (Std.model Nat).Mt (Std.thr Nat).sem g D s B D' s') :
    D' ⊆ K ∪ B ∧ Supports (↑(K ∪ B) : Set Nat) s' := by
  cases h with
  | mk hf hst _ =>
    obtain ⟨_, rfl⟩ := hr.whole_eq hf
    have hN := learned_names hst hs hw hf
    exact ⟨Finset.union_subset (Finset.union_subset (hD.trans Finset.subset_union_left) hN)
      (hw.trans Finset.subset_union_left),
      (hst.supports Heap.w1 hs).mono (Finset.coe_subset.mpr (Finset.union_subset Finset.subset_union_left hN))⟩

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
