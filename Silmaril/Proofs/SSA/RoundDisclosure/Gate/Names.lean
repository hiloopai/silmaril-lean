module

public import Silmaril.SSA.RoundDisclosure.Gate.Defs
import Silmaril.SSA.RoundNames.Receipt.Thms
import Silmaril.Proofs.SSA.RoundDisclosure.Gate.Parts

namespace SSA.Pool.RoundDisclosure.Gate.Proofs
open _root_.SSA Nom SepAlg Pool RoundNames RoundNames.Receipt
open scoped Pointwise ProdAlg

local instance : SepAlg (Resource Nat) := NomSepAlg.toSepAlg Nat

local instance : SepAlg (Tok Nat (Std.Fml Nat)) := NomSepAlg.toSepAlg Nat

private theorem formula {R : Std.Fml Nat} (sub : R.body.names ⊆ parameters) : supp R ⊆ parameters :=
  supp_subset fun _ fix => Std.Fml.ext (Std.Body.smul_eq_self _ (fun a ha => fix a (sub ha))) rfl

public theorem share_names (b : Bool) : supp (share b) ⊆ parameters := by
  rw [share, supp_cell]
  exact Finset.insert_subset (by decide) (formula (R := guard) (by decide))

public theorem handle_names : supp handle ⊆ parameters := by
  rw [handle, supp_hdl]
  exact Finset.insert_subset (by decide) (formula (by decide))

public theorem holder_names : supp holder ⊆ parameters := by
  rw [part_W1 Heap.w1 _ _ _ combine]
  exact Finset.union_subset handle_names (share_names true)

public theorem payload_names (v : Val Nat) : supp (payload v) = insert 2 v.names := by
  change supp (Heap.single 2 v, (emp : Tok Nat (Std.Fml Nat))) = _
  simp [supp_prod, Heap.supp_single, NomSepAlg.supp_emp, Val.supp_eq]

variable {v : Val Nat}

private theorem sub : parameters ⊆ reserve := by decide

private theorem table_names (hv : v.names ⊆ reserve) : Supports (↑reserve : Set Nat) (table v) := by
  have got : supp (payload v) ⊆ reserve := by rw [payload_names]; exact Finset.insert_subset (by decide) hv
  have post := supports_iff_supp.mpr ((formula (R := result) (by decide)).trans sub)
  have pre := supports_iff_supp.mpr ((formula (R := guard) (by decide)).trans sub)
  refine Tbl.supports_lkIns (Tbl.supports_thIns Tbl.supports_nil (by simp [reserve]) ?_) (by simp [reserve]) ?_
  · exact fun π fix => Prod.ext (post π fix) (congrArg ThrE.stopped (supports_iff_supp.mpr got π fix))
  · exact fun π fix => Prod.ext (pre π fix) rfl

private theorem seen (v : Val Nat) (i : Nat) : parameters ⊆ (reader v).seen reserve i := by
  induction i with
  | zero => exact sub
  | succ _ ih => exact (ih.trans Finset.subset_union_left).trans Finset.subset_union_left

public theorem visible (v : Val Nat) : PoolScripts.Visible (reader v) reserve := by
  refine ⟨supports_iff_supp.mpr ((share_names false).trans sub), ?_, ?_, ?_, ?_⟩
  · intro i _
    by_cases e : i = 0 <;> simp [reader, e]
  · intro i _
    unfold MvLbl.made
    by_cases e : i = 0 <;> simp [reader, e, Lbl.made]
  · intro i hi
    change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact supports_iff_supp.mpr (holder_names.trans (seen v 1))
    · apply supports_iff_supp.mpr
      change supp (collected v) ⊆ _
      rw [part_W1 Heap.w1 _ _ _ (collect v)]
      exact Finset.union_subset ((share_names true).trans (seen v 2)) Finset.subset_union_right
  · intro i hi
    change i < 2 at hi
    apply MvLbl.supports_iff.mpr
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Finset.insert_subset (seen v 1 (by decide)) Finset.subset_union_right
    · exact Finset.insert_subset (seen v 2 (by decide)) Finset.subset_union_right

public theorem start (hv : v.names ⊆ reserve) :
    Start (observer v) reserve (table v) 0 holder none (cursor v 0) :=
  ⟨(visible v).named, by decide, table_names hv, holder_names.trans sub, by simp,
    PoolScripts.supports_at (i := 0) (visible v).initial⟩

end SSA.Pool.RoundDisclosure.Gate.Proofs
