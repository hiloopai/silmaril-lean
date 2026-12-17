module

public import Silmaril.SSA.RoundSides.Transfer.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms

/-! A named observer and a supported root in Krishnaswami's SC model. -/

namespace SSA.Pool.RoundSides.Transfer.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat
local instance : SepAlg (FMap Nat (LCell Formula) × FMap Nat (Excl Formula)) := NomSepAlg.toSepAlg Nat

private theorem names (φ : Formula) : supp φ ⊆ φ.body.names :=
  supp_subset fun _ h => Std.Fml.ext (Std.Body.smul_eq_self φ.body h) rfl

public theorem data_names : supp dataPart = {4, 2} := by
  change supp (Heap.single 4 (.name 2), (emp : Tok Nat Formula)) = _
  simp [supp_prod, Heap.supp_single, NomSepAlg.supp_emp, Val.supp_eq, Val.names]

private theorem key_names : supp keyPart = {2} := by
  have h : supp emptyPost = ∅ := Finset.subset_empty.mp (names emptyPost)
  rw [keyPart, supp_cell, show (LCell.full false emptyPost).fml = emptyPost from rfl, h]
  rfl

private theorem frame_names (h : Heap Nat) (t : Nat) (Q : Formula) :
    supp (frame h t Q) = supp h ∪ ({2} ∪ insert t (supp Q)) := by
  have j : Join keyPart (runTok (Heap Nat) t Q) (frame emp t Q) :=
    ⟨join_emp _, join_emp _, join_emp _, join_comm (join_emp _)⟩
  have k : Join (Std.statePart h) (frame emp t Q) (frame h t Q) :=
    ⟨join_emp _, join_comm (join_emp _)⟩
  rw [part_W1 Heap.w1 _ _ _ k, part_W1 Heap.w1 _ _ _ j, key_names, supp_runTok]
  change supp (h, (emp : Tok Nat Formula)) ∪ _ = _
  simp [supp_prod, NomSepAlg.supp_emp]

private theorem data_bound : supp dataPost ⊆ cut :=
  (names dataPost).trans (by decide)

public theorem visible : PoolScripts.Visible script cut := by
  have h : supp emptyPost = ∅ := Finset.subset_empty.mp (names emptyPost)
  have heap : supp dataPart.1 = {4, 2} := by simp [dataPart, Std.statePart, Heap.supp_single, Val.supp_eq, Val.names]
  have key := names (keyPost 2)
  change supp (keyPost 2) ⊆ {2} at key
  refine ⟨supports_iff_supp.mpr ?_, ?_, ?_, ?_, ?_⟩
  · change supp (runTok (Heap Nat) 1 dataPost) ⊆ cut
    rw [supp_runTok]
    exact Finset.insert_subset (by decide) data_bound
  · intro i hi
    change i < 5 at hi
    obtain rfl | rfl | rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) <;> exact subset_rfl
  · intro i hi
    change i < 5 at hi
    obtain rfl | rfl | rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) <;> exact subset_rfl
  · intro i hi
    change i < 5 at hi
    apply supports_iff_supp.mpr
    have d := data_bound
    obtain rfl | rfl | rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) <;>
      simp [script, PoolScripts.Script.seen, MvLbl.given, Lbl.given, cut, frame_names, heap,
        NomSepAlg.supp_emp, key_names, data_names, Finset.subset_iff] at * <;> grind
  · intro i hi
    change i < 5 at hi
    apply MvLbl.supports_iff.mpr
    obtain rfl | rfl | rfl | rfl | rfl := (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) <;>
      simp [script, PoolScripts.Script.seen, MvLbl.given, Lbl.given, Lbl.names, MvLbl.names, cut, h,
        NomSepAlg.supp_emp, key_names, data_names, Finset.subset_iff]
    grind

private theorem branches_perm (π : FinPerm Nat) (r : Nat ⊕ PUnit) :
    π • branches r = branches (π • r) := by
  cases r with
  | inr u => erw [branches, Tree.smul_ret]
  | inl t =>
    rw [branches, Tree.smul_node]
    simp only [Tree.smul_ret]
    rfl

private theorem spawn_perm (π : FinPerm Nat) (fix : π 4 = 4) (v : Val Nat) :
    π • spawn v = spawn (π • v) := by
  cases v with
  | num _ => erw [spawn, Tree.smul_ret]
  | name a =>
    erw [spawn, Tree.smul_node]
    have hd : π • dataPost = dataPost := Std.Fml.ext (by simp [dataPost, fix]) rfl
    change Tree.node (⟨.inr .fork, (π • dataPost, keyPost (π a))⟩ : (thrSigF Nat Formula sig).Act)
      (fun u => π • branches (π⁻¹ • u)) = _
    erw [hd]
    have eq : (fun u : Nat ⊕ PUnit => π • branches (π⁻¹ • u)) = branches := by
      funext u
      rw [branches_perm, smul_inv_smul]
    erw [eq]
    rfl

private theorem load_support : Supports (↑cut : Set Nat) load := by
  apply supports_node_fun (sd := cut) _ _ subset_rfl
  · intro π h
    change (⟨.inl (.inl Std.SEOpD16.read), π 4⟩ : (thrSigF Nat Formula sig).Act) = _
    rw [h 4 (by decide)]
  · intro π h v
    exact spawn_perm π (h 4 (by decide)) v

public theorem supported : Supports (↑cut : Set Nat) parent := by
  intro π h
  rw [parent, Tree.smul_node]
  change Tree.node (⟨.inr .join, π 1⟩ : (thrSigF Nat Formula sig).Act) (fun _ => π • load) = _
  rw [h 1 (by decide), load_support π h]

public theorem known : Known (script.test cut) cut start (script.atPos cut 0) := by
  apply Start.known _ supported
  refine ⟨visible.named, by decide, ?_, ?_, by simp, PoolScripts.supports_at (i := 0) visible.initial⟩
  · refine Tbl.supports_thIns Tbl.supports_nil (by decide) ?_
    exact fun π h => Prod.ext (supports_iff_supp.mpr data_bound π h) rfl
  · rw [donor, supp_hdl]
    exact Finset.insert_subset (by decide) data_bound

end SSA.Pool.RoundSides.Transfer.Proofs
