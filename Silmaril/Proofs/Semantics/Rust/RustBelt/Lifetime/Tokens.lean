module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.UORA Iris.BI Iris.ProofMode
open LawfulMultiSet LawfulPartialMap LawfulSet

theorem atomic_alloc_update {A : AtomicMap} {a : AtomicLft}
    (fresh : get? A a = none) :
    (● A : Auth AtomicMap) ~~>
      (● (insert A a (alive 1))) • (◯ (PartialMap.singleton a (alive 1) : AtomicMap)) :=
  auth_update_alloc (Heap.alloc_singleton_local_update fresh (show (1 : Rat) ≤ 1 from Rat.le_refl))

theorem atomic_end_update (A : AtomicMap) (a : AtomicLft) :
    ((● A) • (◯ (PartialMap.singleton a (alive 1) : AtomicMap))) ~~>
      (● (insert A a dead)) • (◯ (PartialMap.singleton a dead : AtomicMap)) :=
  auth_update (Heap.singleton_local_update_any fun _ _ => LocalUpdate.exclusive trivial)

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth AtomicMap))]

local bi (IProp GF)

theorem lft_tok_fractional (γ : GName) (κ : Lft) :
    Fractional (fun q => lft_tok (GF := GF) γ q κ) where
  fractional p q := by
    unfold lft_tok
    refine (BigSepMS.bigSepMS_eqv fun a => ?_).trans BigSepMS.bigSepMS_sep
    unfold atomic_frag own_atomic
    rw [← iOwn_op.to_eq, ← frag_op, Heap.singleton_op_singleton]
    exact .rfl

private local instance : CoreId (() : Unit) := ⟨rfl⟩

theorem lft_dead_persistent (γ : GName) (κ : Lft) :
    Persistent (lft_dead (GF := GF) γ κ) := by
  letI (a : AtomicLft) : Persistent (atomic_frag (GF := GF) γ a dead) := by infer_instance
  unfold lft_dead
  infer_instance

theorem lft_tok_timeless (γ : GName) (q : Qp) (κ : Lft) :
    Timeless (lft_tok (GF := GF) γ q κ) := by
  letI (a : AtomicLft) : Timeless (atomic_frag (GF := GF) γ a (alive q)) := by infer_instance
  unfold lft_tok
  infer_instance

theorem lft_dead_timeless (γ : GName) (κ : Lft) :
    Timeless (lft_dead (GF := GF) γ κ) := by
  letI (a : AtomicLft) : Timeless (atomic_frag (GF := GF) γ a dead) := by infer_instance
  unfold lft_dead
  infer_instance

theorem lft_tok_sep (γ : GName) (q : Qp) (κ κ' : Lft) :
    lft_tok γ q κ ∗ lft_tok γ q κ' ⊣⊢ lft_tok γ q (lft_intersect κ κ') :=
  BigSepMS.bigSepMS_disjUnion.symm

theorem lft_dead_or (γ : GName) (κ κ' : Lft) :
    lft_dead γ κ ∨ lft_dead γ κ' ⊣⊢ lft_dead γ (lft_intersect κ κ') := by
  unfold lft_dead lft_intersect
  constructor
  · iintro (⟨%a, %ha, Hd⟩ | ⟨%a, %ha, Hd⟩)
    · iexists a
      iframe Hd
      ipureintro
      exact mem_disjUnion_iff.mpr (Or.inl ha)
    · iexists a
      iframe Hd
      ipureintro
      exact mem_disjUnion_iff.mpr (Or.inr ha)
  · iintro ⟨%a, %ha, Hd⟩
    rcases mem_disjUnion_iff.mp ha with ha | ha
    · ileft
      iexists a
      iframe Hd %ha
    · iright
      iexists a
      iframe Hd %ha

theorem lft_tok_dead (γ : GName) (q : Qp) (κ : Lft) :
    ⊢ lft_tok γ q κ -∗ lft_dead γ κ -∗ False := by
  unfold lft_tok lft_dead
  iintro Htok ⟨%a, %ha, Hdead⟩
  ihave Hlive := BigSepMS.bigSepMS_elem_of ha $$ Htok
  iunfold atomic_frag, own_atomic at Hlive Hdead
  icases iOwn_cmraValid_op $$ [$Hlive $Hdead] with %h
  have entry := frag_op_valid.mp h
  rw [Heap.singleton_op_singleton] at entry
  exact (Heap.singleton_valid_iff.mp entry).elim

theorem lft_tok_static (γ : GName) (q : Qp) : ⊢ lft_tok γ q static :=
  BigSepMS.bigSepMS_empty.2

theorem lft_dead_static (γ : GName) : ⊢ lft_dead γ static -∗ False := by
  unfold lft_dead
  iintro ⟨%a, %ha, _⟩
  exact (not_mem_empty ha).elim

variable {hlc : HasLC} [InvGS_gen hlc GF]

theorem atomic_ctx_persistent (γ : GName) : Persistent (atomic_ctx (GF := GF) γ) := by
  unfold atomic_ctx
  infer_instance

attribute [local instance] atomic_ctx_persistent

private local instance (γ : GName) :
    Timeless (iprop(∃ A : AtomicMapF Bool, own_atomic γ (● (to_atomic_map A))) : IProp GF) := by
  letI (A : AtomicMapF Bool) : Timeless (own_atomic (GF := GF) γ (● (to_atomic_map A))) :=
    inferInstance
  infer_instance

private theorem to_atomic_map_insert (A : AtomicMapF Bool) (a : AtomicLft) (b : Bool) :
    to_atomic_map (insert A a b) = insert (to_atomic_map A) a (bif b then alive 1 else dead) :=
  map_insert

theorem atomic_ctx_init (E : CoPset) :
    ⊢ |={E}=> ∃ γ, atomic_ctx (GF := GF) γ := by
  imod iOwn_alloc (F := constOF (Auth AtomicMap)) (● (∅ : AtomicMap))
    (auth_valid.mpr unit_valid) with ⟨%γ, HA⟩
  iexists γ
  unfold atomic_ctx
  iapply inv_alloc
  inext
  iexists (∅ : AtomicMapF Bool)
  rw [to_atomic_map, map_empty]
  iexact HA

theorem atomic_end_singleton (γ : GName) (a : AtomicLft) (E : CoPset) (hE : ↑mgmtN ⊆ E) :
    ⊢ atomic_ctx γ -∗ atomic_frag γ a (alive 1) ={E}[∅]▷=∗ lft_dead γ {a} := by
  iintro #Hctx Hlive
  iapply step_fupd_mask_mono empty_subset LawfulSet.subset_refl
  iunfold atomic_ctx at Hctx
  imod inv_acc_timeless (N := mgmtN) hE $$ Hctx with ⟨⟨%A, HA⟩, Hclose⟩
  imod iOwn_update_op (atomic_end_update (to_atomic_map A) a) $$ [$HA $Hlive] with ⟨HA, Hd⟩
  imodintro
  inext
  imod Hclose $$ [HA] with _
  · iexists (insert A a false)
    simp only [to_atomic_map_insert, Bool.cond_false]
    iexact HA
  imodintro
  unfold lft_dead
  iexists a
  iframe Hd
  ipureintro
  exact mem_singleton_iff.mpr rfl

theorem atomic_lft_create (γ : GName) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ atomic_ctx γ ={E}=∗ ∃ κ, lft_tok γ 1 κ ∗
      □ (lft_tok γ 1 κ ={↑lftN}[∅]▷=∗ lft_dead γ κ) := by
  iintro #Hctx
  iunfold atomic_ctx at Hctx
  imod inv_acc_timeless (N := mgmtN) (nclose_subseteq' "mgmt" hE) $$ Hctx with ⟨⟨%A, HA⟩, Hclose⟩
  letI := Classical.instUnboundedHeapCompare (K := AtomicLft)
  obtain ⟨a, ha⟩ : ∃ a, get? A a = none := ⟨_, get?_fresh (H := trivial)⟩
  have fresh : get? (to_atomic_map A) a = none := by
    rw [to_atomic_map, get?_map, ha]
    rfl
  imod iOwn_update (atomic_alloc_update fresh) $$ HA with ⟨HA, Hlive⟩
  imod Hclose $$ [HA] with _
  · iexists (insert A a true)
    simp only [to_atomic_map_insert, Bool.cond_true]
    iexact HA
  imodintro
  iexists ({a} : Lft)
  unfold lft_tok
  rw [BigSepMS.bigSepMS_singleton.to_eq]
  iframe Hlive
  imodintro
  iapply atomic_end_singleton γ a _ (nclose_subseteq lftN "mgmt") $$ [Hctx]
  unfold atomic_ctx
  iexact Hctx

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
