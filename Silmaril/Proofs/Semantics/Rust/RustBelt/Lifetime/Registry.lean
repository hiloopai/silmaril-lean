module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open scoped Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode
open LawfulPartialMap LawfulSet

variable {GF : BundledGFunctors} [ElemG GF (constOF (Auth IntersectionGhostMap))]

local bi (IProp GF)

private local instance (γ : GName) (I : IntersectionMap) :
    Timeless (own_intersections (GF := GF) γ I) := by
  unfold own_intersections
  infer_instance

theorem intersection_registered_persistent (γ : GName) (κ : Lft) (n : IntersectionNames) :
    Persistent (intersection_registered (GF := GF) γ κ n) := by
  unfold intersection_registered
  infer_instance

theorem intersection_registered_agree (γ : GName) (κ : Lft) (n m : IntersectionNames) :
    ⊢ intersection_registered γ κ n -∗ intersection_registered γ κ m -∗ ⌜n = m⌝ := by
  unfold intersection_registered
  iintro Hn Hm
  icases iOwn_cmraValid_op $$ [$Hn $Hm] with %h
  have entry := frag_op_valid.mp h
  rw [Heap.singleton_op_singleton] at entry
  ipureintro
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp (Heap.singleton_valid_iff.mp entry))

theorem intersection_lookup (γ : GName) (I : IntersectionMap) (κ : Lft) (n : IntersectionNames) :
    ⊢ own_intersections γ I -∗ intersection_registered γ κ n -∗ ⌜get? I κ = some n⌝ := by
  unfold own_intersections intersection_registered
  iintro HI Hn
  icases iOwn_cmraValid_op $$ [$HI $Hn] with %h
  obtain ⟨value, hvalue, hinc⟩ := Heap.singleton_inc_iff.mp (auth_both_valid_discrete.mp h).1
  ipureintro
  rw [to_intersection_map, get?_map] at hvalue
  cases hn : get? I κ with
  | none => simp [hn] at hvalue
  | some m =>
    simp only [hn, Option.map_some, Option.some.injEq] at hvalue
    subst value
    have h := Agree.toAgree_included.mp (Option.some_inc_some_iff_is_total.mp hinc)
    exact congrArg some (DiscreteO.eqv_inj h).symm

theorem intersection_insert (γ : GName) (I : IntersectionMap) (κ : Lft) (n : IntersectionNames)
    (fresh : get? I κ = none) :
    ⊢ own_intersections γ I ==∗
      own_intersections γ (insert I κ n) ∗ intersection_registered γ κ n := by
  unfold own_intersections intersection_registered
  iintro HI
  have h : get? (to_intersection_map I) κ = none := by
    rw [to_intersection_map, get?_map, fresh]
    rfl
  simp only [to_intersection_map, map_insert, ← iOwn_op.to_eq]
  iapply iOwn_update $$ HI
  exact auth_update_alloc (Heap.alloc_singleton_local_update h Agree.toAgree_valid)

private theorem intersection_fragment (γ : GName) (I : IntersectionMap) (κ : Lft)
    (n : IntersectionNames) (found : get? I κ = some n) :
    ⊢ own_intersections γ I ==∗ own_intersections γ I ∗ intersection_registered γ κ n := by
  unfold own_intersections intersection_registered
  iintro HI
  rw [← iOwn_op.to_eq]
  iapply iOwn_update $$ HI
  apply auth_update_dfrac_alloc
  apply Heap.singleton_inc_iff.mpr
  refine ⟨toAgree (DiscreteO.mk n), ?_, inc_refl _⟩
  rw [to_intersection_map, get?_map, found]
  rfl

variable {hlc : HasLC} [InvGS_gen hlc GF]

theorem intersection_ctx_persistent (γ : GName) (entry : Lft → IntersectionNames → IProp GF) :
    Persistent (intersection_ctx γ entry) := by
  unfold intersection_ctx
  infer_instance

theorem intersection_ctx_init_named (E : CoPset) (entry : GName → Lft → IntersectionNames → IProp GF) :
    ⊢ |={E}=> ∃ γ, intersection_ctx γ (entry γ) := by
  imod iOwn_alloc (F := constOF (Auth IntersectionGhostMap)) (● (∅ : IntersectionGhostMap))
    (auth_valid.mpr unit_valid) with ⟨%γ, HI⟩
  iexists γ
  unfold intersection_ctx
  iapply inv_alloc
  inext
  iexists (∅ : IntersectionMap)
  unfold own_intersections to_intersection_map intersection_entries
  rw [map_empty, BigSepM.bigSepM_empty.to_eq]
  iframe HI

theorem intersection_ctx_init (E : CoPset) (entry : Lft → IntersectionNames → IProp GF) :
    ⊢ |={E}=> ∃ γ, intersection_ctx γ entry :=
  intersection_ctx_init_named E (fun _ => entry)

theorem intersection_register (γ : GName) (entry : Lft → IntersectionNames → IProp GF)
    (E : CoPset) (κ : Lft) (hE : ↑intersectionN ⊆ E) :
    ⊢ intersection_ctx γ entry -∗
      (|={E \ ↑intersectionN}=> ∃ n, ▷ entry κ n) ={E}=∗
      ∃ n, intersection_registered γ κ n := by
  iintro Hctx Hnew
  iunfold intersection_ctx at Hctx
  imod inv_acc (N := intersectionN) hE $$ Hctx with
    ⟨⟨%I, >HI, Hentries⟩, Hclose⟩
  cases found : get? I κ with
  | some n =>
    imod intersection_fragment γ I κ n found $$ HI with ⟨HI, Hn⟩
    imod Hclose $$ [HI Hentries] with _
    · iexists I
      iframe Hentries
      inext
      iexact HI
    imodintro
    iexists n
    iexact Hn
  | none =>
    imod Hnew with ⟨%n, Hentry⟩
    imod intersection_insert γ I κ n found $$ HI with ⟨HI, Hn⟩
    imod Hclose $$ [HI Hentry Hentries] with _
    · iexists (insert I κ n)
      unfold intersection_entries
      rw [(BigSepM.bigSepM_insert found).to_eq]
      iframe Hentry Hentries
      inext
      iexact HI
    imodintro
    iexists n
    iexact Hn

theorem intersection_lookup_acc (γ : GName) (entry : Lft → IntersectionNames → IProp GF)
    (E : CoPset) (κ : Lft) (n : IntersectionNames) (hE : ↑intersectionN ⊆ E) :
    ⊢ intersection_ctx γ entry -∗ intersection_registered γ κ n ={E, E \ ↑intersectionN}=∗
      ▷ entry κ n ∗ (▷ entry κ n ={E \ ↑intersectionN, E}=∗ True) := by
  iintro Hctx Hn
  iunfold intersection_ctx at Hctx
  imod inv_acc (N := intersectionN) hE $$ Hctx with
    ⟨⟨%I, >HI, Hentries⟩, Hclose⟩
  icases intersection_lookup γ I κ n $$ HI Hn with %found
  iunfold intersection_entries at Hentries
  icases (later_mono (BigSepM.bigSepM_delete found).mp).trans later_sep.mp $$ Hentries with
    ⟨Hentry, Hrest⟩
  imodintro
  iframe Hentry
  iintro Hentry
  iapply Hclose
  iexists I
  unfold intersection_entries
  rw [(BigSepM.bigSepM_delete found).to_eq]
  iframe Hentry Hrest
  inext
  iexact HI

theorem intersection_kill_set_lookup (I : IntersectionMap) (a : AtomicLft)
    (κ : Lft) (n : IntersectionNames) :
    get? (intersection_kill_set I a) κ = some n ↔ a ∈ κ ∧ get? I κ = some n := by
  unfold intersection_kill_set
  rw [get?_filter, mem_iff_multiplicity_pos]
  by_cases ha : 0 < MultiSet.multiplicity a κ <;> cases h : get? I κ <;> simp [ha]

section Process

variable [ElemG GF (constOF (Auth AtomicMap))]

attribute [local instance] lft_dead_persistent

open Classical in
theorem intersection_process_affected (γ γa : GName) (I : IntersectionMap)
    (a : AtomicLft) (E : CoPset) (P Q : Lft → IntersectionNames → IProp GF) :
    ⊢ □ (∀ κ n, ⌜a ∈ κ⌝ → lft_dead γa κ -∗ P κ n ={E}=∗ Q κ n) -∗
      lft_dead γa ({a} : Lft) -∗ own_intersections γ I -∗ intersection_entries P I ={E}=∗
      own_intersections γ I ∗ intersection_entries (fun κ n => if a ∈ κ then Q κ n else P κ n) I := by
  iintro #Hstep #Hdead HI Hentries
  iunfold lft_dead at Hdead
  icases Hdead with ⟨%b, %hb, #Hb⟩
  have hba := Iris.Std.mem_singleton_iff.mp hb
  subst b
  iframe HI
  unfold intersection_entries
  iapply BigSepM.bigSepM_fupd E
  iapply BigSepM.bigSepM_impl $$ Hentries
  iintro !> %κ %n %_ HP
  by_cases ha : a ∈ κ
  · rw [ite_eq_left ha]
    iapply Hstep $$ %κ %n %ha [Hb] HP
    unfold lft_dead
    iexists a
    iframe Hb %ha
  · rw [ite_eq_right ha]
    imodintro
    iexact HP

end Process

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
