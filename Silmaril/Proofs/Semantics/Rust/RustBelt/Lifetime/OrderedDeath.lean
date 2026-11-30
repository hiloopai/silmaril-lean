module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Entries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.BI Iris.ProofMode
open LawfulPartialMap LawfulFiniteMap BigSepM

local infix:70 " ∖ " => Iris.Std.PartialMap.difference

private theorem largest_entry (R : IntersectionMap) (hR : R ≠ ∅) :
    ∃ κ n, get? R κ = some n ∧
      ∀ κ' n', get? R κ' = some n' → FiniteMultiSet.size κ' ≤ FiniteMultiSet.size κ := by
  classical
  let sizes := (LawfulFiniteMap.toList R).map fun kv => FiniteMultiSet.size kv.1
  cases hmax : sizes.max? with
  | none =>
    have hempty : LawfulFiniteMap.toList R = [] := List.map_eq_nil_iff.mp (List.max?_eq_none_iff.mp hmax)
    exact (hR (LawfulFiniteMap.ofList_toList.symm.trans (congrArg PartialMap.ofList hempty))).elim
  | some size =>
    obtain ⟨hmem, hle⟩ := List.max?_eq_some_iff.mp hmax
    obtain ⟨⟨κ, n⟩, hfound, rfl⟩ := List.mem_map.mp hmem
    exact ⟨κ, n, toList_get.mp hfound, fun κ' n' h =>
      hle _ (List.mem_map_of_mem (f := fun kv : Lft × IntersectionNames => FiniteMultiSet.size kv.1)
        ((toList_get (m := R) (k := κ') (v := n')).mpr h))⟩

private theorem difference_lookup (F R : IntersectionMap) (κ : Lft) :
    get? (F ∖ R) κ = if (get? R κ).isSome then none else get? F κ :=
  get?_difference (M := IntersectionMapF)

private theorem difference_delete {F R : IntersectionMap} {κ : Lft} {n : IntersectionNames}
    (h : get? F κ = some n) :
    F ∖ delete R κ = insert (F ∖ R) κ n := by
  classical
  apply equiv_iff_eq.mp
  intro κ'
  by_cases heq : κ = κ'
  · subst κ'
    simp [difference_lookup, get?_delete_eq rfl, get?_insert_eq rfl, h]
  · rw [get?_insert_ne heq, difference_lookup F (delete R κ), get?_delete_ne heq, difference_lookup F R]

variable {GF : BundledGFunctors}

local bi (IProp GF)

private theorem split_affected (P : Lft → IntersectionNames → IProp GF) (I : IntersectionMap)
    (a : AtomicLft) :
    intersection_entries P I ⊣⊢ intersection_entries P (intersection_kill_set I a) ∗
      intersection_entries P (I ∖ intersection_kill_set I a) := by
  classical
  have sub : intersection_kill_set I a ⊆ I :=
    fun κ n h => (intersection_kill_set_lookup I a κ n).mp h |>.2
  unfold intersection_entries
  have h := bigSepM_union (Φ := P)
    (disjoint_difference_right (m₁ := I) (m₂ := intersection_kill_set I a))
  rw [union_difference_cancel sub] at h
  exact h

section AtomicDeath

variable [ElemG GF (constOF (Auth AtomicMap))]

private theorem death_of_member (γa : GName) {a : AtomicLft} {κ : Lft} (ha : a ∈ κ) :
    ⊢ lft_dead (GF := GF) γa ({a} : Lft) -∗ lft_dead γa κ := by
  unfold lft_dead
  iintro ⟨%b, %hb, Hb⟩
  have hba := Iris.Std.mem_singleton_iff.mp hb
  subst b
  iexists a
  iframe Hb %ha

end AtomicDeath

variable [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth AtomicMap))]
  [ElemG GF (constOF (Auth BorrowGhostMap))]
  [ElemG GF (constOF (Auth Nat))]
  [ElemG GF (constOF (Auth InheritanceGhost))]
  [BoxG GF] {hlc : HasLC} [InvGS_gen hlc GF]

attribute [local instance] lft_dead_persistent intersection_ctx_persistent atomic_ctx_persistent

omit [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth AtomicMap))] in
private theorem dead_entry_split (n : IntersectionNames) :
    entry_dead (GF := GF) n ⊣⊢
      own_count n (● 0) ∗ (∃ Pi, entry_borrow_dead n ∗ entry_inheritance n true Pi) := by
  unfold entry_dead
  constructor
  · iintro ⟨%Pi, HB, HC, HI⟩
    iframe HC
    iexists Pi
    iframe HB HI
  · iintro ⟨HC, %Pi, HB, HI⟩
    iexists Pi
    iframe HB HC HI

omit [ElemG GF (constOF (Auth IntersectionGhostMap))]
  [ElemG GF (constOF (Auth AtomicMap))] in
private theorem dead_entries_split (K : IntersectionMap) :
    intersection_entries (fun _ n => entry_dead (GF := GF) n) K ⊣⊢
      intersection_entries (fun _ n => own_count n (● 0)) K ∗
      intersection_entries (fun _ n =>
        iprop(∃ Pi, entry_borrow_dead n ∗ entry_inheritance n true Pi)) K := by
  unfold intersection_entries
  rw [← bigSepM_sep_eq]
  exact BiEntails.of_eq (bigSepM_eq_of_forall_eq fun {_ n} => (dead_entry_split n).to_eq)

private theorem kill_or_keep (γa γ : GName) (I K : IntersectionMap) (κ : Lft)
    (n : IntersectionNames)
    (covered : ∀ κ' m, lft_strict κ κ' → get? I κ' = some m → get? K κ' = some m) :
    ⊢ own_intersections γ I -∗ intersection_entries (fun _ n => entry_dead (GF := GF) n) K -∗
      lifetime_entry γa γ κ n -∗ lft_dead γa κ ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ n => entry_dead n) K ∗ entry_dead n := by
  iintro HI HK Hentry Hd
  iunfold lifetime_entry at Hentry
  icases Hentry with (⟨%B, Hlive⟩ | ⟨_, Hdead⟩)
  · icases (dead_entries_split _).1 $$ HK with ⟨Hzero, Hstorage⟩
    imod lifetime_entry_kill γa γ κ n B I K _ LawfulSet.union_subset_left
      LawfulSet.union_subset_right covered $$ HI Hzero Hlive Hd with ⟨HI, Hzero, Hdead⟩
    imodintro
    iframe HI Hdead
    iapply (dead_entries_split _).2
    iframe Hzero Hstorage
  · imodintro
    iframe HI HK Hdead

-- The complement of the pending map contains exactly the processed entries.
private theorem kill_pending (γa γ : GName) (I : IntersectionMap) (a : AtomicLft)
    (R : IntersectionMap) (pending : R ⊆ intersection_kill_set I a) :
    ⊢ lft_dead (GF := GF) γa ({a} : Lft) -∗ own_intersections γ I -∗
      intersection_entries (lifetime_entry γa γ) R -∗
      intersection_entries (fun _ n => entry_dead n) (intersection_kill_set I a ∖ R)
        ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ n => entry_dead n) (intersection_kill_set I a) := by
  classical
  induction R using (measure fun R : IntersectionMap => (LawfulFiniteMap.toList R).length).wf.induction with
  | h R ih =>
    iintro #Ha HI HR HK
    by_cases hempty : R = ∅
    · subst R
      have heq : intersection_kill_set I a ∖ (∅ : IntersectionMap) = intersection_kill_set I a := by
        exact equiv_iff_eq.mp fun κ => by rw [difference_lookup, get?_empty]; rfl
      irevert HK
      rw [heq]
      iintro HK
      imodintro
      iframe HI HK
    · obtain ⟨κ, n, hκ, hmax⟩ := largest_entry R hempty
      have hselected := pending κ n hκ
      have ha := (intersection_kill_set_lookup I a κ n).mp hselected |>.1
      have covered : ∀ κ' m, lft_strict κ κ' → get? I κ' = some m →
          get? (intersection_kill_set I a ∖ R) κ' = some m := by
        intro κ' m hstrict hfound
        have hsup := intersection_kill_set_upward I a hselected hstrict.1 hfound
        rw [difference_lookup, hsup]
        cases hR : get? R κ' with
        | none => rfl
        | some m' => exact (Nat.not_lt_of_ge (hmax κ' m' hR) (lft_strict_size hstrict)).elim
      ihave #Hd := death_of_member γa ha $$ Ha
      iunfold intersection_entries at HR
      icases (bigSepM_delete hκ).1 $$ HR with ⟨Hentry, HR⟩
      imod kill_or_keep γa γ I _ κ n covered $$ HI HK Hentry Hd with ⟨HI, HK, Hentry⟩
      ihave HR : intersection_entries (lifetime_entry γa γ) (delete R κ) $$ [HR]
      · unfold intersection_entries
        iexact HR
      have smaller : (measure fun R : IntersectionMap => (LawfulFiniteMap.toList R).length).rel (delete R κ) R := by
        change (LawfulFiniteMap.toList (delete R κ)).length < (LawfulFiniteMap.toList R).length
        rw [(toList_delete hκ).length_eq]
        simp
      have fresh : get? (intersection_kill_set I a ∖ R) κ = none := by
        simp [difference_lookup, hκ]
      iapply ih (delete R κ) smaller (fun k v h => pending k v (delete_subset_self k v h)) $$
        Ha HI HR [HK Hentry]
      unfold intersection_entries
      rw [difference_delete hselected, (bigSepM_insert fresh).to_eq]
      iframe Hentry HK

theorem intersection_kill_ordered (γa γ : GName) (I : IntersectionMap) (a : AtomicLft) :
    ⊢ lft_dead (GF := GF) γa ({a} : Lft) -∗ own_intersections γ I -∗
      intersection_entries (lifetime_entry γa γ) I ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗
      intersection_entries (fun _ n => entry_dead n) (intersection_kill_set I a) ∗
      intersection_entries (lifetime_entry γa γ) (I ∖ intersection_kill_set I a) := by
  iintro Ha HI Hentries
  have split := split_affected (lifetime_entry (GF := GF) γa γ) I a
  icases split.1 $$ Hentries with ⟨HK, Hframe⟩
  imod kill_pending γa γ I a (intersection_kill_set I a) (fun _ _ h => h) $$ Ha HI HK [] with ⟨HI, HK⟩
  · have hempty : intersection_kill_set I a ∖ intersection_kill_set I a = ∅ := by
      apply equiv_iff_eq.mp
      intro κ
      rw [difference_lookup, get?_empty]
      cases get? (intersection_kill_set I a) κ <;> rfl
    unfold intersection_entries
    rw [hempty, bigSepM_empty.to_eq]
    iempintro
  imodintro
  iframe HI HK Hframe

private theorem mask_after_open (name : String) (hne : name ≠ "intersection") :
    (↑(lftN .@ name) : CoPset) ⊆ (↑lftN : CoPset) \ ↑intersectionN := by
  intro p hp
  apply LawfulSet.mem_diff.mpr
  refine ⟨nclose_subseteq lftN name p hp, fun hi => ?_⟩
  exact ndot_ne_disjoint lftN hne p ⟨hp, hi⟩

theorem lifetime_end_singleton (γa γ : GName) (a : AtomicLft) :
    ⊢ atomic_ctx (GF := GF) γa -∗ intersection_ctx γ (lifetime_entry γa γ) -∗
      lft_tok γa 1 ({a} : Lft) ={↑lftN}[∅]▷=∗ lft_dead γa ({a} : Lft) := by
  iintro #HA #Hreg Htok
  have hmgmt : (↑mgmtN : CoPset) ⊆ (↑lftN : CoPset) \ ↑intersectionN :=
    mask_after_open "mgmt" (by decide)
  have hwork : (↑borN ∪ ↑inhN : CoPset) ⊆ (↑lftN : CoPset) \ ↑intersectionN := by
    intro p hp
    rcases LawfulSet.mem_union.mp hp with hb | hi
    · exact mask_after_open "bor" (by decide) p hb
    · exact mask_after_open "inh" (by decide) p hi
  iunfold intersection_ctx at Hreg
  imod inv_acc (N := intersectionN) (nclose_subseteq lftN "intersection") $$ Hreg with ⟨Hentries, Hclose⟩
  ihave Hlive : atomic_frag γa a (alive 1) $$ [Htok]
  · irevert Htok
    rw [lft_tok, BigSepMS.bigSepMS_singleton.to_eq]
    iintro Htok
    iexact Htok
  imod atomic_end_singleton γa a _ hmgmt $$ HA Hlive with Hnext
  imodintro
  inext
  -- The atomic step also exposes the delayed registry body.
  imod Hnext with #Hd
  icases Hentries with ⟨%I, HI, Hentries⟩
  ihave Hkill : (|={↑borN ∪ ↑inhN}=>
      own_intersections γ I ∗
      intersection_entries (fun _ n => entry_dead n) (intersection_kill_set I a) ∗
      intersection_entries (lifetime_entry γa γ) (I ∖ intersection_kill_set I a)) $$ [HI Hentries]
  · iapply intersection_kill_ordered γa γ I a $$ Hd HI Hentries
  imod fupd_mask_mono hwork $$ Hkill with ⟨HI, HK, Hframe⟩
  imod Hclose $$ [HI HK Hframe] with _
  · inext
    iexists I
    iframe HI
    iapply (split_affected (lifetime_entry γa γ) I a).2
    iframe Hframe
    unfold intersection_entries
    iapply bigSepM_impl $$ HK
    iintro !> %κ %n %found Hentry
    have hmem := (intersection_kill_set_lookup I a κ n).mp found |>.1
    unfold lifetime_entry
    iright
    iframe Hentry
    iapply death_of_member γa hmem $$ Hd
  imodintro
  iexact Hd

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
