module

public import Silmaril.Semantics.Rust.RustBelt.Lifetime.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Entries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.RecursiveEntries
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Registry
import Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime.Tokens

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime

open Silmaril.Semantics.Rust.RustBelt.Lifetime
open Iris Iris.Std Iris.Algebra Auth Iris.ORA Iris.BI Iris.ProofMode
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

private theorem split_entries (P : Lft → IntersectionNames → IProp GF) {I K : IntersectionMap}
    (sub : K ⊆ I) :
    intersection_entries P I ⊣⊢ intersection_entries P K ∗ intersection_entries P (I ∖ K) := by
  classical
  unfold intersection_entries
  have h := bigSepM_union (Φ := P) (disjoint_difference_right (m₁ := I) (m₂ := K))
  rw [union_difference_cancel sub] at h
  exact h

private theorem split_affected (P : Lft → IntersectionNames → IProp GF) (I : IntersectionMap)
    (a : AtomicLft) :
    intersection_entries P I ⊣⊢ intersection_entries P (intersection_kill_set I a) ∗
      intersection_entries P (I ∖ intersection_kill_set I a) :=
  split_entries P fun κ n h => (intersection_kill_set_lookup I a κ n).mp h |>.2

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

private theorem alive_in_subset {A : AtomicMapF Bool} {κ k : Lft} (hsub : k ⊆ κ)
    (hphase : lft_alive_in A κ) : lft_alive_in A k :=
  fun a ha => hphase a (mem_iff_multiplicity_pos.mpr
    (Nat.lt_of_lt_of_le (mem_iff_multiplicity_pos.mp ha) (Iris.Std.subset_iff.mp hsub a)))

private theorem alive_in_not_dead {A : AtomicMapF Bool} {κ : Lft}
    (hphase : lft_alive_in A κ) (hdead : lft_dead_in A κ) : False := by
  obtain ⟨a, ha, hfalse⟩ := hdead
  rw [hphase a ha] at hfalse
  cases hfalse

private theorem smaller_entries_phase (γa γ : GName) (A : AtomicMapF Bool) (κ : Lft)
    (I : IntersectionMap) (hphase : lft_alive_in A κ) :
    intersection_entries (recursive_lifetime_entry (GF := GF) γa γ A) (strict_subintersections I κ) ⊣⊢
      smaller_live_entries κ (fun k _ => recursive_entry_alive γa γ k) I := by
  refine BiEntails.trans ?_ (smaller_live_entries_filter γa γ κ I).symm
  unfold intersection_entries
  apply BiEntails.of_eq
  apply bigSepM_eq
  intro k m h
  have hlive := alive_in_subset ((strict_subintersections_lookup I κ k m).mp h).1.1 hphase
  apply BiEntails.to_eq
  unfold recursive_lifetime_entry
  constructor
  · iintro (⟨Hentry, _⟩ | ⟨_, %hdead⟩)
    · iexact Hentry
    · exact (alive_in_not_dead hlive hdead).elim
  · iintro Hentry
    ileft
    iframe Hentry %hlive

theorem recursive_lifetime_entry_kill (γa γ : GName) (I D : IntersectionMap) (κ : Lft)
    (n : IntersectionNames)
    (covered : ∀ k m, lft_strict κ k → get? I k = some m → get? D k = some m) :
    ⊢ own_intersections γ I -∗ intersection_entries (fun _ m => entry_dead m) D -∗
      smaller_live_entries κ (fun k _ => recursive_entry_alive (GF := GF) γa γ k) I -∗
      recursive_entry_alive γa γ κ n -∗ lft_dead γa κ ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ m => entry_dead m) D ∗
      smaller_live_entries κ (fun k _ => recursive_entry_alive γa γ k) I ∗ entry_dead n := by
  iintro HI Hdead Hsmaller Hentry Hd
  icases (dead_entries_split D).1 $$ Hdead with ⟨Hzero, Hstorage⟩
  ieval (rewrite [recursive_entry_alive_unfold]) at Hentry
  iunfold recursive_entry_alive_body at Hentry
  icases Hentry with ⟨%B, %Pb, %Pi, %count, Hbor, Hcount, Hshift, Hinh⟩
  iunfold recursive_death_shift at Hshift
  icases Hshift $$ %I with Hshift
  imod lifetime_entry_kill_with γa γ κ n B I D _ LawfulSet.union_subset_left
    LawfulSet.union_subset_right _ Pb Pi count covered $$
    HI Hzero Hsmaller Hbor Hcount Hinh Hshift Hd with ⟨HI, Hzero, Hsmaller, Hentry⟩
  imodintro
  iframe HI Hsmaller Hentry
  iapply (dead_entries_split D).2
  iframe Hzero Hstorage

private theorem recursive_kill_or_keep (γa γ : GName) (A : AtomicMapF Bool)
    (I D L : IntersectionMap) (κ : Lft) (n : IntersectionNames)
    (covered : ∀ k m, lft_strict κ k → get? I k = some m → get? D k = some m)
    (available : strict_subintersections I κ ⊆ L) :
    ⊢ own_intersections γ I -∗ intersection_entries (fun _ m => entry_dead m) D -∗
      intersection_entries (recursive_lifetime_entry (GF := GF) γa γ A) L -∗
      recursive_lifetime_entry γa γ A κ n -∗ lft_dead γa κ ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ m => entry_dead m) D ∗
      intersection_entries (recursive_lifetime_entry γa γ A) L ∗ entry_dead n := by
  iintro HI Hdead Hother Hentry Hd
  iunfold recursive_lifetime_entry at Hentry
  icases Hentry with (⟨Hentry, %hphase⟩ | ⟨Hentry, _⟩)
  · icases (split_entries (recursive_lifetime_entry γa γ A) available).1 $$ Hother with
      ⟨Hsmaller, Hframe⟩
    icases (smaller_entries_phase γa γ A κ I hphase).1 $$ Hsmaller with Hsmaller
    imod recursive_lifetime_entry_kill γa γ I D κ n covered $$ HI Hdead Hsmaller Hentry Hd with
      ⟨HI, Hdead, Hsmaller, Hentry⟩
    imodintro
    iframe HI Hdead Hentry
    iapply (split_entries (recursive_lifetime_entry γa γ A) available).2
    iframe Hframe
    iapply (smaller_entries_phase γa γ A κ I hphase).2 $$ Hsmaller
  · imodintro
    iframe HI Hdead Hother Hentry

private theorem difference_insert (I D : IntersectionMap) (κ : Lft) (n : IntersectionNames) :
    I ∖ insert D κ n = delete (I ∖ D) κ := by
  classical
  apply equiv_iff_eq.mp
  intro k
  by_cases h : κ = k
  · rw [difference_lookup, get?_insert_eq h, get?_delete_eq h]
    rfl
  · rw [difference_lookup, get?_insert_ne h, get?_delete_ne h, difference_lookup]

private theorem difference_empty (I : IntersectionMap) : I ∖ (∅ : IntersectionMap) = I := by
  apply equiv_iff_eq.mp
  intro k
  rw [difference_lookup, get?_empty]
  rfl

private theorem difference_self (I : IntersectionMap) : I ∖ I = ∅ := by
  apply equiv_iff_eq.mp
  intro k
  rw [difference_lookup, get?_empty]
  cases get? I k <;> rfl

-- Pending keys and keys outside the kill set still carry their original phase.
-- The processed keys have zero counts and cannot be smaller than a pending key.
private theorem recursive_kill_pending (γa γ : GName) (A : AtomicMapF Bool) (I K R : IntersectionMap)
    (registered : K ⊆ I) (pending : R ⊆ K)
    (upward : ∀ κ n k m, get? K κ = some n → lft_strict κ k → get? I k = some m → get? K k = some m)
    (ordered : ∀ k m κ n, get? (K ∖ R) k = some m → get? R κ = some n → ¬ lft_strict k κ) :
    ⊢ (□ ∀ κ n (_ : get? K κ = some n), lft_dead (GF := GF) γa κ) -∗
      own_intersections γ I -∗
      intersection_entries (recursive_lifetime_entry γa γ A) (I ∖ (K ∖ R)) -∗
      intersection_entries (fun _ n => entry_dead n) (K ∖ R) ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ n => entry_dead n) K ∗
      intersection_entries (recursive_lifetime_entry γa γ A) (I ∖ K) := by
  classical
  induction R using (measure fun R : IntersectionMap => (LawfulFiniteMap.toList R).length).wf.induction with
  | h R ih =>
    iintro #Hdeath HI Hother Hdead
    by_cases hempty : R = ∅
    · subst R
      ieval (rewrite [difference_empty]) at Hother Hdead
      imodintro
      iframe HI Hother Hdead
    · obtain ⟨κ, n, hκ, hmax⟩ := largest_entry R hempty
      have hselected := pending κ n hκ
      have hlive : get? (I ∖ (K ∖ R)) κ = some n := by
        simp [difference_lookup, hκ, registered κ n hselected]
      have covered : ∀ k m, lft_strict κ k → get? I k = some m → get? (K ∖ R) k = some m := by
        intro k m hstrict hfound
        rw [difference_lookup, upward κ n k m hselected hstrict hfound]
        cases hr : get? R k with
        | none => rfl
        | some m' => exact (Nat.not_lt_of_ge (hmax k m' hr) (lft_strict_size hstrict)).elim
      have available : strict_subintersections I κ ⊆ delete (I ∖ (K ∖ R)) κ := by
        intro k m h
        obtain ⟨hstrict, hfound⟩ := (strict_subintersections_lookup I κ k m).mp h
        rw [get?_delete_ne (Ne.symm hstrict.2), difference_lookup, hfound]
        cases hd : get? (K ∖ R) k with
        | none => rfl
        | some m' => exact (ordered k m' κ n hd hκ hstrict).elim
      have hnext : K ∖ delete R κ = insert (K ∖ R) κ n := difference_delete hselected
      have ordered' : ∀ k m j p, get? (K ∖ delete R κ) k = some m →
          get? (delete R κ) j = some p → ¬ lft_strict k j := by
        intro k m j p hd hr hs
        have hj := delete_subset_self j p hr
        rw [hnext, get?_insert_some_iff] at hd
        rcases hd with ⟨rfl, _⟩ | ⟨_, hd⟩
        · exact Nat.not_lt_of_ge (hmax j p hj) (lft_strict_size hs)
        · exact ordered k m j p hd hj hs
      have smaller : (measure fun R : IntersectionMap => (LawfulFiniteMap.toList R).length).rel (delete R κ) R := by
        change (LawfulFiniteMap.toList (delete R κ)).length < (LawfulFiniteMap.toList R).length
        rw [(toList_delete hκ).length_eq]
        simp
      have fresh : get? (K ∖ R) κ = none := by simp [difference_lookup, hκ]
      iunfold intersection_entries at Hother
      icases (bigSepM_delete hlive).1 $$ Hother with ⟨Hentry, Hother⟩
      ihave Hother : intersection_entries (recursive_lifetime_entry γa γ A) (delete (I ∖ (K ∖ R)) κ) $$
        [Hother]
      · unfold intersection_entries
        iexact Hother
      imod recursive_kill_or_keep γa γ A I _ _ κ n covered available $$
        HI Hdead Hother Hentry (Hdeath $$ %κ %n %hselected) with ⟨HI, Hdead, Hother, Hentry⟩
      iapply ih (delete R κ) smaller (fun k m h => pending k m (delete_subset_self k m h)) ordered' $$
        Hdeath HI [Hother] [Hentry Hdead]
      · rw [hnext, difference_insert]
        iexact Hother
      · unfold intersection_entries
        rw [hnext, (bigSepM_insert fresh).to_eq]
        iframe Hentry Hdead

theorem recursive_intersection_kill_ordered (γa γ : GName) (A : AtomicMapF Bool) (I K : IntersectionMap)
    (registered : K ⊆ I)
    (upward : ∀ κ n k m, get? K κ = some n → lft_strict κ k → get? I k = some m → get? K k = some m) :
    ⊢ (□ ∀ κ n (_ : get? K κ = some n), lft_dead (GF := GF) γa κ) -∗
      own_intersections γ I -∗
      intersection_entries (recursive_lifetime_entry γa γ A) I ={↑borN ∪ ↑inhN}=∗
      own_intersections γ I ∗ intersection_entries (fun _ n => entry_dead n) K ∗
      intersection_entries (recursive_lifetime_entry γa γ A) (I ∖ K) := by
  have ordered : ∀ k m κ n, get? (K ∖ K) k = some m → get? K κ = some n → ¬ lft_strict k κ := by
    simp [difference_self, get?_empty]
  iintro #Hdeath HI Hentries
  iapply recursive_kill_pending γa γ A I K K registered (fun _ _ h => h) upward ordered $$
    Hdeath HI [Hentries] []
  · rw [difference_self, difference_empty]
    iexact Hentries
  · unfold intersection_entries
    rw [difference_self, bigSepM_empty.to_eq]
    iempintro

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

private theorem member_ne_of_absent {a b : AtomicLft} {κ : Lft} (ha : a ∉ κ) (hb : b ∈ κ) :
    a ≠ b := fun eq => ha (eq ▸ hb)

private theorem phase_update (γa γ : GName) (A A' : AtomicMapF Bool) (κ : Lft) (n : IntersectionNames)
    (live : lft_alive_in A κ → lft_alive_in A' κ) (dead : lft_dead_in A κ → lft_dead_in A' κ) :
    recursive_lifetime_entry (GF := GF) γa γ A κ n ⊢ recursive_lifetime_entry γa γ A' κ n := by
  unfold recursive_lifetime_entry
  iintro (⟨Hentry, %h⟩ | ⟨Hentry, %h⟩)
  · ileft
    have hnew := live h
    iframe Hentry %hnew
  · iright
    have hnew := dead h
    iframe Hentry %hnew

private theorem reassemble_after_end (γa γ : GName) (A : AtomicMapF Bool) (I : IntersectionMap) (a : AtomicLft) :
    ⊢ intersection_entries (fun _ n => entry_dead (GF := GF) n) (intersection_kill_set I a) -∗
      intersection_entries (recursive_lifetime_entry γa γ A) (I ∖ intersection_kill_set I a) -∗
      intersection_entries (recursive_lifetime_entry γa γ (insert A a false)) I := by
  iintro Hdead Hother
  iapply (split_affected (recursive_lifetime_entry γa γ (insert A a false)) I a).2
  unfold intersection_entries
  isplitl [Hdead]
  · iapply bigSepM_impl $$ Hdead
    iintro !> %κ %n %hfound Hentry
    have hmem := (intersection_kill_set_lookup I a κ n).mp hfound |>.1
    unfold recursive_lifetime_entry
    iright
    iframe Hentry
    ipureintro
    exact ⟨a, hmem, get?_insert_eq rfl⟩
  · iapply bigSepM_impl $$ Hother
    iintro !> %κ %n %hfound Hentry
    have hnot : a ∉ κ := by
      intro hmem
      rw [difference_lookup] at hfound
      cases hk : get? (intersection_kill_set I a) κ with
      | some m => simp [hk] at hfound
      | none =>
        have hi : get? I κ = some n := by simpa [hk] using hfound
        rw [(intersection_kill_set_lookup I a κ n).mpr ⟨hmem, hi⟩] at hk
        cases hk
    iapply phase_update γa γ A _ κ n _ _ $$ Hentry
    · exact fun hp b hb => (get?_insert_ne (member_ne_of_absent hnot hb)).trans (hp b hb)
    · rintro ⟨b, hb, hget⟩
      exact ⟨b, hb, (get?_insert_ne (member_ne_of_absent hnot hb)).trans hget⟩

theorem recursive_lifetime_ctx_persistent (γa γ : GName) :
    Persistent (recursive_lifetime_ctx (GF := GF) γa γ) := by
  unfold recursive_lifetime_ctx
  infer_instance

attribute [local instance] recursive_lifetime_ctx_persistent

theorem recursive_lifetime_end_singleton (γa γ : GName) (a : AtomicLft) :
    ⊢ recursive_lifetime_ctx (GF := GF) γa γ -∗
      lft_tok γa 1 ({a} : Lft) ={↑lftN}[∅]▷=∗ lft_dead γa ({a} : Lft) := by
  iintro #Hctx Htok
  iapply step_fupd_mask_mono LawfulSet.empty_subset LawfulSet.subset_refl
  have hwork : (↑borN ∪ ↑inhN : CoPset) ⊆ (↑lftN : CoPset) \ ↑mgmtN := by
    intro p hp
    rcases LawfulSet.mem_union.mp hp with hb | hi
    · exact LawfulSet.mem_diff.mpr ⟨nclose_subseteq lftN "bor" p hb,
        fun hm => ndot_ne_disjoint lftN (show "bor" ≠ "mgmt" by decide) p ⟨hb, hm⟩⟩
    · exact LawfulSet.mem_diff.mpr ⟨nclose_subseteq lftN "inh" p hi,
        fun hm => ndot_ne_disjoint lftN (show "inh" ≠ "mgmt" by decide) p ⟨hi, hm⟩⟩
  iunfold recursive_lifetime_ctx at Hctx
  imod inv_acc (N := mgmtN) (nclose_subseteq lftN "mgmt") $$ Hctx with ⟨Hbody, Hclose⟩
  icases Hbody with ⟨%A, %I, HA, HI, Hentries⟩
  imod HA with HA
  ieval (rewrite [lft_tok, BigSepMS.bigSepMS_singleton.to_eq]) at Htok
  imod iOwn_update_op (atomic_end_update (to_atomic_map A) a) $$ [$HA $Htok] with ⟨HA, Hd⟩
  ihave #Hd : lft_dead γa ({a} : Lft) $$ [Hd]
  · unfold lft_dead
    iexists a
    have hmem : a ∈ ({a} : Lft) := Iris.Std.mem_singleton_iff.mpr rfl
    iframe Hd %hmem
  imodintro
  inext
  let K := intersection_kill_set I a
  have registered : K ⊆ I := fun κ n h => (intersection_kill_set_lookup I a κ n).mp h |>.2
  have upward : ∀ κ n k m, get? K κ = some n → lft_strict κ k → get? I k = some m → get? K k = some m :=
    fun _ _ _ _ h hs hi => intersection_kill_set_upward I a h hs.1 hi
  ihave Hkill : (|={↑borN ∪ ↑inhN}=> own_intersections γ I ∗
      intersection_entries (fun _ n => entry_dead n) K ∗
      intersection_entries (recursive_lifetime_entry γa γ A) (I ∖ K)) $$ [HI Hentries]
  · iapply recursive_intersection_kill_ordered γa γ A I K registered upward $$ [] HI Hentries
    iintro !> %κ %n %hfound
    have hmem := (intersection_kill_set_lookup I a κ n).mp hfound |>.1
    iapply death_of_member γa hmem $$ Hd
  imod fupd_mask_mono hwork $$ Hkill with ⟨HI, Hdead, Hother⟩
  imod Hclose $$ [HA HI Hdead Hother] with _
  · inext
    iexists (insert A a false), I
    have update : to_atomic_map (insert A a false) = insert (to_atomic_map A) a dead := by
      unfold to_atomic_map
      simp only [map_insert, Bool.cond_false]
    rw [update]
    iframe HA HI
    iapply reassemble_after_end γa γ A I a $$ Hdead Hother
  imodintro
  iexact Hd

theorem recursive_lifetime_ctx_init (E : CoPset) :
    ⊢ |={E}=> ∃ γa γ, recursive_lifetime_ctx (GF := GF) γa γ := by
  imod iOwn_alloc (F := constOF (Auth AtomicMap)) (● (∅ : AtomicMap))
    (auth_valid.mpr unit_valid) with ⟨%γa, HA⟩
  imod iOwn_alloc (F := constOF (Auth IntersectionGhostMap)) (● (∅ : IntersectionGhostMap))
    (auth_valid.mpr unit_valid) with ⟨%γ, HI⟩
  iexists γa, γ
  unfold recursive_lifetime_ctx
  iapply inv_alloc
  inext
  iexists (∅ : AtomicMapF Bool), (∅ : IntersectionMap)
  simp only [to_atomic_map, own_intersections, to_intersection_map, map_empty,
    intersection_entries, bigSepM_empty.to_eq, sep_emp.to_eq]
  iframe HA HI

theorem recursive_lifetime_create (γa γ : GName) (E : CoPset) (hE : ↑lftN ⊆ E) :
    ⊢ recursive_lifetime_ctx (GF := GF) γa γ ={E}=∗ ∃ a : AtomicLft, lft_tok γa 1 ({a} : Lft) ∗
      □ (lft_tok γa 1 ({a} : Lft) ={↑lftN}[∅]▷=∗ lft_dead γa ({a} : Lft)) := by
  iintro #Hctx
  ihave Hinv : recursive_lifetime_ctx γa γ $$ Hctx
  iunfold recursive_lifetime_ctx at Hinv
  imod inv_acc (N := mgmtN) (nclose_subseteq' "mgmt" hE) $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with ⟨%A, %I, HA, HI, Hentries⟩
  imod HA with HA
  letI := Classical.instUnboundedHeapCompare (K := AtomicLft)
  obtain ⟨a, ha⟩ : ∃ a, get? A a = none := ⟨_, get?_fresh (H := trivial)⟩
  have fresh : get? (to_atomic_map A) a = none := by
    rw [to_atomic_map, get?_map, ha]
    rfl
  imod iOwn_update (atomic_alloc_update fresh) $$ HA with ⟨HA, Htok⟩
  imod Hclose $$ [HA HI Hentries] with _
  · inext
    iexists (insert A a true), I
    have update : to_atomic_map (insert A a true) = insert (to_atomic_map A) a (alive 1) := by
      unfold to_atomic_map
      simp only [map_insert, Bool.cond_true]
    rw [update]
    iframe HA HI
    unfold intersection_entries
    iapply bigSepM_impl $$ Hentries
    iintro !> %κ %n %_ Hentry
    have hlive (hp : lft_alive_in A κ) : lft_alive_in (insert A a true) κ := by
      intro b hb
      by_cases hab : a = b
      · exact get?_insert_eq hab
      · exact (get?_insert_ne hab).trans (hp b hb)
    have hdead (hp : lft_dead_in A κ) : lft_dead_in (insert A a true) κ := by
      obtain ⟨b, hb, hget⟩ := hp
      have hab : a ≠ b := by
        rintro rfl
        rw [ha] at hget
        cases hget
      exact ⟨b, hb, (get?_insert_ne hab).trans hget⟩
    iapply phase_update γa γ A _ κ n hlive hdead $$ Hentry
  imodintro
  iexists a
  ihave Hfull : lft_tok γa 1 ({a} : Lft) $$ [Htok]
  · rw [lft_tok, BigSepMS.bigSepMS_singleton.to_eq]
    iexact Htok
  iframe Hfull
  imodintro
  iapply recursive_lifetime_end_singleton γa γ a $$ Hctx

end Silmaril.Proofs.Semantics.Rust.RustBelt.Lifetime
