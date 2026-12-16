module

public import Silmaril.SSA.ConcurrentAudit.Ends.Defs

/-! New proofs for Neel Krishnaswami's T4 distinction between literal
ends and continuations tested at a type. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Ends.Proofs

open Nom SepAlg Machine
open scoped ProdAlg

noncomputable section

local instance : SepAlg P := (inferInstance : NomSepAlg ℕ P).toSepAlg

private abbrev Q : Finset ℕ → Set (Unit × P) := fun _ => Set.univ
private abbrev Sp : Finset ℕ → Set P := fun _ => ∅

theorem noInvent : M.NoInvent := by
  rintro ⟨f | _, v⟩ w O ho o hm
  · have h := heap_noInvent (𝔸 := ℕ) ⟨f, v⟩ w O ho o hm
    rw [ActSig.supp_act] at h ⊢
    exact h
  · obtain rfl := Option.some.inj ho
    obtain ⟨b, rfl⟩ := hm
    have hs : supp (𝔸 := ℕ) b = ∅ := by
      apply Finset.subset_empty.mp
      exact supp_subset (fun _ _ => by cases b <;> rfl)
    erw [Res.supp_mk, supp_prod, hs, Finset.empty_union, Finset.sdiff_empty]
    exact Finset.subset_union_right

private theorem unit_support (D : Finset ℕ) : Supports (↑D : Set ℕ) (Tree.ret () : T) :=
  fun π _ => Tree.smul_ret π ()

private theorem fork_support {D : Finset ℕ} (hd : 0 ∈ D) (b : Bool) :
    Supports (↑D : Set ℕ) (fork b) := by
  apply Pool.supports_node_fun (sd := D) (fun _ _ => rfl) _ subset_rfl
  intro π hπ r
  change π • reply b r = reply b (π • (r : ℕ ⊕ PUnit))
  cases r with
  | inl x =>
    have h : π x = 0 ↔ x = 0 := by
      have e := hπ 0 hd
      exact ⟨fun ex => π.injective (ex.trans e.symm), fun ex => ex ▸ e⟩
    change π • (if b = true ∧ x = 0 then ⊥ else Tree.ret () : T) =
      if b = true ∧ π x = 0 then ⊥ else Tree.ret ()
    simp only [h]
    split
    · exact Tree.smul_bot _
    · exact unit_support D π hπ
  | inr => exact stopTree_supports _ π hπ

private theorem pick_support {D : Finset ℕ} (hd : 0 ∈ D) (b : Bool) :
    Supports (↑D : Set ℕ) (pick b) := by
  apply Pool.supports_node_fun (sd := D) (fun _ _ => rfl) _ subset_rfl
  intro π hπ r
  cases r <;> exact fork_support hd _ π hπ

theorem precise : Precise sem () := by
  intro a b c ha hb
  exact fun _ _ => (show b = input from ha).trans (show c = input from hb).symm

private theorem parent {D : Finset ℕ} (hd : 0 ∈ D) {a : ℕ} (ha : a ∉ D) (b : Bool) :
    reply b (.inl a) = Tree.ret () := by
  have : a ≠ 0 := fun eq => ha (eq ▸ hd)
  simp [reply, this]

private theorem fork_safe {D : Finset ℕ} (hd : 0 ∈ D) (b : Bool) :
    M.SafeD sem Q Sp D (fork b) input := by
  refine safeD_fork (fork_support hd b) precise (pc := input) rfl (join_emp input)
    fun a ha => ⟨safeD_stop (stopTree_supports _) rfl, fun _ _ => ?_⟩
  rw [parent hd ha]
  exact safeD_ret (unit_support _) trivial

private theorem fork_eq {D : Finset ℕ} (hd : 0 ∈ D) (b : Bool) :
    M.TEq sem Q Sp D (fork b) (fork false) input := by
  refine TEq.thr (by simp [input, supp_emp]) (fork_safe hd b) (fork_safe hd false) ?_
  rintro G hG r m D' p' ⟨pc, pp, e, j, a, ha, rfl, hr⟩
  obtain rfl : pc = input := e
  obtain rfl : pp = input := join_func (join_comm (join_emp pp)) j
  rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, j'⟩
  · exact teq_stop (by simp [input, supp_emp]) rfl
  · obtain rfl := join_func j' (join_comm (join_emp _))
    rw [parent (hG hd) ha, parent (hG hd) ha]
    have hu : supp (𝔸 := ℕ) () ⊆ G := supp_subset (fun _ _ => rfl)
    exact TEq.ret (by rw [supp_hdl]; exact Finset.insert_subset_insert _ hu) (unit_support _) trivial

theorem typed :
    M.TEq sem (fun _ => Set.univ) (fun _ => ∅) {0} (pick true) (pick false) input := by
  have hd : 0 ∈ ({0} : Finset ℕ) := by simp
  refine TEq.act (ExecGhost.choice_equivariant heap_equivariant) noInvent Heap.w1
    (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) (by simp [input, supp_emp])
    (pick_support hd true) (pick_support hd false) ?_
  intro g w j
  refine ⟨(by intro e; cases e), fun _ b _ st _ => ?_⟩
  obtain ⟨-, rfl⟩ := (ExecGhost.flip_step (heapMachine ℕ) b).mp st
  refine ⟨_, j, ?_⟩
  cases b <;> exact fork_eq (Finset.mem_union_left _ (Finset.mem_union_left _ hd)) _

private abbrev Z := Tree.End ℕ Unit S Unit

private def label (b : Bool) : Z := .inr (Tree.fs ℕ (fork b))
private def leaf (b : Bool) : Tree S.R Z := Tree.ret (label b)

private theorem cut (b : Bool) :
    Tree.cut (pick b) = ExecGhost.choose (leaf false) (leaf b) := by
  unfold pick
  erw [Tree.cut_node]
  apply congrArg (Tree.node (R := S.R) (ExecGhost.flip _))
  funext y
  cases y <;> exact Tree.cut_thr _ _ _

private theorem avoids (b : Bool) : Avoids (∅ : Finset ℕ) (leaf b) :=
  ⟨supp (label b), supports_ret_of_supp subset_rfl, Finset.disjoint_empty_left _⟩

private theorem different : label true ≠ label false := by
  intro eq
  have e := congrArg Subtype.val (Sum.inr.inj eq)
  have hd : 0 ∈ ({0} : Finset ℕ) := by simp
  rw [Tree.fs_val (fork_support hd true), Tree.fs_val (fork_support hd false)] at e
  have h := congrFun (Tree.node_inj e) (Sum.inl 0)
  exact Tree.bot_ne_ret () h

theorem two_ends : ¬ M.OneOut (Tree.cut (pick true)) input.1 := by
  have ex (b : Bool) : M.ExitsTo (Tree.cut (pick true)) input.1 (Res.mk ∅ (label b, input.1)) := by
    rw [cut]
    refine ⟨∅, label b, input.1, ?_, rfl⟩
    apply (ExecGhost.shows_choose (heapMachine ℕ) (avoids false) (avoids true)
      (.exit ∅ (label b) input.1)).mpr
    cases b
    · exact .inl (.ret _ _)
    · exact .inr (.ret _ _)
  rintro ⟨_, ⟨_, hn⟩ | ⟨_, _, _, hu⟩⟩
  · exact hn _ (ex true)
  · exact different (congrArg Prod.fst
      (Res.eq_of_mk_eq_mk_empty ((hu _ (ex true)).trans (hu _ (ex false)).symm)).1)

private theorem one_end (w : W) : M.OneOut (Tree.cut (pick false)) w := by
  rw [cut]
  have test := ExecGhost.flip_discard (heapMachine ℕ) (w := w) (avoids false)
  refine ⟨fun h => M.not_faults_ret ((test .fault).mp h),
    .inr ⟨Res.mk ∅ (label false, w), ⟨∅, _, _, (test (.exit ∅ _ _)).mpr (.ret _ _), rfl⟩,
      fun h => M.not_diverges_ret ((test .diverge).mp h), ?_⟩⟩
  rintro o ⟨B, z, w', e, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := M.exits_ret_iff.mp ((test (.exit B z w')).mp e)
  rfl

private theorem at_fork {D : Finset ℕ} (hd : 0 ∈ D) (p : P) :
    M.SafeDF sem (M.PiSafe sem M.psiDet gen) Q Sp D (fork false) p := by
  refine safeDF_fork (fork_support hd false) precise (pc := input) rfl (join_comm (join_emp p))
    fun a ha => ⟨?_, fun _ _ => ?_⟩
  · exact piSafe_thr (psiDet_ret _ _ _) (.inr rfl) (safeDF_stop (stopTree_supports _) rfl)
  · rw [parent hd ha]
    exact piSafe_ret (unit_support _) (psiDet_ret _ _ _) trivial

private theorem only_label {D D' : Finset ℕ} {h h' : W} {z : Z}
    (e : M.SegEnd D (Tree.cut (pick false)) h D' z h') : z = label false := by
  have eq : Tree.cut (pick false) =
      (Tree.op (ExecGhost.flip (heapSig ℕ))).bind (fun _ => leaf false) := by
    rw [cut, Tree.op, Tree.bind_node]
    apply congrArg (Tree.node (R := S.R) (ExecGhost.flip _))
    funext b
    erw [Tree.ret_bind]
    cases b <;> rfl
  rw [eq] at e
  obtain ⟨_, _, _, _, end'⟩ := e.of_bind
  exact end'.of_ret.1

theorem det :
    M.PiSafe sem M.psiDet gen (fun _ => Set.univ) (fun _ => ∅) {0} (pick false) input := by
  have hd : 0 ∈ ({0} : Finset ℕ) := by simp
  apply PiSafe.fold
  refine ⟨pick_support hd false, fun _ _ _ w _ => one_end w, fun _ _ _ _ => trivial,
    fun D t h e => ?_⟩
  have ht := Sum.inr.inj (only_label e)
  rw [ht, Tree.fs_val (fork_support hd false)]
  refine ⟨fun a k eq => ?_, at_fork (e.subset hd) _⟩
  exact .inl (congrArg ActSig.Act.kind (Tree.node_act_inj eq).symm)

theorem not_det :
    ¬ M.PiSafe sem M.psiDet gen (fun _ => Set.univ) (fun _ => ∅) {0} (pick true) input :=
  fun hs => two_ends (hs.unfold.seg _ rfl _ _ (join_emp _))

theorem localAct : ∀ a, M.LocalAct a := by
  rintro ⟨f | u, v⟩
  · have h := heap_localAct (𝔸 := ℕ) ⟨f, v⟩
    refine ⟨h.safe, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ nf j he hm sub hd hw
      rw [ActSig.supp_act] at hd
      exact h.frame nf j he hm sub (by rw [ActSig.supp_act]; exact hd) hw
    · intro _ _ _ _ _ _ _ _ _ _ nf j he hm sub hd hw j' j₂ hg₂
      rw [ActSig.supp_act] at hd
      exact h.move nf j he hm sub (by rw [ActSig.supp_act]; exact hd) hw j' j₂ hg₂
  · cases u
    cases v
    refine ⟨(fun _ _ e => by cases e), ?_, ?_⟩
    · intro h g w O B b w' _ j he hm hb _ hw
      obtain ⟨-, rfl⟩ := (ExecGhost.flip_step (heapMachine ℕ) b).mp ⟨O, he, hm, hb, hw⟩
      exact ⟨_, j⟩
    · intro h g w O B b w' h' g₂ w₂ _ j he hm hb _ hw j' j₂ _
      obtain ⟨rfl, rfl⟩ := (ExecGhost.flip_step (heapMachine ℕ) b).mp ⟨O, he, hm, hb, hw⟩
      obtain rfl := join_cancel j' j
      exact ⟨w₂, _, j₂, rfl, ⟨b, rfl⟩⟩

theorem not_keepsSeg : ¬ M.KeepsSeg sem M.psiDet gen := by
  intro keep
  have eq : M.TEq sem Q (fun _ => Set.univ) {0} (pick true) (pick false) input :=
    typed.weaken subset_rfl (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.subset_univ _)
  have sub : supp input ⊆ ({0} : Finset ℕ) := by simp [input, supp_emp]
  exact two_ends (keep subset_rfl subset_rfl eq.unfold.safe sub sub eq det _ rfl _ _ (join_emp _))

end
end SSA.ConcurrentAudit.Ends.Proofs
