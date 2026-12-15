module

public import Silmaril.SSA.Krishnaswami.Thread.Run.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Run.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

section Shapes

omit [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

theorem proof_ended_node_iff {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} :
    Ended (Tree.node a κ) ↔ a.kind = .inr .stop := by
  constructor
  · rintro (⟨x, h⟩ | ⟨κ', h⟩)
    · exact (Tree.ret_ne_node x a κ h.symm).elim
    · rw [Tree.node_act_inj h]
  · intro h
    obtain ⟨k, v⟩ := a
    obtain rfl : k = .inr .stop := h
    exact Or.inr ⟨κ, rfl⟩

theorem proof_not_ended_node {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    (h : a.kind ≠ .inr .stop) : ¬ Ended (Tree.node a κ) := fun hE => h (proof_ended_node_iff.1 hE)

theorem proof_not_ended_join (a : 𝔸) (κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .join, a⟩ κ) := proof_not_ended_node fun h => nomatch h

theorem proof_not_ended_acquire (ℓ : 𝔸) (κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X) :
    ¬ Ended (Tree.node ⟨.inr .acquire, ℓ⟩ κ) := proof_not_ended_node fun h => nomatch h

theorem proof_thr_cases (t : Tree (thrSig 𝔸 S).R X) :
    t = ⊥ ∨ (∃ x, t = Tree.ret x) ∨ (∃ k v κ, t = Tree.node ⟨.inl k, v⟩ κ) ∨
    (∃ κ, t = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ) ∨
    (∃ κ, t = Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) ∨
    (∃ (a : 𝔸) (κ : _), t = Tree.node ⟨.inr .join, a⟩ κ) ∨
    (∃ (a : 𝔸) (κ : _), t = Tree.node ⟨.inr .detach, a⟩ κ) ∨
    (∃ κ, t = Tree.node ⟨.inr .newlock, PUnit.unit⟩ κ) ∨
    (∃ (ℓ : 𝔸) (κ : _), t = Tree.node ⟨.inr .acquire, ℓ⟩ κ) ∨
    (∃ (ℓ : 𝔸) (κ : _), t = Tree.node ⟨.inr .release, ℓ⟩ κ) ∨
    (∃ (ℓ : 𝔸) (κ : _), t = Tree.node ⟨.inr .destroy, ℓ⟩ κ) := by
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨x, rfl⟩)
  · cases k with
    | inl k => exact Or.inr (Or.inr (Or.inl ⟨k, v, κ, rfl⟩))
    | inr k =>
      cases k with
      | fork => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨κ, rfl⟩)))
      | stop => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨κ, rfl⟩))))
      | join => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, κ, rfl⟩)))))
      | detach => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, κ, rfl⟩))))))
      | newlock =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨κ, rfl⟩)))))))
      | acquire =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨v, κ, rfl⟩))))))))
      | release =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨v, κ, rfl⟩)))))))))
      | destroy =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨v, κ, rfl⟩)))))))))

end Shapes

namespace St

theorem proof_tree_inl (σ : St 𝔸 S X) (a : 𝔸) :
    σ.tree (Sum.inl a) = (σ.thr.val a).map fun e => e.1.1 := rfl

theorem proof_inl_mem_threads {σ : St 𝔸 S X} {a : 𝔸} : Sum.inl a ∈ σ.threads ↔ a ∈ σ.thr.dom :=
  Finset.inl_mem_disjSum

theorem proof_main_mem_threads (σ : St 𝔸 S X) : Thr.main ∈ σ.threads :=
  Finset.inr_mem_disjSum.2 (Finset.mem_univ _)

theorem proof_mem_threads {σ : St 𝔸 S X} {i : Thr 𝔸} : i ∈ σ.threads ↔ ∃ t, σ.tree i = some t := by
  cases i with
  | inl a =>
    rw [proof_inl_mem_threads, FMap.mem_dom_iff, proof_tree_inl]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e.1.1, by rw [he]; rfl⟩
    · rintro ⟨t, ht⟩
      cases e : σ.thr.val a with
      | none => rw [e] at ht; cases ht
      | some p => exact ⟨p, rfl⟩
  | inr u => exact ⟨fun _ => ⟨_, rfl⟩, fun _ => proof_main_mem_threads σ⟩

theorem proof_setTree_inl_some {σ : St 𝔸 S X} {a : 𝔸} {e : FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode}
    (h : σ.thr.val a = some e) (t : Tree (thrSig 𝔸 S).R X) :
    σ.setTree (Sum.inl a) t = mk σ.main (σ.thr.insert a (Tree.fs 𝔸 t, e.2)) σ.lk := by
  simp only [setTree, h]

theorem proof_setTree_inl_none {σ : St 𝔸 S X} {a : 𝔸} (h : σ.thr.val a = none)
    (t : Tree (thrSig 𝔸 S).R X) : σ.setTree (Sum.inl a) t = σ := by
  simp only [setTree, h]

theorem proof_lk_setTree (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.setTree i t).lk = σ.lk := by
  cases i with
  | inl a =>
    cases e : σ.thr.val a with
    | none => rw [proof_setTree_inl_none e]
    | some p => rw [proof_setTree_inl_some e]; rfl
  | inr u => rfl

theorem proof_thr_dom_setTree (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.setTree i t).thr.dom = σ.thr.dom := by
  cases i with
  | inl a =>
    cases e : σ.thr.val a with
    | none => rw [proof_setTree_inl_none e]
    | some p =>
      rw [proof_setTree_inl_some e, thr_mk, FMap.dom_insert]
      exact Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some e)
  | inr u => rfl

theorem proof_tree_setTree_self {σ : St 𝔸 S X} {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (hi : i ∈ σ.threads) (ht : HasSupp t) : (σ.setTree i t).tree i = some t := by
  obtain ⟨s, hs⟩ := ht
  cases i with
  | inl a =>
    obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 (proof_inl_mem_threads.1 hi)
    rw [proof_setTree_inl_some he, proof_tree_inl, thr_mk, FMap.val_insert_self]
    exact congrArg some (Tree.fs_val hs)
  | inr u => exact congrArg some (Tree.fs_val hs)

theorem proof_tree_setTree_of_ne {σ : St 𝔸 S X} {i j : Thr 𝔸} (h : j ≠ i)
    (t : Tree (thrSig 𝔸 S).R X) : (σ.setTree i t).tree j = σ.tree j := by
  cases i with
  | inl a =>
    cases e : σ.thr.val a with
    | none => rw [proof_setTree_inl_none e]
    | some p =>
      rw [proof_setTree_inl_some e]
      cases j with
      | inl b =>
        have hb : b ≠ a := fun hh => h (congrArg Sum.inl hh)
        rw [proof_tree_inl, proof_tree_inl, thr_mk, FMap.val_insert_of_ne _ hb]
      | inr v => rfl
  | inr u =>
    cases j with
    | inl b => rfl
    | inr v => exact (h rfl).elim

theorem proof_mode_setTree (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) (a : 𝔸) :
    (σ.setTree i t).mode a = σ.mode a := by
  cases i with
  | inl b =>
    cases e : σ.thr.val b with
    | none => rw [proof_setTree_inl_none e]
    | some p =>
      rw [proof_setTree_inl_some e]
      unfold mode
      rw [thr_mk]
      by_cases hab : a = b
      · subst hab
        rw [FMap.val_insert_self, e]
        rfl
      · rw [FMap.val_insert_of_ne _ hab]
  | inr u => rfl

theorem proof_tree_addThr_self (σ : St 𝔸 S X) (a : 𝔸) {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    (σ.addThr a t).tree (Sum.inl a) = some t := by
  obtain ⟨s, hs⟩ := ht
  unfold addThr
  rw [proof_tree_inl, thr_mk, FMap.val_insert_self]
  exact congrArg some (Tree.fs_val hs)

theorem proof_tree_addThr_of_ne {σ : St 𝔸 S X} {a : 𝔸} {j : Thr 𝔸} (h : j ≠ Sum.inl a)
    (t : Tree (thrSig 𝔸 S).R X) : (σ.addThr a t).tree j = σ.tree j := by
  cases j with
  | inl b =>
    have hb : b ≠ a := fun hh => h (congrArg Sum.inl hh)
    unfold addThr
    rw [proof_tree_inl, proof_tree_inl, thr_mk, FMap.val_insert_of_ne _ hb]
  | inr v => rfl

theorem proof_thr_dom_addThr (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.addThr a t).thr.dom = insert a σ.thr.dom := rfl

theorem proof_threads_addThr (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    (σ.addThr a t).threads = insert (Sum.inl a) σ.threads := by
  ext i
  cases i with
  | inl b =>
    rw [proof_inl_mem_threads, proof_thr_dom_addThr, Finset.mem_insert, Finset.mem_insert, proof_inl_mem_threads,
      Sum.inl.injEq]
  | inr u =>
    exact ⟨fun _ => Finset.mem_insert_of_mem (proof_main_mem_threads σ), fun _ => proof_main_mem_threads _⟩

theorem proof_tree_dropThr_of_ne {σ : St 𝔸 S X} {a : 𝔸} {j : Thr 𝔸} (h : j ≠ Sum.inl a) :
    (σ.dropThr a).tree j = σ.tree j := by
  cases j with
  | inl b =>
    have hb : b ≠ a := fun hh => h (congrArg Sum.inl hh)
    unfold dropThr
    rw [proof_tree_inl, proof_tree_inl, thr_mk, FMap.val_erase_of_ne _ hb]
  | inr v => rfl

theorem proof_thr_dom_dropThr (σ : St 𝔸 S X) (a : 𝔸) : (σ.dropThr a).thr.dom = σ.thr.dom.erase a := rfl

theorem proof_threads_dropThr (σ : St 𝔸 S X) (a : 𝔸) :
    (σ.dropThr a).threads = σ.threads.erase (Sum.inl a) := by
  ext i
  cases i with
  | inl b =>
    rw [proof_inl_mem_threads, proof_thr_dom_dropThr, Finset.mem_erase, Finset.mem_erase, proof_inl_mem_threads,
      ne_eq, ne_eq, Sum.inl.injEq]
  | inr u =>
    exact ⟨fun _ => Finset.mem_erase.2 ⟨fun h => (nomatch h), proof_main_mem_threads σ⟩,
      fun _ => proof_main_mem_threads _⟩

theorem proof_detach_some {σ : St 𝔸 S X} {a : 𝔸} {e : FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode}
    (h : σ.thr.val a = some e) :
    σ.detach a = mk σ.main (σ.thr.insert a (e.1, ThrMode.detached)) σ.lk := by
  simp only [detach, h]

theorem proof_detach_none {σ : St 𝔸 S X} {a : 𝔸} (h : σ.thr.val a = none) : σ.detach a = σ := by
  simp only [detach, h]

theorem proof_tree_detach (σ : St 𝔸 S X) (a : 𝔸) (j : Thr 𝔸) : (σ.detach a).tree j = σ.tree j := by
  cases e : σ.thr.val a with
  | none => rw [proof_detach_none e]
  | some p =>
    rw [proof_detach_some e]
    cases j with
    | inl b =>
      rw [proof_tree_inl, proof_tree_inl, thr_mk]
      by_cases hb : b = a
      · subst hb
        rw [FMap.val_insert_self, e]
        rfl
      · rw [FMap.val_insert_of_ne _ hb]
    | inr v => rfl

theorem proof_thr_dom_detach (σ : St 𝔸 S X) (a : 𝔸) : (σ.detach a).thr.dom = σ.thr.dom := by
  cases e : σ.thr.val a with
  | none => rw [proof_detach_none e]
  | some p =>
    rw [proof_detach_some e, thr_mk, FMap.dom_insert]
    exact Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some e)

theorem proof_mode_detach_self {σ : St 𝔸 S X} {a : 𝔸} (h : a ∈ σ.thr.dom) :
    (σ.detach a).mode a = some ThrMode.detached := by
  obtain ⟨e, he⟩ := FMap.mem_dom_iff.1 h
  rw [proof_detach_some he]
  unfold mode
  rw [thr_mk, FMap.val_insert_self]
  rfl

theorem proof_mode_detach_of_ne {σ : St 𝔸 S X} {a b : 𝔸} (h : b ≠ a) :
    (σ.detach a).mode b = σ.mode b := by
  cases e : σ.thr.val a with
  | none => rw [proof_detach_none e]
  | some p =>
    rw [proof_detach_some e]
    unfold mode
    rw [thr_mk, FMap.val_insert_of_ne _ h]

theorem proof_joinable_iff {σ : St 𝔸 S X} {a : 𝔸} : σ.Joinable a ↔ σ.mode a = some ThrMode.joinable := by
  unfold Joinable mode
  cases σ.thr.val a with
  | none => simp
  | some p =>
    obtain ⟨t, m⟩ := p
    simp

private theorem val_joinable_iff {σ : St 𝔸 S X} {a : 𝔸} {P : Tree (thrSig 𝔸 S).R X → Prop} :
    (∃ t : FsTree 𝔸 (thrSig 𝔸 S) X, σ.thr.val a = some (t, ThrMode.joinable) ∧ P t.1) ↔
      σ.mode a = some ThrMode.joinable ∧ ∃ t, σ.tree (Sum.inl a) = some t ∧ P t := by
  unfold mode
  rw [proof_tree_inl]
  cases σ.thr.val a with
  | none => simp
  | some p =>
    obtain ⟨t, m⟩ := p
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨t', ⟨rfl, rfl⟩, hP⟩
      exact ⟨rfl, _, rfl, hP⟩
    · rintro ⟨rfl, t', rfl, hP⟩
      exact ⟨t, ⟨rfl, rfl⟩, hP⟩

theorem proof_joinReady_iff {σ : St 𝔸 S X} {a : 𝔸} :
    σ.JoinReady a ↔
      σ.mode a = some ThrMode.joinable ∧ ∃ t, σ.tree (Sum.inl a) = some t ∧ Ended t :=
  val_joinable_iff

theorem proof_joinWait_iff {σ : St 𝔸 S X} {a : 𝔸} :
    σ.JoinWait a ↔
      σ.mode a = some ThrMode.joinable ∧ ∃ t, σ.tree (Sum.inl a) = some t ∧ ¬ Ended t :=
  val_joinable_iff (P := fun t => ¬ Ended t)

theorem proof_done_iff {σ : St 𝔸 S X} {x : X} :
    σ.Done x ↔
      σ.tree Thr.main = some (Tree.ret x) ∧ ∀ i t, σ.tree i = some t → Ended t := by
  constructor
  · rintro ⟨hm, hc⟩
    refine ⟨congrArg some hm, fun i t ht => ?_⟩
    cases i with
    | inl a =>
      rw [proof_tree_inl] at ht
      cases e : σ.thr.val a with
      | none => rw [e] at ht; cases ht
      | some p =>
        rw [e] at ht
        obtain rfl : p.1.1 = t := Option.some.inj ht
        exact hc a p e
    | inr u =>
      obtain rfl : σ.main.1 = t := Option.some.inj ht
      exact Or.inl ⟨x, hm⟩
  · rintro ⟨hm, hc⟩
    exact ⟨Option.some.inj hm, fun a e he => hc (Sum.inl a) e.1.1 (by rw [proof_tree_inl, he]; rfl)⟩

theorem Done.proof_unique {σ : St 𝔸 S X} {x y : X} (hx : σ.Done x) (hy : σ.Done y) : x = y :=
  Tree.ret_inj (hx.1.symm.trans hy.1)

theorem proof_thr_init (c : Tree (thrSig 𝔸 S).R X) : (St.init c).thr = FMap.empty := rfl

theorem proof_threads_init (c : Tree (thrSig 𝔸 S).R X) : (St.init c).threads = {Thr.main} := by
  ext i
  cases i with
  | inl a =>
    rw [proof_inl_mem_threads, proof_thr_init, FMap.dom_empty]
    exact ⟨fun h => (Finset.notMem_empty a h).elim, fun h => nomatch Finset.mem_singleton.1 h⟩
  | inr u => exact ⟨fun _ => Finset.mem_singleton_self _, fun _ => proof_main_mem_threads _⟩

theorem proof_supports_of {σ : St 𝔸 S X} {D : Finset 𝔸} (hm : Supports (↑D : Set 𝔸) σ.main.1)
    (ht : ∀ a e, σ.thr.val a = some e → Supports (↑D : Set 𝔸) e.1.1) (hd : σ.thr.dom ⊆ D)
    (hl : σ.lk.dom ⊆ D) : Supports (↑D : Set 𝔸) σ := by
  intro π hπ
  show mk (π • σ.main) (π • σ.thr) (π • σ.lk) = mk σ.main σ.thr σ.lk
  have h1 : π • σ.main = σ.main := Subtype.ext (hm π hπ)
  have h2 : π • σ.thr = σ.thr :=
    FMap.smul_eq_self (fun a ha => hπ a (Finset.mem_coe.2 (hd ha)))
      fun a e he => Prod.ext (Subtype.ext (ht a e he π hπ)) rfl
  have h3 : π • σ.lk = σ.lk :=
    FMap.smul_eq_self (fun a ha => hπ a (Finset.mem_coe.2 (hl ha))) fun _ _ _ => rfl
  rw [h1, h2, h3]

theorem proof_supports_main {σ : St 𝔸 S X} {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) σ) :
    Supports (↑D : Set 𝔸) σ.main.1 := fun π hπ =>
  congrArg (fun τ : St 𝔸 S X => τ.main.1) (h π hπ)

theorem proof_supports_tree_of_dom {σ : St 𝔸 S X} {D : Finset 𝔸} (h : Supports (↑D : Set 𝔸) σ)
    (hd : σ.thr.dom ⊆ D) {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X} (e : σ.tree i = some t) :
    Supports (↑D : Set 𝔸) t := by
  cases i with
  | inl a =>
    intro π hπ
    rw [proof_tree_inl] at e
    cases he : σ.thr.val a with
    | none => rw [he] at e; cases e
    | some p =>
      rw [he] at e
      obtain rfl : p.1.1 = t := Option.some.inj e
      have ha : π⁻¹ a = a := by
        conv_lhs => rw [← hπ a (Finset.mem_coe.2 (hd (FMap.mem_dom_of_eq_some he)))]
        exact FinPerm.inv_apply_self π a
      have hv := congrArg (fun τ : St 𝔸 S X => τ.thr.val a) (h π hπ)
      simp only [smul_thr, FMap.smul_val, ha, he, Option.map_some, Option.some.injEq] at hv
      exact congrArg (fun q : FsTree 𝔸 (thrSig 𝔸 S) X × ThrMode => q.1.1) hv
  | inr u =>
    obtain rfl : σ.main.1 = t := Option.some.inj e
    exact proof_supports_main h

theorem proof_mem_enabled {σ : St 𝔸 S X} {i : Thr 𝔸} : i ∈ σ.enabled ↔ σ.Enabled i := by
  classical
  exact Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨t, ht, _⟩ => proof_mem_threads.2 ⟨t, ht⟩)

theorem proof_enabledT_acquire_iff {σ : St 𝔸 S X} {ℓ : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X} :
    σ.EnabledT (Tree.node ⟨.inr .acquire, ℓ⟩ κ) ↔ σ.lk.val ℓ ≠ some LockSt.held := by
  constructor
  · exact fun h => h.2.1 ℓ κ rfl
  · intro h
    refine ⟨proof_not_ended_acquire ℓ κ, fun ℓ' κ' e => ?_, fun a κ' e => ?_⟩
    · cases Tree.node_act_inj e
      exact h
    · exact nomatch congrArg ActSig.Act.kind (Tree.node_act_inj e)

theorem proof_enabledT_join_iff {σ : St 𝔸 S X} {a : 𝔸}
    {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X} :
    σ.EnabledT (Tree.node ⟨.inr .join, a⟩ κ) ↔ ¬ σ.JoinWait a := by
  constructor
  · exact fun h => h.2.2 a κ rfl
  · intro h
    refine ⟨proof_not_ended_join a κ, fun ℓ κ' e => ?_, fun a' κ' e => ?_⟩
    · exact nomatch congrArg ActSig.Act.kind (Tree.node_act_inj e)
    · cases Tree.node_act_inj e
      exact h

end St

theorem proof_retIf_pos {p : Prop} (h : p) (σ : St 𝔸 S X) : retIf p σ = Tree.ret σ := by
  unfold retIf
  exact ite_eq_left h

theorem proof_retIf_neg {p : Prop} (h : ¬ p) (σ : St 𝔸 S X) : retIf p σ = abort := by
  unfold retIf
  exact ite_eq_right h

theorem proof_step_none {σ : St 𝔸 S X} {i : Thr 𝔸} (h : σ.tree i = none) : step σ i = ⊥ := by
  simp only [step, h]

theorem proof_step_some {σ : St 𝔸 S X} {i : Thr 𝔸} {t : Tree (thrSig 𝔸 S).R X}
    (h : σ.tree i = some t) : step σ i = t.elim (fun _ => ⊥) (stepNode σ i) ⊥ := by
  simp only [step, h]

theorem proof_step_node {σ : St 𝔸 S X} {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X} (h : σ.tree i = some (Tree.node a κ)) :
    step σ i = stepNode σ i a κ := by
  rw [proof_step_some h, Tree.elim_node]

theorem proof_step_bot {σ : St 𝔸 S X} {i : Thr 𝔸} (h : σ.tree i = some ⊥) : step σ i = ⊥ := by
  rw [proof_step_some h, Tree.elim_bot]

theorem proof_step_ret {σ : St 𝔸 S X} {i : Thr 𝔸} {x : X} (h : σ.tree i = some (Tree.ret x)) :
    step σ i = ⊥ := by
  rw [proof_step_some h, Tree.elim_ret]

theorem proof_body_done {σ : St 𝔸 S X} {x : X} (h : σ.Done x) : body σ = Tree.ret (Sum.inl x) := by
  have hex : ∃ x, σ.Done x := ⟨x, h⟩
  unfold body
  rw [dite_eq_left hex, hex.choose_spec.proof_unique h]

theorem proof_body_pick {σ : St 𝔸 S X} (h : ¬ ∃ x, σ.Done x) :
    body σ = Tree.node ⟨.inr .pick, ⟨σ.enabled⟩⟩ fun i =>
      (step σ i).bind fun σ' => Tree.ret (Sum.inr σ') := by
  unfold body
  rw [dite_eq_right h]

theorem proof_run_eq (σ : St 𝔸 S X) : run σ = (body σ).bind (Sum.elim Tree.ret run) :=
  Tree.dagger_fix body σ

theorem proof_run_pick {σ : St 𝔸 S X} (h : ¬ ∃ x, σ.Done x) :
    run σ = Tree.node ⟨.inr .pick, ⟨σ.enabled⟩⟩ fun i => (step σ i).bind run := by
  rw [proof_run_eq, proof_body_pick h, Tree.bind_node]
  congr 1
  funext i
  rw [Tree.bind_assoc]
  congr 1
  funext σ'
  rw [Tree.ret_bind]
  rfl

theorem proof_ended_smul {π : FinPerm 𝔸} {t : Tree (thrSig 𝔸 S).R X} : Ended (π • t) ↔ Ended t := by
  have key : ∀ (π : FinPerm 𝔸) (t : Tree (thrSig 𝔸 S).R X), Ended t → Ended (π • t) := by
    rintro π t (⟨x, rfl⟩ | ⟨κ, rfl⟩)
    · exact Or.inl ⟨π • x, Tree.smul_ret π x⟩
    · exact Or.inr ⟨_, Tree.smul_node π _ κ⟩
  refine ⟨fun h => ?_, key π t⟩
  have := key π⁻¹ _ h
  rwa [inv_smul_smul] at this

omit [DecidableEq 𝔸] in
private theorem mem_image_smul {α : Type*} [DecidableEq α] [MulAction (FinPerm 𝔸) α]
    {π : FinPerm 𝔸} {s : Finset α} {i : α} : i ∈ s.image (π • ·) ↔ π⁻¹ • i ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rwa [inv_smul_smul]
  · exact fun h => ⟨π⁻¹ • i, h, smul_inv_smul π i⟩

namespace St

theorem proof_smul_tree (π : FinPerm 𝔸) (σ : St 𝔸 S X) (i : Thr 𝔸) :
    (π • σ).tree (π • i) = (σ.tree i).map fun t => π • t := by
  cases i with
  | inl a =>
    show (π • σ).tree (Sum.inl (π a)) = _
    rw [proof_tree_inl, proof_tree_inl, smul_thr, FMap.smul_val, FinPerm.inv_apply_self]
    cases σ.thr.val a with
    | none => rfl
    | some e => rfl
  | inr u => rfl

private theorem exists_tree_smul {P Q : Tree (thrSig 𝔸 S).R X → Prop} (π : FinPerm 𝔸)
    (σ : St 𝔸 S X) (i : Thr 𝔸) (hP : ∀ t, P (π • t) ↔ Q t) :
    (∃ t, (π • σ).tree (π • i) = some t ∧ P t) ↔ ∃ t, σ.tree i = some t ∧ Q t := by
  rw [proof_smul_tree]
  cases σ.tree i with
  | none => simp
  | some t =>
    constructor
    · rintro ⟨t', ht', h⟩
      obtain rfl : π • t = t' := Option.some.inj ht'
      exact ⟨t, rfl, (hP t).1 h⟩
    · rintro ⟨t', ht', h⟩
      obtain rfl : t = t' := Option.some.inj ht'
      exact ⟨π • t, rfl, (hP t).2 h⟩

theorem proof_mem_smul_threads {π : FinPerm 𝔸} {σ : St 𝔸 S X} {i : Thr 𝔸} :
    i ∈ (π • σ).threads ↔ π⁻¹ • i ∈ σ.threads := by
  rw [proof_mem_threads, proof_mem_threads]
  have := exists_tree_smul (P := fun _ => True) (Q := fun _ => True) π σ (π⁻¹ • i)
    fun _ => Iff.rfl
  rw [smul_inv_smul] at this
  simpa using this

theorem proof_smul_threads (π : FinPerm 𝔸) (σ : St 𝔸 S X) :
    (π • σ).threads = σ.threads.image (π • ·) := by
  ext i
  rw [proof_mem_smul_threads, mem_image_smul]

theorem proof_smul_mode (π : FinPerm 𝔸) (σ : St 𝔸 S X) (a : 𝔸) : (π • σ).mode (π a) = σ.mode a := by
  unfold mode
  rw [smul_thr, FMap.smul_val, FinPerm.inv_apply_self]
  cases σ.thr.val a with
  | none => rfl
  | some e => rfl

theorem proof_smul_lk_val (π : FinPerm 𝔸) (σ : St 𝔸 S X) (ℓ : 𝔸) :
    (π • σ).lk.val (π ℓ) = σ.lk.val ℓ := by
  rw [smul_lk, FMap.smul_val, FinPerm.inv_apply_self]
  cases σ.lk.val ℓ with
  | none => rfl
  | some e => rfl

theorem proof_smul_setTree (π : FinPerm 𝔸) (σ : St 𝔸 S X) (i : Thr 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    π • σ.setTree i t = (π • σ).setTree (π • i) (π • t) := by
  cases i with
  | inl a =>
    show _ = (π • σ).setTree (Sum.inl (π a)) (π • t)
    have hv : (π • σ).thr.val (π a) = (σ.thr.val a).map fun e => π • e := by
      rw [smul_thr, FMap.smul_val, FinPerm.inv_apply_self]
    cases e : σ.thr.val a with
    | none =>
      rw [e] at hv
      rw [proof_setTree_inl_none e, proof_setTree_inl_none hv]
    | some p =>
      rw [e] at hv
      rw [proof_setTree_inl_some e, proof_setTree_inl_some hv, smul_mk, FMap.smul_insert, ← Tree.smul_fs]
      rfl
  | inr u =>
    show π • mk (Tree.fs 𝔸 t) σ.thr σ.lk = mk (Tree.fs 𝔸 (π • t)) (π • σ.thr) (π • σ.lk)
    rw [smul_mk, Tree.smul_fs]

theorem proof_smul_addThr (π : FinPerm 𝔸) (σ : St 𝔸 S X) (a : 𝔸) (t : Tree (thrSig 𝔸 S).R X) :
    π • σ.addThr a t = (π • σ).addThr (π a) (π • t) := by
  show π • mk σ.main (σ.thr.insert a (Tree.fs 𝔸 t, ThrMode.joinable)) σ.lk =
    mk (π • σ.main) ((π • σ.thr).insert (π a) (Tree.fs 𝔸 (π • t), ThrMode.joinable)) (π • σ.lk)
  rw [smul_mk, FMap.smul_insert, ← Tree.smul_fs]
  rfl

theorem proof_smul_dropThr (π : FinPerm 𝔸) (σ : St 𝔸 S X) (a : 𝔸) :
    π • σ.dropThr a = (π • σ).dropThr (π a) := by
  show π • mk σ.main (σ.thr.erase a) σ.lk = mk (π • σ.main) ((π • σ.thr).erase (π a)) (π • σ.lk)
  rw [smul_mk, FMap.smul_erase]

theorem proof_smul_detach (π : FinPerm 𝔸) (σ : St 𝔸 S X) (a : 𝔸) :
    π • σ.detach a = (π • σ).detach (π a) := by
  have hv : (π • σ).thr.val (π a) = (σ.thr.val a).map fun e => π • e := by
    rw [smul_thr, FMap.smul_val, FinPerm.inv_apply_self]
  cases e : σ.thr.val a with
  | none =>
    rw [e] at hv
    rw [proof_detach_none e, proof_detach_none hv]
  | some p =>
    rw [e] at hv
    rw [proof_detach_some e, proof_detach_some hv, smul_mk, FMap.smul_insert]
    rfl

theorem proof_smul_setLock (π : FinPerm 𝔸) (σ : St 𝔸 S X) (ℓ : 𝔸) (s : LockSt) :
    π • σ.setLock ℓ s = (π • σ).setLock (π ℓ) s := by
  show π • mk σ.main σ.thr (σ.lk.insert ℓ s) =
    mk (π • σ.main) (π • σ.thr) ((π • σ.lk).insert (π ℓ) s)
  rw [smul_mk, FMap.smul_insert]
  rfl

theorem proof_smul_dropLock (π : FinPerm 𝔸) (σ : St 𝔸 S X) (ℓ : 𝔸) :
    π • σ.dropLock ℓ = (π • σ).dropLock (π ℓ) := by
  show π • mk σ.main σ.thr (σ.lk.erase ℓ) = mk (π • σ.main) (π • σ.thr) ((π • σ.lk).erase (π ℓ))
  rw [smul_mk, FMap.smul_erase]

theorem proof_joinable_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {a : 𝔸} :
    (π • σ).Joinable (π a) ↔ σ.Joinable a := by
  rw [proof_joinable_iff, proof_joinable_iff, proof_smul_mode]

theorem proof_joinReady_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {a : 𝔸} :
    (π • σ).JoinReady (π a) ↔ σ.JoinReady a := by
  rw [proof_joinReady_iff, proof_joinReady_iff, proof_smul_mode]
  exact and_congr Iff.rfl (exists_tree_smul π σ (Sum.inl a) fun _ => proof_ended_smul)

theorem proof_joinWait_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {a : 𝔸} :
    (π • σ).JoinWait (π a) ↔ σ.JoinWait a := by
  rw [proof_joinWait_iff, proof_joinWait_iff, proof_smul_mode]
  exact and_congr Iff.rfl
    (exists_tree_smul (P := fun t => ¬ Ended t) (Q := fun t => ¬ Ended t) π σ (Sum.inl a)
      fun _ => not_congr proof_ended_smul)

private theorem enabledT_smul_of {π : FinPerm 𝔸} {σ : St 𝔸 S X} {t : Tree (thrSig 𝔸 S).R X}
    (h : σ.EnabledT t) : (π • σ).EnabledT (π • t) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hE => h1 (proof_ended_smul.1 hE), fun ℓ κ e => ?_, fun a κ e => ?_⟩
  · have e' : t = π⁻¹ • Tree.node ⟨.inr .acquire, ℓ⟩ κ := by rw [← e, inv_smul_smul]
    rw [Tree.smul_node] at e'
    have := h2 (π⁻¹ ℓ) _ e'
    rwa [← proof_smul_lk_val π σ (π⁻¹ ℓ), FinPerm.apply_inv_self] at this
  · have e' : t = π⁻¹ • Tree.node ⟨.inr .join, a⟩ κ := by rw [← e, inv_smul_smul]
    rw [Tree.smul_node] at e'
    have := h3 (π⁻¹ a) _ e'
    rwa [← proof_joinWait_smul (π := π), FinPerm.apply_inv_self] at this

theorem proof_enabledT_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {t : Tree (thrSig 𝔸 S).R X} :
    (π • σ).EnabledT (π • t) ↔ σ.EnabledT t := by
  refine ⟨fun h => ?_, enabledT_smul_of⟩
  have := enabledT_smul_of (π := π⁻¹) h
  rwa [inv_smul_smul, inv_smul_smul] at this

theorem proof_enabled_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {i : Thr 𝔸} :
    (π • σ).Enabled (π • i) ↔ σ.Enabled i :=
  exists_tree_smul (P := (π • σ).EnabledT) (Q := σ.EnabledT) π σ i fun _ => proof_enabledT_smul

theorem proof_smul_enabled (π : FinPerm 𝔸) (σ : St 𝔸 S X) :
    (π • σ).enabled = σ.enabled.image (π • ·) := by
  ext i
  rw [mem_image_smul, proof_mem_enabled, proof_mem_enabled]
  have := proof_enabled_smul (π := π) (σ := σ) (i := π⁻¹ • i)
  rwa [smul_inv_smul] at this

theorem proof_done_smul {π : FinPerm 𝔸} {σ : St 𝔸 S X} {x : X} :
    (π • σ).Done (π • x) ↔ σ.Done x := by
  have key : ∀ (π : FinPerm 𝔸) (σ : St 𝔸 S X) (x : X), σ.Done x → (π • σ).Done (π • x) := by
    intro π σ x h
    obtain ⟨hm, hc⟩ := proof_done_iff.1 h
    refine proof_done_iff.2 ⟨?_, fun i t ht => ?_⟩
    · have := proof_smul_tree π σ Thr.main
      rw [hm] at this
      rw [← Tree.smul_ret]
      exact this
    · have := proof_smul_tree π σ (π⁻¹ • i)
      rw [smul_inv_smul, ht] at this
      cases e : σ.tree (π⁻¹ • i) with
      | none => rw [e] at this; cases this
      | some t' =>
        rw [e] at this
        obtain rfl : t = π • t' := Option.some.inj this
        exact proof_ended_smul.2 (hc _ _ e)
  refine ⟨fun h => ?_, key π σ x⟩
  have := key π⁻¹ _ _ h
  rwa [inv_smul_smul, inv_smul_smul] at this

end St

theorem proof_smul_abort {Y : Type u} [Nominal 𝔸 Y] (π : FinPerm 𝔸) :
    π • (abort : Tree (schedSig 𝔸 S).R Y) = abort := by
  unfold abort
  rw [Tree.smul_node]
  show Tree.node (⟨.inr .abort, PUnit.unit⟩ : (schedSig 𝔸 S).Act) _ = _
  congr 1
  funext r
  exact r.elim

theorem proof_smul_retIf (π : FinPerm 𝔸) (p : Prop) (σ : St 𝔸 S X) :
    π • retIf p σ = retIf p (π • σ) := by
  by_cases h : p
  · rw [proof_retIf_pos h, proof_retIf_pos h, Tree.smul_ret]
  · rw [proof_retIf_neg h, proof_retIf_neg h, proof_smul_abort]

theorem proof_smul_stepNode (π : FinPerm 𝔸) (σ : St 𝔸 S X) (i : Thr 𝔸) (a : (thrSig 𝔸 S).Act)
    (κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X) :
    π • stepNode σ i a κ =
      stepNode (π • σ) (π • i) (π • a) fun r => π • κ (π⁻¹ • r : (thrSig 𝔸 S).Ret a.kind) := by
  obtain ⟨k, v⟩ := a
  cases k with
  | inl k =>
    change S.Arg k at v
    refine (Tree.smul_node π _ _).trans ?_
    show Tree.node (⟨.inl k, (π • v : S.Arg k)⟩ : (schedSig 𝔸 S).Act) _ =
      Tree.node ⟨.inl k, (π • v : S.Arg k)⟩ _
    congr 1
    refine funext fun (r : S.Ret k) => ?_
    show π • (Tree.ret (σ.setTree i (κ (π⁻¹ • r))) : Tree (schedSig 𝔸 S).R (St 𝔸 S X)) =
      Tree.ret ((π • σ).setTree (π • i) (π • κ (π⁻¹ • r)))
    rw [Tree.smul_ret, St.proof_smul_setTree]
  | inr k =>
    cases k with
    | fork =>
      refine (Tree.smul_node π _ _).trans ?_
      show Tree.node (⟨.inr .fresh, PUnit.unit⟩ : (schedSig 𝔸 S).Act) _ =
        Tree.node ⟨.inr .fresh, PUnit.unit⟩ _
      congr 1
      refine funext fun (b : 𝔸) => ?_
      show π • (Tree.ret ((σ.setTree i (κ (Sum.inl (π⁻¹ b)))).addThr (π⁻¹ b)
          (κ (Sum.inr PUnit.unit))) : Tree (schedSig 𝔸 S).R (St 𝔸 S X)) =
        Tree.ret (((π • σ).setTree (π • i) (π • κ (Sum.inl (π⁻¹ b)))).addThr b
          (π • κ (Sum.inr PUnit.unit)))
      rw [Tree.smul_ret, St.proof_smul_addThr, St.proof_smul_setTree, FinPerm.apply_inv_self]
    | stop => exact Tree.smul_bot π
    | join =>
      change 𝔸 at v
      show π • retIf (σ.JoinReady v) ((σ.setTree i (κ PUnit.unit)).dropThr v) =
        retIf ((π • σ).JoinReady (π v))
          (((π • σ).setTree (π • i) (π • κ PUnit.unit)).dropThr (π v))
      rw [proof_smul_retIf, St.proof_smul_dropThr, St.proof_smul_setTree, propext St.proof_joinReady_smul]
    | detach =>
      change 𝔸 at v
      show π • retIf (σ.Joinable v) ((σ.setTree i (κ PUnit.unit)).detach v) =
        retIf ((π • σ).Joinable (π v))
          (((π • σ).setTree (π • i) (π • κ PUnit.unit)).detach (π v))
      rw [proof_smul_retIf, St.proof_smul_detach, St.proof_smul_setTree, propext St.proof_joinable_smul]
    | newlock =>
      refine (Tree.smul_node π _ _).trans ?_
      show Tree.node (⟨.inr .fresh, PUnit.unit⟩ : (schedSig 𝔸 S).Act) _ =
        Tree.node ⟨.inr .fresh, PUnit.unit⟩ _
      congr 1
      refine funext fun (b : 𝔸) => ?_
      show π • (Tree.ret ((σ.setTree i (κ (π⁻¹ b))).setLock (π⁻¹ b) LockSt.free) :
          Tree (schedSig 𝔸 S).R (St 𝔸 S X)) =
        Tree.ret (((π • σ).setTree (π • i) (π • κ (π⁻¹ b))).setLock b LockSt.free)
      rw [Tree.smul_ret, St.proof_smul_setLock, St.proof_smul_setTree, FinPerm.apply_inv_self]
    | acquire =>
      change 𝔸 at v
      show π • retIf (σ.lk.val v = some LockSt.free)
          ((σ.setTree i (κ PUnit.unit)).setLock v LockSt.held) =
        retIf ((π • σ).lk.val (π v) = some LockSt.free)
          (((π • σ).setTree (π • i) (π • κ PUnit.unit)).setLock (π v) LockSt.held)
      rw [proof_smul_retIf, St.proof_smul_setLock, St.proof_smul_setTree, St.proof_smul_lk_val]
    | release =>
      change 𝔸 at v
      show π • retIf (σ.lk.val v = some LockSt.held)
          ((σ.setTree i (κ PUnit.unit)).setLock v LockSt.free) =
        retIf ((π • σ).lk.val (π v) = some LockSt.held)
          (((π • σ).setTree (π • i) (π • κ PUnit.unit)).setLock (π v) LockSt.free)
      rw [proof_smul_retIf, St.proof_smul_setLock, St.proof_smul_setTree, St.proof_smul_lk_val]
    | destroy =>
      change 𝔸 at v
      show π • retIf (σ.lk.val v = some LockSt.free)
          ((σ.setTree i (κ PUnit.unit)).dropLock v) =
        retIf ((π • σ).lk.val (π v) = some LockSt.free)
          (((π • σ).setTree (π • i) (π • κ PUnit.unit)).dropLock (π v))
      rw [proof_smul_retIf, St.proof_smul_dropLock, St.proof_smul_setTree, St.proof_smul_lk_val]

theorem proof_smul_step (π : FinPerm 𝔸) (σ : St 𝔸 S X) (i : Thr 𝔸) :
    π • step σ i = step (π • σ) (π • i) := by
  have ht := St.proof_smul_tree π σ i
  cases e : σ.tree i with
  | none =>
    rw [e] at ht
    rw [proof_step_none e, proof_step_none ht, Tree.smul_bot]
  | some t =>
    rw [e] at ht
    rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · have ht' : (π • σ).tree (π • i) = some ⊥ := by rw [ht, Option.map_some, Tree.smul_bot]
      rw [proof_step_bot e, proof_step_bot ht', Tree.smul_bot]
    · have ht' : (π • σ).tree (π • i) = some (Tree.ret (π • x)) := by
        rw [ht, Option.map_some, Tree.smul_ret]
      rw [proof_step_ret e, proof_step_ret ht', Tree.smul_bot]
    · have ht' : (π • σ).tree (π • i) = some (Tree.node (π • a) fun r =>
          π • κ (π⁻¹ • r : (thrSig 𝔸 S).Ret a.kind)) := by
        rw [ht, Option.map_some, Tree.smul_node]
      rw [proof_step_node e, proof_step_node ht', proof_smul_stepNode]

theorem proof_smul_body (π : FinPerm 𝔸) (σ : St 𝔸 S X) : π • body σ = body (π • σ) := by
  by_cases h : ∃ x, σ.Done x
  · obtain ⟨x, hx⟩ := h
    rw [proof_body_done hx, proof_body_done (St.proof_done_smul.2 hx), Tree.smul_ret]
    rfl
  · have h' : ¬ ∃ x, (π • σ).Done x := by
      rintro ⟨x, hx⟩
      rw [← smul_inv_smul π x] at hx
      exact h ⟨_, St.proof_done_smul.1 hx⟩
    rw [proof_body_pick h, proof_body_pick h', Tree.smul_node]
    show Tree.node (⟨.inr .pick, ⟨σ.enabled.image (π • ·)⟩⟩ : (schedSig 𝔸 S).Act) _ = _
    rw [← St.proof_smul_enabled]
    congr 1
    refine funext fun (j : Thr 𝔸) => ?_
    show π • ((step σ (π⁻¹ • j)).bind fun σ' => Tree.ret (Sum.inr σ')) =
      (step (π • σ) j).bind fun σ' => Tree.ret (Sum.inr σ')
    rw [Tree.smul_bind, proof_smul_step, smul_inv_smul]
    congr 1
    funext σ'
    rw [Tree.smul_ret]
    show Tree.ret (Sum.inr (π • π⁻¹ • σ')) = _
    rw [smul_inv_smul]

end SSA
