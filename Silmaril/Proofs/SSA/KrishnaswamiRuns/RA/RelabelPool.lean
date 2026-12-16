module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/RelabelPool.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

namespace SSA

open Nom SepAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type} [Nominal 𝔸 X]

variable {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij} {σ : St 𝔸 S X} {τ : St 𝔸 S' X}

namespace PRelab

theorem proof_left (h : PRelab f hf σ τ) {i : Thr 𝔸} {t' : Tree (thrSig 𝔸 S').R X}
    (ht' : τ.tree i = some t') : ∃ t, σ.tree i = some t ∧ t' = Tree.relabel₀ f hf t := by
  have hi : i ∈ σ.threads := by
    rw [h.threads]
    exact St.mem_threads.2 ⟨t', ht'⟩
  obtain ⟨t, ht⟩ := St.mem_threads.1 hi
  exact ⟨t, ht, Option.some.inj (ht'.symm.trans (h.tree i t ht))⟩

theorem proof_tree_act (h : PRelab f hf σ τ) {i : Thr 𝔸} {k : S.Kind} {v : S.Arg k}
    {κ : S.Ret k → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ)) :
    τ.tree i = some (Tree.node (⟨.inl (f.kind k), f.arg k v⟩ : (thrSig 𝔸 S').Act)
      fun r => Tree.relabel₀ f hf (κ (f.ret k r))) :=
  (h.tree i _ ht).trans (congrArg some (Tree.relabel₀_act f hf k v κ))

theorem proof_tree_thr (h : PRelab f hf σ τ) {i : Thr 𝔸} {k : ThrKind.{0}} {v : ThrKind.Arg 𝔸 k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ)) :
    τ.tree i = some (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S').Act)
      fun r => Tree.relabel₀ f hf (κ r)) :=
  (h.tree i _ ht).trans (congrArg some (Tree.relabel₀_thr f hf k v κ))

theorem proof_left_act (h : PRelab f hf σ τ) {i : Thr 𝔸} {k' : S'.Kind} {v' : S'.Arg k'}
    {κ' : S'.Ret k' → Tree (thrSig 𝔸 S').R X}
    (ht' : τ.tree i = some (Tree.node (⟨.inl k', v'⟩ : (thrSig 𝔸 S').Act) κ')) :
    ∃ (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree (thrSig 𝔸 S).R X),
      σ.tree i = some (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ) ∧
        (⟨k', v'⟩ : S'.Act) = (⟨f.kind k, f.arg k v⟩ : S'.Act) ∧
        HEq κ' (fun r : S'.Ret (f.kind k) => Tree.relabel₀ f hf (κ (f.ret k r))) := by
  obtain ⟨t, ht, e⟩ := h.proof_left ht'
  obtain ⟨k, v, κ, rfl, hkv, hκ⟩ := Tree.relabel₀_eq_act e.symm
  exact ⟨k, v, κ, ht, hkv, hκ⟩

theorem proof_left_thr (h : PRelab f hf σ τ) {i : Thr 𝔸} {k : ThrKind.{0}} {v : ThrKind.Arg 𝔸 k}
    {κ' : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S').R X}
    (ht' : τ.tree i = some (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S').Act) κ')) :
    ∃ κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X,
      σ.tree i = some (Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ) ∧
        κ' = fun r => Tree.relabel₀ f hf (κ r) := by
  obtain ⟨t, ht, e⟩ := h.proof_left ht'
  obtain ⟨κ, rfl, hκ⟩ := Tree.relabel₀_eq_thr e.symm
  exact ⟨κ, ht, hκ⟩

theorem proof_lk_val (h : PRelab f hf σ τ) (ℓ : 𝔸) : σ.lk.val ℓ = τ.lk.val ℓ := by rw [h.lk]

theorem proof_setTree (h : PRelab f hf σ τ) {i : Thr 𝔸} (hi : i ∈ σ.threads)
    {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    PRelab f hf (σ.setTree i t) (τ.setTree i (Tree.relabel₀ f hf t)) where
  threads := by rw [St.threads_setTree, St.threads_setTree, h.threads]
  tree := fun j u hu => by
    by_cases hj : j = i
    · subst hj
      rw [St.tree_setTree_self hi ht] at hu
      obtain rfl := Option.some.inj hu
      exact St.tree_setTree_self (h.threads ▸ hi) (hasSupp_relabel₀ ht)
    · rw [St.tree_setTree_of_ne hj] at hu
      rw [St.tree_setTree_of_ne hj]
      exact h.tree j u hu
  mode := fun a => by rw [St.mode_setTree, St.mode_setTree, h.mode]
  lk := by rw [St.lk_setTree, St.lk_setTree, h.lk]

theorem proof_addThr (h : PRelab f hf σ τ) (a : 𝔸) {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    PRelab f hf (σ.addThr a t) (τ.addThr a (Tree.relabel₀ f hf t)) where
  threads := by rw [St.threads_addThr, St.threads_addThr, h.threads]
  tree := fun j u hu => by
    by_cases hj : j = Sum.inl a
    · subst hj
      rw [St.tree_addThr_self _ _ ht] at hu
      obtain rfl := Option.some.inj hu
      exact St.tree_addThr_self _ _ (hasSupp_relabel₀ ht)
    · rw [St.tree_addThr_of_ne hj] at hu
      rw [St.tree_addThr_of_ne hj]
      exact h.tree j u hu
  mode := fun b => by
    by_cases hb : b = a
    · subst hb
      rw [St.mode_addThr_self, St.mode_addThr_self]
    · rw [St.mode_addThr_of_ne hb, St.mode_addThr_of_ne hb, h.mode]
  lk := by rw [St.lk_addThr, St.lk_addThr, h.lk]

theorem proof_dropThr (h : PRelab f hf σ τ) (a : 𝔸) : PRelab f hf (σ.dropThr a) (τ.dropThr a) where
  threads := by rw [St.threads_dropThr, St.threads_dropThr, h.threads]
  tree := fun j u hu => by
    by_cases hj : j = Sum.inl a
    · subst hj
      rw [St.tree_dropThr_self] at hu
      cases hu
    · rw [St.tree_dropThr_of_ne hj] at hu
      rw [St.tree_dropThr_of_ne hj]
      exact h.tree j u hu
  mode := fun b => by
    by_cases hb : b = a
    · subst hb
      rw [St.mode_dropThr_self, St.mode_dropThr_self]
    · rw [St.mode_dropThr_of_ne hb, St.mode_dropThr_of_ne hb, h.mode]
  lk := by rw [St.lk_dropThr, St.lk_dropThr, h.lk]

theorem proof_detach (h : PRelab f hf σ τ) {a : 𝔸} (ha : Sum.inl a ∈ σ.threads) :
    PRelab f hf (σ.detach a) (τ.detach a) where
  threads := by rw [St.threads_detach, St.threads_detach, h.threads]
  tree := fun j u hu => by
    rw [St.tree_detach] at hu
    rw [St.tree_detach]
    exact h.tree j u hu
  mode := fun b => by
    by_cases hb : b = a
    · subst hb
      rw [St.mode_detach_self (St.inl_mem_threads.1 ha),
        St.mode_detach_self (St.inl_mem_threads.1 (h.threads ▸ ha))]
    · rw [St.mode_detach_of_ne hb, St.mode_detach_of_ne hb, h.mode]
  lk := by rw [St.lk_detach, St.lk_detach, h.lk]

theorem proof_setLock (h : PRelab f hf σ τ) (ℓ : 𝔸) (s : LockSt) :
    PRelab f hf (σ.setLock ℓ s) (τ.setLock ℓ s) where
  threads := by rw [St.threads_setLock, St.threads_setLock, h.threads]
  tree := fun j u hu => by
    rw [St.tree_setLock] at hu
    rw [St.tree_setLock]
    exact h.tree j u hu
  mode := fun b => by rw [St.mode_setLock, St.mode_setLock, h.mode]
  lk := by rw [St.lk_setLock, St.lk_setLock, h.lk]

theorem proof_dropLock (h : PRelab f hf σ τ) (ℓ : 𝔸) : PRelab f hf (σ.dropLock ℓ) (τ.dropLock ℓ) where
  threads := by rw [St.threads_dropLock, St.threads_dropLock, h.threads]
  tree := fun j u hu => by
    rw [St.tree_dropLock] at hu
    rw [St.tree_dropLock]
    exact h.tree j u hu
  mode := fun b => by rw [St.mode_dropLock, St.mode_dropLock, h.mode]
  lk := by rw [St.lk_dropLock, St.lk_dropLock, h.lk]

theorem proof_init {t : Tree (thrSig 𝔸 S).R X} (ht : HasSupp t) :
    PRelab f hf (St.init t) (St.init (Tree.relabel₀ f hf t)) where
  threads := by rw [St.threads_init, St.threads_init]
  tree := fun j u hu => by
    have hj : j ∈ (St.init t).threads := St.mem_threads.2 ⟨u, hu⟩
    rw [St.threads_init, Finset.mem_singleton] at hj
    subst hj
    rw [St.tree_init_main ht] at hu
    obtain rfl := Option.some.inj hu
    exact St.tree_init_main (hasSupp_relabel₀ ht)
  mode := fun _ => rfl
  lk := rfl

theorem proof_joinable_iff (h : PRelab f hf σ τ) {a : 𝔸} : σ.Joinable a ↔ τ.Joinable a := by
  rw [St.joinable_iff, St.joinable_iff, h.mode]

theorem proof_joinReady_iff (h : PRelab f hf σ τ) {a : 𝔸} : σ.JoinReady a ↔ τ.JoinReady a := by
  rw [St.joinReady_iff, St.joinReady_iff, h.mode]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, ht, hE⟩
    exact ⟨_, h.tree _ _ ht, ended_relabel₀_iff.2 hE⟩
  · rintro ⟨t', ht', hE⟩
    obtain ⟨t, ht, rfl⟩ := h.proof_left ht'
    exact ⟨t, ht, ended_relabel₀_iff.1 hE⟩

theorem proof_joinWait_iff (h : PRelab f hf σ τ) {a : 𝔸} : σ.JoinWait a ↔ τ.JoinWait a := by
  rw [St.joinWait_iff, St.joinWait_iff, h.mode]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t, ht, hE⟩
    exact ⟨_, h.tree _ _ ht, fun e => hE (ended_relabel₀_iff.1 e)⟩
  · rintro ⟨t', ht', hE⟩
    obtain ⟨t, ht, rfl⟩ := h.proof_left ht'
    exact ⟨t, ht, fun e => hE (ended_relabel₀_iff.2 e)⟩

theorem proof_done_iff (h : PRelab f hf σ τ) {x : X} : σ.Done x ↔ τ.Done x := by
  rw [St.done_iff, St.done_iff]
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨(h.tree _ _ hm).trans (congrArg some (Tree.relabel₀_ret f hf x)),
      fun i t' ht' => ?_⟩
    obtain ⟨t, ht, rfl⟩ := h.proof_left ht'
    exact ended_relabel₀_iff.2 (hall i t ht)
  · rintro ⟨hm, hall⟩
    obtain ⟨t, ht, e⟩ := h.proof_left hm
    exact ⟨ht.trans (congrArg some (Tree.relabel₀_eq_ret.1 e.symm)),
      fun i u hu => ended_relabel₀_iff.1 (hall i _ (h.tree i u hu))⟩

theorem proof_enabledT_iff (h : PRelab f hf σ τ) (t : Tree (thrSig 𝔸 S).R X) :
    τ.EnabledT (Tree.relabel₀ f hf t) ↔ σ.EnabledT t := by
  constructor
  · rintro ⟨hE, hA, hJ⟩
    refine ⟨fun e => hE (ended_relabel₀_iff.2 e), fun ℓ κ e => ?_, fun a κ e hw => ?_⟩
    · subst e
      rw [h.lk]
      exact hA ℓ _ (Tree.relabel₀_thr f hf .acquire ℓ κ)
    · subst e
      exact hJ a _ (Tree.relabel₀_thr f hf .join a κ) (h.proof_joinWait_iff.1 hw)
  · rintro ⟨hE, hA, hJ⟩
    refine ⟨fun e => hE (ended_relabel₀_iff.1 e), fun ℓ κ' e => ?_, fun a κ' e hw => ?_⟩
    · obtain ⟨κ, rfl, -⟩ := Tree.relabel₀_eq_thr e
      rw [← h.lk]
      exact hA ℓ κ rfl
    · obtain ⟨κ, rfl, -⟩ := Tree.relabel₀_eq_thr e
      exact hJ a κ rfl (h.proof_joinWait_iff.2 hw)

theorem proof_enabled_iff (h : PRelab f hf σ τ) {i : Thr 𝔸} : σ.Enabled i ↔ τ.Enabled i := by
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨_, h.tree i t ht, (h.proof_enabledT_iff t).2 he⟩
  · rintro ⟨t', ht', he⟩
    obtain ⟨t, ht, rfl⟩ := h.proof_left ht'
    exact ⟨t, ht, (h.proof_enabledT_iff t).1 he⟩

variable [Infinite 𝔸]

theorem proof_supports_right (h : PRelab f hf σ τ) {D : Finset 𝔸} (hD : Supports (↑D : Set 𝔸) σ) :
    Supports (↑D : Set 𝔸) τ := by
  have hmain : τ.main.1 = Tree.relabel₀ f hf σ.main.1 :=
    Option.some.inj ((St.tree_main τ).symm.trans (h.tree Thr.main _ (St.tree_main σ)))
  refine St.supports_of ?_ (fun a e he => ?_) (fun a ha => ?_) ?_
  · rw [hmain]
    exact Tree.relabel₀_supports (St.supports_main hD)
  · have ht' : τ.tree (Sum.inl a) = some e.1.1 := by rw [St.tree_inl, he]; rfl
    obtain ⟨t, ht, e'⟩ := h.proof_left ht'
    rw [e']
    exact Tree.relabel₀_supports (St.supports_tree hD ht)
  · have h1 : Sum.inl a ∈ σ.threads := by
      rw [h.threads]
      exact St.inl_mem_threads.2 ha
    exact St.thr_dom_subset hD (St.inl_mem_threads.1 h1)
  · rw [← h.lk]
    exact St.lk_dom_subset hD

theorem proof_supports_left (h : PRelab f hf σ τ) (hi : f.Inj) {D : Finset 𝔸}
    (hD : Supports (↑D : Set 𝔸) τ) : Supports (↑D : Set 𝔸) σ := by
  have hmain : τ.main.1 = Tree.relabel₀ f hf σ.main.1 :=
    Option.some.inj ((St.tree_main τ).symm.trans (h.tree Thr.main _ (St.tree_main σ)))
  refine St.supports_of ?_ (fun a e he => ?_) (fun a ha => ?_) ?_
  · have h1 := St.supports_main hD
    rw [hmain] at h1
    exact (Tree.supports_relabel₀_iff hi).1 h1
  · have ht : σ.tree (Sum.inl a) = some e.1.1 := by rw [St.tree_inl, he]; rfl
    exact (Tree.supports_relabel₀_iff hi).1 (St.supports_tree hD (h.tree _ _ ht))
  · have h1 : Sum.inl a ∈ τ.threads := by
      rw [← h.threads]
      exact St.inl_mem_threads.2 ha
    exact St.thr_dom_subset hD (St.inl_mem_threads.1 h1)
  · rw [h.lk]
    exact St.lk_dom_subset hD

theorem proof_supp_le (h : PRelab f hf σ τ) : supp (𝔸 := 𝔸) τ ⊆ supp σ :=
  supp_subset (h.proof_supports_right (supp_supports σ))

theorem proof_supp_ge (h : PRelab f hf σ τ) (hi : f.Inj) : supp (𝔸 := 𝔸) σ ⊆ supp τ :=
  supp_subset (h.proof_supports_left hi (supp_supports τ))

variable {Mem : Type} [NomSepAlg 𝔸 Mem] {M' : Machine 𝔸 (S'.withView 𝔸) Mem}
  {𝒱 : Views 𝔸} {m m' : Mem} {B : Finset 𝔸}

theorem proof_step_right (h : PRelab f hf σ τ) {c' : St 𝔸 S X × Views 𝔸}
    (hs : RPoolStep (M'.restrict f.withView) (σ, 𝒱) m B c' m') :
    ∃ τ', RPoolStep M' (τ, 𝒱) m B (τ', c'.2) m' ∧ PRelab f hf c'.1 τ' := by
  have hsup : supp (𝔸 := 𝔸) τ ⊆ supp σ := h.proof_supp_le
  cases hs with
  | @base _ _ i k v κ _ _ _ b V' ht hact hd hd' =>
    obtain ⟨b', rfl⟩ := (hf k).2 b
    have hact' : M'.ActStep (⟨f.kind k, (f.arg k v, 𝒱.view i)⟩ : (S'.withView 𝔸).Act) m B
        (b', V') m' :=
      (Machine.restrict_actStep hf.withView (a := (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act))
        (b' := (b', V'))).1 hact
    exact ⟨_, RPoolStep.base (h.proof_tree_act ht) hact' (hd.mono_right hsup) hd',
      h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)⟩
  | @fork _ _ i κ _ a ht ha ha' haw =>
    exact ⟨_, RPoolStep.fork (h.proof_tree_thr ht) (fun h' => ha (hsup h')) ha' haw,
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_addThr a
        (hasSupp_sub (St.hasSupp_tree ht) _)⟩
  | @join _ _ i a κ _ ht hj =>
    exact ⟨_, RPoolStep.join (h.proof_tree_thr ht) (h.proof_joinReady_iff.1 hj),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_dropThr a⟩
  | @detach _ _ i a κ _ ht hj =>
    have ha : Sum.inl a ∈ (σ.setTree i (κ PUnit.unit)).threads := by
      rw [St.threads_setTree]
      obtain ⟨e, he⟩ := hj
      exact St.mem_threads.2 ⟨e.1, by rw [St.tree_inl, he]; rfl⟩
    exact ⟨_, RPoolStep.detach (h.proof_tree_thr ht) (h.proof_joinable_iff.1 hj),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_detach ha⟩
  | @newlock _ _ i κ _ ℓ ht hl hl' hlw =>
    exact ⟨_, RPoolStep.newlock (h.proof_tree_thr ht) (fun h' => hl (hsup h')) hl' hlw,
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_setLock ℓ _⟩
  | @acquire _ _ i ℓ κ _ ht hl =>
    exact ⟨_, RPoolStep.acquire (h.proof_tree_thr ht) ((h.proof_lk_val ℓ).symm.trans hl),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_setLock ℓ _⟩
  | @release _ _ i ℓ κ _ ht hl =>
    exact ⟨_, RPoolStep.release (h.proof_tree_thr ht) ((h.proof_lk_val ℓ).symm.trans hl),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_setLock ℓ _⟩
  | @destroy _ _ i ℓ κ _ ht hl =>
    exact ⟨_, RPoolStep.destroy (h.proof_tree_thr ht) ((h.proof_lk_val ℓ).symm.trans hl),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_dropLock ℓ⟩

theorem proof_step_left (h : PRelab f hf σ τ) (hi : f.Inj) {d' : St 𝔸 S' X × Views 𝔸}
    (hs : RPoolStep M' (τ, 𝒱) m B d' m') :
    ∃ σ', RPoolStep (M'.restrict f.withView) (σ, 𝒱) m B (σ', d'.2) m' ∧
      PRelab f hf σ' d'.1 := by
  have hsup : supp (𝔸 := 𝔸) σ ⊆ supp τ := h.proof_supp_ge hi
  cases hs with
  | @base _ _ i k' v' κ' _ _ _ b' V' ht' hact hd hd' =>
    obtain ⟨k, v, κ, ht, hkv, hκ⟩ := h.proof_left_act ht'
    obtain ⟨hk, hv⟩ := ActSig.Act.mk.inj hkv
    subst hk
    obtain rfl := eq_of_heq hv
    obtain rfl := eq_of_heq hκ
    have hact₀ : (M'.restrict f.withView).ActStep
        (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m B (f.ret k b', V') m' :=
      (Machine.restrict_actStep hf.withView (a := (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act))
        (b' := (b', V'))).2 hact
    exact ⟨_, RPoolStep.base ht hact₀ (hd.mono_right hsup) hd',
      h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)⟩
  | @fork _ _ i κ' _ a ht' ha ha' haw =>
    obtain ⟨κ, ht, rfl⟩ := h.proof_left_thr ht'
    exact ⟨_, RPoolStep.fork ht (fun h' => ha (hsup h')) ha' haw,
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_addThr a
        (hasSupp_sub (St.hasSupp_tree ht) _)⟩
  | @join _ _ i a κ' _ ht' hj =>
    obtain ⟨κ, ht, rfl⟩ := h.proof_left_thr ht'
    exact ⟨_, RPoolStep.join ht (h.proof_joinReady_iff.2 hj),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_dropThr a⟩
  | @detach _ _ i a κ' _ ht' hj =>
    obtain ⟨κ, ht, rfl⟩ := h.proof_left_thr ht'
    have hj' : σ.Joinable a := h.proof_joinable_iff.2 hj
    have ha : Sum.inl a ∈ (σ.setTree i (κ PUnit.unit)).threads := by
      rw [St.threads_setTree]
      obtain ⟨e, he⟩ := hj'
      exact St.mem_threads.2 ⟨e.1, by rw [St.tree_inl, he]; rfl⟩
    exact ⟨_, RPoolStep.detach ht hj',
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_detach ha⟩
  | @newlock _ _ i κ' _ ℓ ht' hl hl' hlw =>
    obtain ⟨κ, ht, rfl⟩ := h.proof_left_thr ht'
    exact ⟨_, RPoolStep.newlock ht (fun h' => hl (hsup h')) hl' hlw,
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_setLock ℓ _⟩
  | @acquire _ _ i ℓ κ' _ ht' hl =>
    obtain ⟨κ, ht, rfl⟩ := h.proof_left_thr ht'
    exact ⟨_, RPoolStep.acquire ht ((h.proof_lk_val ℓ).trans hl),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_setLock ℓ _⟩
  | @release _ _ i ℓ κ' _ ht' hl =>
    obtain ⟨κ, ht, rfl⟩ := h.proof_left_thr ht'
    exact ⟨_, RPoolStep.release ht ((h.proof_lk_val ℓ).trans hl),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_setLock ℓ _⟩
  | @destroy _ _ i ℓ κ' _ ht' hl =>
    obtain ⟨κ, ht, rfl⟩ := h.proof_left_thr ht'
    exact ⟨_, RPoolStep.destroy ht ((h.proof_lk_val ℓ).trans hl),
      (h.proof_setTree (St.mem_threads.2 ⟨_, ht⟩) (hasSupp_sub (St.hasSupp_tree ht) _)).proof_dropLock ℓ⟩

theorem proof_fault_iff (h : PRelab f hf σ τ) :
    RPoolFault M' (τ, 𝒱) m ↔ RPoolFault (M'.restrict f.withView) (σ, 𝒱) m := by
  constructor
  · intro hF
    cases hF with
    | @base _ _ i k' v' κ' _ ht' hn =>
      obtain ⟨k, v, κ, ht, hkv, -⟩ := h.proof_left_act ht'
      obtain ⟨hk, hv⟩ := ActSig.Act.mk.inj hkv
      subst hk
      obtain rfl := eq_of_heq hv
      exact .base ht ((Machine.restrict_step_eq_none M' f.withView
        (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m).2 hn)
    | @join _ _ i a κ' _ ht' hj =>
      obtain ⟨κ, ht, -⟩ := h.proof_left_thr ht'
      exact .join ht fun hj' => hj (h.proof_joinable_iff.1 hj')
    | @detach _ _ i a κ' _ ht' hj =>
      obtain ⟨κ, ht, -⟩ := h.proof_left_thr ht'
      exact .detach ht fun hj' => hj (h.proof_joinable_iff.1 hj')
    | @acquire _ _ i ℓ κ' _ ht' hl =>
      obtain ⟨κ, ht, -⟩ := h.proof_left_thr ht'
      exact .acquire ht ((h.proof_lk_val ℓ).trans hl)
    | @release _ _ i ℓ κ' _ ht' hl =>
      obtain ⟨κ, ht, -⟩ := h.proof_left_thr ht'
      exact .release ht fun e => hl ((h.proof_lk_val ℓ).symm.trans e)
    | @destroy _ _ i ℓ κ' _ ht' hl =>
      obtain ⟨κ, ht, -⟩ := h.proof_left_thr ht'
      exact .destroy ht fun e => hl ((h.proof_lk_val ℓ).symm.trans e)
  · intro hF
    cases hF with
    | @base _ _ i k v κ _ ht hn =>
      exact .base (h.proof_tree_act ht) ((Machine.restrict_step_eq_none M' f.withView
        (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m).1 hn)
    | @join _ _ i a κ _ ht hj =>
      exact .join (h.proof_tree_thr ht) fun hj' => hj (h.proof_joinable_iff.2 hj')
    | @detach _ _ i a κ _ ht hj =>
      exact .detach (h.proof_tree_thr ht) fun hj' => hj (h.proof_joinable_iff.2 hj')
    | @acquire _ _ i ℓ κ _ ht hl =>
      exact .acquire (h.proof_tree_thr ht) ((h.proof_lk_val ℓ).symm.trans hl)
    | @release _ _ i ℓ κ _ ht hl =>
      exact .release (h.proof_tree_thr ht) fun e => hl ((h.proof_lk_val ℓ).trans e)
    | @destroy _ _ i ℓ κ _ ht hl =>
      exact .destroy (h.proof_tree_thr ht) fun e => hl ((h.proof_lk_val ℓ).trans e)

theorem proof_stuck_iff (h : PRelab f hf σ τ) :
    RPoolStuck9BA M' (τ, 𝒱) m ↔ RPoolStuck9BA (M'.restrict f.withView) (σ, 𝒱) m := by
  constructor
  · rintro (⟨hnd, hne⟩ | ⟨i, k', v', κ', ht', hs⟩)
    · exact Or.inl ⟨fun ⟨x, hx⟩ => hnd ⟨x, h.proof_done_iff.1 hx⟩,
        fun i hi => hne i (h.proof_enabled_iff.1 hi)⟩
    · obtain ⟨k, v, κ, ht, hkv, -⟩ := h.proof_left_act ht'
      obtain ⟨hk, hv⟩ := ActSig.Act.mk.inj hkv
      subst hk
      obtain rfl := eq_of_heq hv
      exact Or.inr ⟨i, k, v, κ, ht, (Machine.restrict_step_eq_some_empty M' f.withView
        (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m).2 hs⟩
  · rintro (⟨hnd, hne⟩ | ⟨i, k, v, κ, ht, hs⟩)
    · exact Or.inl ⟨fun ⟨x, hx⟩ => hnd ⟨x, h.proof_done_iff.2 hx⟩,
        fun i hi => hne i (h.proof_enabled_iff.2 hi)⟩
    · exact Or.inr ⟨i, f.kind k, f.arg k v, _, h.proof_tree_act ht,
        (Machine.restrict_step_eq_some_empty M' f.withView
          (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m).1 hs⟩

theorem proof_reaches_right {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    (hr : RPoolReaches (M'.restrict f.withView) c m c' m') :
    ∀ τ : St 𝔸 S' X, PRelab f hf c.1 τ →
      ∃ τ', RPoolReaches M' (τ, c.2) m (τ', c'.2) m' ∧ PRelab f hf c'.1 τ' := by
  induction hr with
  | refl c m => exact fun τ h => ⟨τ, .refl _ _, h⟩
  | @step c c₁ c₂ m m₁ m₂ B hs _ ih =>
    intro τ h
    obtain ⟨τ₁, hs₁, h₁⟩ := PRelab.proof_step_right (σ := c.1) (𝒱 := c.2) h hs
    obtain ⟨τ₂, hr₂, h₂⟩ := ih τ₁ h₁
    exact ⟨τ₂, .step hs₁ hr₂, h₂⟩

theorem proof_reaches_left (hi : f.Inj) {d d' : St 𝔸 S' X × Views 𝔸} {m m' : Mem}
    (hr : RPoolReaches M' d m d' m') :
    ∀ σ : St 𝔸 S X, PRelab f hf σ d.1 →
      ∃ σ', RPoolReaches (M'.restrict f.withView) (σ, d.2) m (σ', d'.2) m' ∧
        PRelab f hf σ' d'.1 := by
  induction hr with
  | refl d m => exact fun σ h => ⟨σ, .refl _ _, h⟩
  | @step d d₁ d₂ m m₁ m₂ B hs _ ih =>
    intro σ h
    obtain ⟨σ₁, hs₁, h₁⟩ := PRelab.proof_step_left (τ := d.1) (𝒱 := d.2) h hi hs
    obtain ⟨σ₂, hr₂, h₂⟩ := ih σ₁ h₁
    exact ⟨σ₂, .step hs₁ hr₂, h₂⟩

theorem proof_exitsV_right {c : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (he : RPoolExitsV (M'.restrict f.withView) c m B x V m') :
    ∀ τ : St 𝔸 S' X, PRelab f hf c.1 τ → RPoolExitsV M' (τ, c.2) m B x V m' := by
  induction he with
  | done hx => exact fun τ h => .done (h.proof_done_iff.1 hx)
  | @step c c₁ m m₁ m₂ B B' x V hs _ ih =>
    intro τ h
    obtain ⟨τ₁, hs₁, h₁⟩ := PRelab.proof_step_right (σ := c.1) (𝒱 := c.2) h hs
    exact .step hs₁ (ih τ₁ h₁)

theorem proof_exitsV_left (hi : f.Inj) {d : St 𝔸 S' X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸} {x : X}
    {V : RA.View 𝔸} (he : RPoolExitsV M' d m B x V m') :
    ∀ σ : St 𝔸 S X, PRelab f hf σ d.1 →
      RPoolExitsV (M'.restrict f.withView) (σ, d.2) m B x V m' := by
  induction he with
  | done hx => exact fun σ h => .done (h.proof_done_iff.2 hx)
  | @step d d₁ m m₁ m₂ B B' x V hs _ ih =>
    intro σ h
    obtain ⟨σ₁, hs₁, h₁⟩ := PRelab.proof_step_left (τ := d.1) (𝒱 := d.2) h hi hs
    exact .step hs₁ (ih σ₁ h₁)

theorem proof_diverges_right (h : PRelab f hf σ τ)
    (hd : RPoolDiverges (M'.restrict f.withView) (σ, 𝒱) m) : RPoolDiverges M' (τ, 𝒱) m := by
  obtain ⟨𝓓, h0, hstep⟩ := hd
  refine ⟨fun d m => ∃ σ : St 𝔸 S X, PRelab f hf σ d.1 ∧ 𝓓 (σ, d.2) m, ⟨σ, h, h0⟩, ?_⟩
  rintro ⟨τ, 𝒱⟩ m ⟨σ, h, hd⟩
  have h : PRelab f hf σ τ := h
  rcases hstep (σ, 𝒱) m hd with ⟨i, hi⟩ | ⟨B, ⟨σ', 𝒱'⟩, m', hs, hd'⟩
  · exact Or.inl ⟨i, (h.tree i _ hi).trans (congrArg some (Tree.relabel₀_bot f hf))⟩
  · obtain ⟨τ', hs', h'⟩ := h.proof_step_right hs
    exact Or.inr ⟨B, (τ', 𝒱'), m', hs', σ', h', hd'⟩

theorem proof_diverges_left (h : PRelab f hf σ τ) (hi : f.Inj) (hd : RPoolDiverges M' (τ, 𝒱) m) :
    RPoolDiverges (M'.restrict f.withView) (σ, 𝒱) m := by
  obtain ⟨𝓓, h0, hstep⟩ := hd
  refine ⟨fun c m => ∃ τ : St 𝔸 S' X, PRelab f hf c.1 τ ∧ 𝓓 (τ, c.2) m, ⟨τ, h, h0⟩, ?_⟩
  rintro ⟨σ, 𝒱⟩ m ⟨τ, h, hd⟩
  have h : PRelab f hf σ τ := h
  rcases hstep (τ, 𝒱) m hd with ⟨i, hb⟩ | ⟨B, ⟨τ', 𝒱'⟩, m', hs, hd'⟩
  · obtain ⟨t, ht, e⟩ := h.proof_left hb
    exact Or.inl ⟨i, ht.trans (congrArg some (Tree.relabel₀_eq_bot.1 e.symm))⟩
  · obtain ⟨σ', hs', h'⟩ := h.proof_step_left hi hs
    exact Or.inr ⟨B, (σ', 𝒱'), m', hs', τ', h', hd'⟩

variable {MR : Machine 𝔸 (S.withView 𝔸) Mem}

theorem proof_faults_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR) :
    RPoolFaults M' (τ, 𝒱) m ↔ RPoolFaults MR (σ, 𝒱) m := by
  subst hM
  constructor
  · rintro ⟨⟨τ', 𝒱'⟩, m', hr, hF⟩
    obtain ⟨σ', hr', h'⟩ := proof_reaches_left hi hr σ h
    have h'' : PRelab f hf σ' τ' := h'
    exact ⟨(σ', 𝒱'), m', hr', h''.proof_fault_iff.1 hF⟩
  · rintro ⟨⟨σ', 𝒱'⟩, m', hr, hF⟩
    obtain ⟨τ', hr', h'⟩ := proof_reaches_right hr τ h
    have h'' : PRelab f hf σ' τ' := h'
    exact ⟨(τ', 𝒱'), m', hr', h''.proof_fault_iff.2 hF⟩

theorem proof_exitsV_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR)
    {x : X} {V : RA.View 𝔸} :
    RPoolExitsV M' (τ, 𝒱) m B x V m' ↔ RPoolExitsV MR (σ, 𝒱) m B x V m' := by
  subst hM
  exact ⟨fun he => proof_exitsV_left hi he σ h, fun he => proof_exitsV_right he τ h⟩

theorem proof_exits_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR)
    {x : X} : RPoolExits M' (τ, 𝒱) m B x m' ↔ RPoolExits MR (σ, 𝒱) m B x m' := by
  constructor
  · intro he
    obtain ⟨V, hV⟩ := he.exitsV
    exact ((h.proof_exitsV_iff hi hM).1 hV).exits
  · intro he
    obtain ⟨V, hV⟩ := he.exitsV
    exact ((h.proof_exitsV_iff hi hM).2 hV).exits

theorem proof_diverges_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR) :
    RPoolDiverges M' (τ, 𝒱) m ↔ RPoolDiverges MR (σ, 𝒱) m := by
  subst hM
  exact ⟨h.proof_diverges_left hi, h.proof_diverges_right⟩

theorem proof_deadlocks_iff (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR) :
    RPoolDeadlocks9BA M' (τ, 𝒱) m ↔ RPoolDeadlocks9BA MR (σ, 𝒱) m := by
  subst hM
  constructor
  · rintro ⟨⟨τ', 𝒱'⟩, m', hr, hS⟩
    obtain ⟨σ', hr', h'⟩ := proof_reaches_left hi hr σ h
    have h'' : PRelab f hf σ' τ' := h'
    exact ⟨(σ', 𝒱'), m', hr', h''.proof_stuck_iff.1 hS⟩
  · rintro ⟨⟨σ', 𝒱'⟩, m', hr, hS⟩
    obtain ⟨τ', hr', h'⟩ := proof_reaches_right hr τ h
    have h'' : PRelab f hf σ' τ' := h'
    exact ⟨(τ', 𝒱'), m', hr', h''.proof_stuck_iff.2 hS⟩

open Classical in
theorem proof_outR_eq (h : PRelab f hf σ τ) (hi : f.Inj) (hM : M'.restrict f.withView = MR)
    (𝒱 : Views 𝔸) (m : Mem) : outR M' (τ, 𝒱) m = outR MR (σ, 𝒱) m := by
  unfold outR
  by_cases hF : RPoolFaults MR (σ, 𝒱) m
  · have hF' : RPoolFaults M' (τ, 𝒱) m := (h.proof_faults_iff hi hM).2 hF
    rw [RA.ifp hF, RA.ifp hF']
  · have hF' : ¬ RPoolFaults M' (τ, 𝒱) m := fun hF' => hF ((h.proof_faults_iff hi hM).1 hF')
    rw [RA.ifn hF, RA.ifn hF']
    refine congrArg some (Set.ext fun o => ⟨?_, ?_⟩)
    · rintro (⟨B, x, m', he, rfl⟩ | ⟨hd, rfl⟩)
      · exact Or.inl ⟨B, x, m', (h.proof_exits_iff hi hM).1 he, rfl⟩
      · exact Or.inr ⟨(h.proof_diverges_iff hi hM).1 hd, rfl⟩
    · rintro (⟨B, x, m', he, rfl⟩ | ⟨hd, rfl⟩)
      · exact Or.inl ⟨B, x, m', (h.proof_exits_iff hi hM).2 he, rfl⟩
      · exact Or.inr ⟨(h.proof_diverges_iff hi hM).2 hd, rfl⟩

end PRelab

section Triple

variable [Infinite 𝔸] {Mem : Type} [NomSepAlg 𝔸 Mem]

variable {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}

variable {M' : Machine 𝔸 (S'.withView 𝔸) Mem} {MR : Machine 𝔸 (S.withView 𝔸) Mem}

theorem PRelab.proof_poolTripleV_iff (h : PRelab f hf σ τ) (hi : f.Inj)
    (hM : M'.restrict f.withView = MR) :
    RPoolTripleV M' τ PR QR ↔ RPoolTripleV MR σ PR QR := by
  constructor
  · intro ht V p g m hP hj
    obtain ⟨hnf, hex⟩ := ht V p g m hP hj
    exact ⟨fun hF => hnf ((h.proof_faults_iff hi hM).2 hF),
      fun B x V' m' he => hex B x V' m' ((h.proof_exitsV_iff hi hM).2 he)⟩
  · intro ht V p g m hP hj
    obtain ⟨hnf, hex⟩ := ht V p g m hP hj
    exact ⟨fun hF => hnf ((h.proof_faults_iff hi hM).1 hF),
      fun B x V' m' he => hex B x V' m' ((h.proof_exitsV_iff hi hM).1 he)⟩

theorem PRelab.proof_poolTripleTotalV_iff (h : PRelab f hf σ τ) (hi : f.Inj)
    (hM : M'.restrict f.withView = MR) :
    RPoolTripleTotalV M' τ PR QR ↔ RPoolTripleTotalV MR σ PR QR := by
  constructor
  · rintro ⟨ht, hn⟩
    refine ⟨(h.proof_poolTripleV_iff hi hM).1 ht, fun V p g m hP hj => ?_⟩
    obtain ⟨hnd, hnl⟩ := hn V p g m hP hj
    exact ⟨fun hd => hnd ((h.proof_diverges_iff hi hM).2 hd),
      fun hl => hnl ((h.proof_deadlocks_iff hi hM).2 hl)⟩
  · rintro ⟨ht, hn⟩
    refine ⟨(h.proof_poolTripleV_iff hi hM).2 ht, fun V p g m hP hj => ?_⟩
    obtain ⟨hnd, hnl⟩ := hn V p g m hP hj
    exact ⟨fun hd => hnd ((h.proof_diverges_iff hi hM).1 hd),
      fun hl => hnl ((h.proof_deadlocks_iff hi hM).1 hl)⟩

end Triple

end RAV

end SSA
