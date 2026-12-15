module

public import Silmaril.SSA.Krishnaswami.Thread.Embed.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Embed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

theorem proof_supports_of_insert {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α : Type*}
    [MulAction (FinPerm 𝔸) α] {x : α} {D : Finset 𝔸}
    (h : ∀ a ∉ D, Supports (↑(insert a D) : Set 𝔸) x) : Supports (↑D : Set 𝔸) x := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a D)
  have hbD : b ∉ D := fun h => hb (Finset.mem_insert_of_mem h)
  have hab : a ∉ insert b D := fun h => by
    rcases Finset.mem_insert.1 h with rfl | h
    · exact hb (Finset.mem_insert_self _ _)
    · exact ha h
  have key := (h a ha).inter (h b hbD)
  rwa [Finset.insert_inter_of_notMem hab,
    Finset.inter_eq_left.2 (Finset.subset_insert b D)] at key

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X Y : Type u} [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_thr_ret (x : X) : thr (ret x : Tree S.R X) = (ret x : Tree (thrSig 𝔸 S).R X) :=
  mapSig_ret _ _ x

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_thr_bot : thr (⊥ : Tree S.R X) = (⊥ : Tree (thrSig 𝔸 S).R X) :=
  mapSig_bot _ _

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_thr_node (a : S.Act) (κ : S.R a → Tree S.R X) :
    thr (node a κ) =
      node (⟨.inl a.kind, a.arg⟩ : (thrSig 𝔸 S).Act) fun b => thr (κ b) :=
  mapSig_node _ _ a κ

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_thr_node_mk (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X) :
    thr (node (⟨k, v⟩ : S.Act) κ) =
      node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) fun b => thr (κ b) :=
  proof_thr_node (⟨k, v⟩ : S.Act) κ

omit [DecidableEq 𝔸] [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem proof_thr_injective : Function.Injective (thr : Tree S.R X → Tree (thrSig 𝔸 S).R X) :=
  mapSig_injective fun a a' h => by
    obtain ⟨k, v⟩ := a
    obtain ⟨k', v'⟩ := a'
    cases h
    rfl

omit [Infinite 𝔸] in
theorem proof_smul_thr (π : FinPerm 𝔸) (c : Tree S.R X) :
    π • (thr c : Tree (thrSig 𝔸 S).R X) = thr (π • c) :=
  smul_mapSig (fun _ _ => rfl) (fun _ _ _ => HEq.rfl) π c

omit [Infinite 𝔸] in
theorem proof_thr_supports {s : Set 𝔸} {c : Tree S.R X} (hs : Supports s c) :
    Supports s (thr c : Tree (thrSig 𝔸 S).R X) :=
  fun π hπ => by rw [proof_smul_thr, hs π hπ]

omit [Infinite 𝔸] in
theorem proof_smul_detach (π : FinPerm 𝔸) (a : 𝔸) (r : Tree (thrSig 𝔸 S).R X) :
    π • Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) (fun _ => r) =
      Tree.node (⟨.inr .detach, π a⟩ : (thrSig 𝔸 S).Act) fun _ => π • r :=
  smul_node π _ _

omit [Infinite 𝔸] in
theorem proof_supports_detach {s : Set 𝔸} {a : 𝔸} {r : Tree (thrSig 𝔸 S).R X} (ha : a ∈ s)
    (hr : Supports s r) :
    Supports s (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) fun _ => r) :=
  fun π hπ => by rw [proof_smul_detach, hπ a ha, hr π hπ]

omit [Infinite 𝔸] in
theorem proof_smul_spawn (π : FinPerm 𝔸) (c r : Tree (thrSig 𝔸 S).R X) :
    π • spawn c r = spawn (π • c) (π • r) := by
  refine (smul_node π _ _).trans (congrArg (Tree.node _) (funext fun b => ?_))
  rcases b with a | u
  · refine (proof_smul_detach π (π⁻¹ a) r).trans ?_
    rw [FinPerm.apply_inv_self]
    rfl
  · rfl

omit [Infinite 𝔸] in
theorem proof_supports_spawn {s : Set 𝔸} {c r : Tree (thrSig 𝔸 S).R X} (hc : Supports s c)
    (hr : Supports s r) : Supports s (spawn c r) :=
  fun π hπ => by rw [proof_smul_spawn, hc π hπ, hr π hπ]

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ} {X : Type u} [Nominal 𝔸 X]

theorem Safe.proof_safeT (ht : ¬ tot) {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} (hs : M.Safe {emp} D c h Q) (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ)
    (O : Finset ℕ) :
    M.SafeT tot sem lvl (fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) Sp D
      (Tree.thr c) ((h, τ) : Part 𝔸 W Fml) m O := by
  refine ⟨fun Q' Sp' D' c' p' m' O' => ∃ (c : Tree S.R X) (h : W),
      Q' = (fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) ∧ Sp' = Sp ∧
      c' = Tree.thr c ∧ p' = (h, τ) ∧ m' = m ∧ O' = O ∧ M.Safe {emp} D' c h Q,
    ⟨c, h, rfl, rfl, rfl, rfl, rfl, rfl, hs⟩, ?_⟩
  rintro _ _ D _ _ _ _ ⟨c, h, rfl, rfl, rfl, rfl, rfl, rfl, hs⟩
  have hsup := Tree.proof_thr_supports (𝔸 := 𝔸) hs.supports
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · rw [Tree.proof_thr_bot]
    exact safeTF_bot ht
  · rw [Tree.proof_thr_ret] at hsup ⊢
    exact safeTF_ret hsup ⟨rfl, rfl, hs.ret_mem⟩
  · rw [Tree.proof_thr_node_mk] at hsup ⊢
    refine safeTF_base hsup fun g w hj => ?_
    obtain ⟨hnf, hst⟩ := hs.unfold.2.2 emp h g w rfl (join_emp h) hj
    refine ⟨hnf _ κ rfl, fun htot => (ht htot).elim, fun B b w' hstep hd => ?_⟩
    obtain ⟨O₁, hO, hmem, hsub, hdis⟩ := hstep
    obtain ⟨h', s', hs', hI, hj', hg', hr⟩ := hst B (supp (b, w')) (κ b) w'
      ⟨⟨k, v⟩, κ, O₁, b, rfl, hO, hmem, hsub, ⟨D, hs.supports, hd⟩, hdis, rfl, rfl⟩ hd
    obtain rfl : s' = emp := hI
    obtain rfl := join_func (join_emp h') hj'
    exact ⟨h', hg', κ b, h', rfl, rfl, rfl, rfl, rfl, rfl, hr⟩

section Spawn

variable {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {m : WithTop ℕ} {O : Finset ℕ} {c r : Tree (thrSig 𝔸 S).R X} {Qf : Fml} {pc pp : Part 𝔸 W Fml}

theorem proof_safeT_spawn (hQ : supp Qf ⊆ D) (he : ∀ pq ∈ sem Qf, pq = emp) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (hc : ∀ a ∉ D, M.SafeT tot sem lvl (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) c pc
      (lvl Qf) ∅)
    (hr : ∀ a ∉ D, M.SafeT tot sem lvl Q Sp (insert a D) r pp m O) :
    M.SafeT tot sem lvl Q Sp D (Tree.spawn c r) p m O :=
  safeT_fork
    (Tree.proof_supports_spawn (proof_supports_of_insert fun a ha => (hc a ha).supports)
      (proof_supports_of_insert fun a ha => (hr a ha).supports))
    hQ hj hn fun a ha => ⟨hc a ha, fun _ hpp =>
      safeT_detach (Tree.proof_supports_detach (Finset.mem_coe.2 (Finset.mem_insert_self a D))
        (hr a ha).supports) hpp he (hr a ha)⟩

theorem proof_safeTot_spawn (hQ : supp Qf ⊆ D) (he : ∀ pq ∈ sem Qf, pq = emp) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (hc : ∀ a ∉ D, M.SafeTot tot sem lvl (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) c pc
      (lvl Qf) ∅)
    (hr : ∀ a ∉ D, M.SafeTot tot sem lvl Q Sp (insert a D) r pp m O) :
    M.SafeTot tot sem lvl Q Sp D (Tree.spawn c r) p m O :=
  safeTot_fork
    (Tree.proof_supports_spawn (proof_supports_of_insert fun a ha => (hc a ha).supports)
      (proof_supports_of_insert fun a ha => (hr a ha).supports))
    hQ hj hn fun a ha => ⟨hc a ha, fun _ hpp =>
      safeTot_detach (Tree.proof_supports_detach (Finset.mem_coe.2 (Finset.mem_insert_self a D))
        (hr a ha).supports) hpp he (hr a ha)⟩

end Spawn

end Machine

end SSA
