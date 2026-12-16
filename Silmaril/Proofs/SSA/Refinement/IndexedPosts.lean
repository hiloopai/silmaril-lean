module

public import Silmaril.SSA.Refinement.IndexedPosts.Defs

/-! Knowledge-indexed posts in Neel Krishnaswami's *ssa-v2*,
concurrent/invariant-safety.md §4, (H2) and (H3).
These tests use the four observations of the published pool order. -/

public section
namespace SSA.Refinement.IndexedPosts.Proofs

open Nom SepAlg Pool Machine
open scoped ProdAlg
universe u

section General
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Q Q' : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}
  {D : Finset A} {c : Tree (thrSigF A F S).R X} {p : Part A W F}

theorem above (hs : M.SafeDRev sem Q Sp D c p)
    (hQ : ∀ d, D ⊆ d → Q d ⊆ Q' d) : M.SafeDRev sem Q' Sp D c p := by
  let R : SafeRelD A S W F X := fun Q₂ Sp₁ d r v =>
    ∃ Q₁, M.SafeDRev sem Q₁ Sp₁ d r v ∧ ∀ e, d ⊆ e → Q₁ e ⊆ Q₂ e
  refine ⟨R, ⟨Q, hs, hQ⟩, ?_⟩
  rintro Q₂ Sp₁ d r v ⟨Q₁, h, inc⟩
  rcases Tree.cases r with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact safeDF_botRev
  · exact safeDF_retRev h.supports (inc d (Finset.Subset.refl d) (h.unfold.ret x rfl))
  · exact SafeDFRev.node_map h.supports h.unfold id
      (fun _ _ _ de safe => ⟨Q₁, safe, fun f ef => inc f (de.trans ef)⟩)
      (fun _ _ _ _ _ safe => ⟨_, safe, fun _ _ => Set.Subset.rfl⟩)

theorem fork_count {P R : F}
    {κ : (thrSigF A F S).R ⟨.inr .fork, (P, R)⟩ → Tree (thrSigF A F S).R X}
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .fork, (P, R)⟩ κ) p) :
    M.SafeDRev sem (atLeast (D.card + 1)) Sp D (Tree.node ⟨.inr .fork, (P, R)⟩ κ) p := by
  obtain ⟨prec, pc, pp, hp, hj, h⟩ := hs.unfold.fork P R κ rfl
  refine safeD_forkRev hs.supports prec hp hj fun a ha => ⟨(h a ha).1, ?_⟩
  intro pp' hj'
  refine above ((h a ha).2 pp' hj') fun d hd _ _ => ?_
  change D.card + 1 ≤ d.card
  simpa only [Finset.card_insert_of_notMem ha] using Finset.card_le_card hd

theorem returns_of_safe (hs : M.SafeDRev sem Q Sp D c p) (hQ : Monotone Q) :
    Returns M sem Q Sp D c p := by
  intro E _ D₀ q t T o hd _ ho hf D₁ σ q' hr
  have hk : KeptRev M sem t Q D₀ (Cfg.one T t c p o) (E.part q) := by
    refine ⟨⟨hf, ?_⟩, ?_⟩
    · intro s b r h
      by_cases e : s = t
      · subst s
        change (FMap.single t (c, p)).val t = some (b, r) at h
        rw [FMap.val_single_self] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine hs.weaken hd (fun _ _ he _ hx => ⟨rfl, hQ he hx⟩) ?_
        intro d _ _ x hx
        cases o with
        | none => rw [ho d] at hx; exact hx.elim
        | some f => exact ⟨f, FMap.val_single_self _ _, ho d hx⟩
      · change (FMap.single t (c, p)).val s = some (b, r) at h
        rw [FMap.val_single_of_ne e _] at h
        cases h
    · intro _ _ _ h
      cases h
  exact (KeptRev.reach (fun _ _ he => hQ he) hr hk).out

end General

theorem atLeast_mono {A Y : Type u} {n : ℕ} :
    Monotone (atLeast (A := A) (Y := Y) n) := by
  exact fun _ _ h _ hn => le_trans hn (Finset.card_le_card h)

theorem count_rename {A Y : Type u} [SMul (FinPerm A) Y]
    (π : FinPerm A) (n : ℕ) (D : Finset A) (x : Y) :
    π • x ∈ atLeast n (D.map π.toEmbedding) ↔ x ∈ atLeast n D := by
  simp [atLeast]

section Heap
open JoinInvariant

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {D : Finset A}
  {Q : Finset A → Set (PUnit.{1} × Part A (Heap A) A)}

theorem ret_requires (hl : l ∈ D)
    (h : Returns (Std.modelD16 A).Mt sem Q (fun _ => ∅) D (Tree.ret .unit) (part l 0)) :
    ∀ D₀, D ⊆ D₀ → (.unit, part l 0) ∈ Q D₀ := by
  intro D₀ hd
  let E := Pool.Env.still PUnit.{1} (emp : Part A (Heap A) A)
  let σ := Cfg.closed l (Tree.ret .unit : Code A) (part l 0)
  let τ := (σ.dropThr l).putOut l .unit (part l 0)
  have hk : supp (𝔸 := A) (part l 0) ⊆ D₀ := by
    simpa [part, supp_prod, Heap.supp_single, Val.supp_num, NomSepAlg.supp_emp] using hd hl
  have hf : FitsAt sem σ (E.part .unit) (part l 0) := fitsAt_closed (join_emp _)
  have hs : Step (Std.modelD16 A).Mt sem σ (E.part .unit) l ∅ ∅ τ :=
    Step.ret (FMap.val_single_self _ _)
  have hr : (sys (Std.modelD16 A).Mt sem E).Reach (D₀, σ, .unit) (D₀, τ, .unit) := by
    apply Sys.Reach.step
    have hc : supp (𝔸 := A) (part l 0).1 ⊆ D₀ := by
      simpa [part, Heap.supp_single, Val.supp_num] using hd hl
    have he := EStep.mk (D := D₀) hf hs (Finset.disjoint_empty_left _)
    rw [Finset.union_empty, Finset.union_eq_left.mpr hc] at he
    exact he
  have start := start_still (X := PUnit.{1}) (g := (emp : Part A (Heap A) A))
    (by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _) (hd hl) hk
  exact (h E D₀ .unit l _ none hd start (stopOk_empty _) ⟨_, hf⟩ D₀ τ .unit hr
    l .unit (part l 0) (FMap.val_insert_self ..)).2

theorem fixed_count (hl : l ∈ D) :
    let Q := fun (d : Finset A) => {_x : PUnit.{1} × Part A (Heap A) A | d.card = D.card}
    (Std.modelD16 A).Mt.SafeDRev sem Q (fun _ => ∅) D (Tree.ret .unit) (part l 0) ∧
      ¬ Returns (Std.modelD16 A).Mt sem Q (fun _ => ∅) D (Tree.ret .unit) (part l 0) := by
  refine ⟨safeD_retRev (fun π _ => Tree.smul_ret π _) rfl, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  have he : (insert a D).card = D.card := ret_requires hl h _ (Finset.subset_insert ..)
  rw [Finset.card_insert_of_notMem ha] at he
  exact Nat.succ_ne_self _ he

theorem hidden_count (hl : l ∈ D) :
    let M := (Std.modelD16 A).Mt
    let Q := atLeast (D.card + 1)
    EquivSRev M sem (fun _ => ∅) D (Tree.ret .unit) (exampleTree l) (part l 0) ∧
      M.SafeDRev sem Q (fun _ => ∅) D (exampleTree l) (part l 0) ∧
      Returns M sem Q (fun _ => ∅) D (exampleTree l) (part l 0) ∧
      ¬ Returns M sem Q (fun _ => ∅) D (Tree.ret .unit) (part l 0) := by
  have h := observations hl
  have hs := fork_count h.1.safe
  exact ⟨⟨h.2, h.1⟩, hs, returns_of_safe hs atLeast_mono, fun hr =>
    Nat.not_succ_le_self D.card (ret_requires hl hr _ (Finset.Subset.refl D))⟩

theorem incompatible (hl : l ∈ D) (R : Code A → Prop)
    (out : ∀ c, R c → Returns (Std.modelD16 A).Mt sem (atLeast (D.card + 1))
      (fun _ => ∅) D c (part l 0))
    (includeSafe : ∀ c, (Std.modelD16 A).Mt.SafeDRev sem (atLeast (D.card + 1))
      (fun _ => ∅) D c (part l 0) → R c) :
    ¬ (∀ c c', LeSRev (Std.modelD16 A).Mt sem (fun _ => ∅) D c c' (part l 0) →
      R c' → R c) := by
  obtain ⟨eqv, safe, _, no⟩ := hidden_count hl
  exact fun down => no (out _ (down _ _ eqv.1 (includeSafe _ safe)))

end Heap

end SSA.Refinement.IndexedPosts.Proofs
