module

public import Silmaril.SSA.Refinement.IndexedPosts.Defs
public import Silmaril.SSA.Refinement.Outbox.N5
public import Silmaril.SSA.Refinement.Observations.Examples.Thms

/-! Knowledge-indexed posts in Neel Krishnaswami's *ssa-v2*,
concurrent/invariant-safety.md §4, (H2) and (H3).
The last test also includes the joint stuck observation. -/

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

theorem lock_count {R : F}
    {κ : (thrSigF A F S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF A F S).R X}
    (hs : M.SafeDRev sem Q Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p) :
    M.SafeDRev sem (atLeast (D.card + 1)) Sp D (Tree.node ⟨.inr .newlock, R⟩ κ) p := by
  obtain ⟨prec, pR, p₀, hp, hj, h⟩ := hs.unfold.newlock R κ rfl
  refine safeD_newlockRev hs.supports prec hp hj fun a ha pp' hj' =>
    above (h a ha pp' hj') fun d hd _ _ => ?_
  change D.card + 1 ≤ d.card
  simpa only [Finset.card_insert_of_notMem ha] using Finset.card_le_card hd

omit [∀ k, Nominal A (S.Arg k)] in
theorem ret_at {x : X} (h : Outbox.Returns M sem Q Sp D (Tree.ret x) p)
    {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {D₀ : Finset A}
    {q : E.Q} {t : A} {T : Tbl A W F} {o : Option F} {z : Part A W F}
    (hd : D ⊆ D₀) (start : Start E D₀ T t p o q) (stop : StopOk sem Sp o)
    (hf : FitsAt sem (Cfg.one T t (Tree.ret x : Tree (thrSigF A F S).R X) p o) (E.part q) z)
    (hw : supp (𝔸 := A) z.1 ⊆ D₀) : (x, p) ∈ Q D₀ := by
  let σ := Cfg.one T t (Tree.ret x : Tree (thrSigF A F S).R X) p o
  let τ := (σ.dropThr t).putOut t x p
  have hs : Step M sem σ (E.part q) t ∅ ∅ τ := Step.ret (FMap.val_single_self _ _)
  have hr : (sys M sem E).Reach (D₀, σ, q) (D₀, τ, q) := by
    apply Sys.Reach.step
    have he := EStep.mk (D := D₀) hf hs (Finset.disjoint_empty_left _)
    rw [Finset.union_empty, Finset.union_eq_left.mpr hw] at he
    exact he
  exact (h E D₀ q t T o hd start stop ⟨_, hf⟩ D₀ τ q hr t x p (FMap.val_insert_self ..)).2

end General

theorem atLeast_mono {A Y : Type u} {n : ℕ} :
    Monotone (atLeast (A := A) (Y := Y) n) := by
  exact fun _ _ h _ hn => le_trans hn (Finset.card_le_card h)

theorem count_rename {A Y : Type u} [SMul (FinPerm A) Y]
    (π : FinPerm A) (n : ℕ) (D : Finset A) (x : Y) :
    π • x ∈ atLeast n (D.map π.toEmbedding) ↔ x ∈ atLeast n D := by
  simp [atLeast]

section Posts
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X] {D : Finset A}
  {Q : Finset A → Set (X × Part A W F)}

theorem atLeast_independent_iff {n : ℕ} :
    Outbox.Independent D (atLeast (Y := X × Part A W F) n) ↔
      ∀ z : X × Part A W F, n ≤ (D ∪ supp z).card := by
  constructor
  · intro hi z
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq A n
    let d := D ∪ supp z
    have h : z ∈ atLeast n (d ∪ s) := by
      change n ≤ (d ∪ s).card
      rw [← hs]
      exact Finset.card_le_card Finset.subset_union_right
    exact hi _ d z Finset.subset_union_left (Finset.Subset.refl d) h
  · intro h _ _ z _ hz _
    exact le_trans (h z) (Finset.card_le_card hz)

end Posts

section Heap
open Outbox.N5

local notation "sem" => Std.Fml.sem

variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {D : Finset A}
  {Q : Finset A → Set (PUnit.{1} × Resources A)}

theorem ret_requires (hl : l ∈ D)
    (h : Outbox.Returns (Std.modelD16 A).Mt sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0))) :
    ∀ D₀, D ⊆ D₀ → (.unit, part l (.num 0)) ∈ Q D₀ := by
  intro D₀ hd
  let r := part l (.num 0)
  let E := Pool.Env.still PUnit.{1} (emp : Resources A)
  let σ := Cfg.closed l (Tree.ret .unit : Code A) r
  have hf : FitsAt sem σ (E.part .unit) r := fitsAt_closed (join_emp _)
  apply ret_at h hd (starts (hd hl) (hd hl)).1 (stopOk_empty _) hf
  change supp (𝔸 := A) (Heap.single l (.num 0)) ⊆ D₀
  simpa [Heap.supp_single, Val.supp_num] using hd hl

theorem fixed_count (hl : l ∈ D) :
    let Q := fun (d : Finset A) => {_x : PUnit.{1} × Resources A | d.card = D.card}
    (Std.modelD16 A).Mt.SafeDRev sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) ∧
      ¬ Outbox.Returns (Std.modelD16 A).Mt sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) := by
  refine ⟨safeD_retRev (fun π _ => Tree.smul_ret π _) rfl, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  have he : (insert a D).card = D.card := ret_requires hl h _ (Finset.subset_insert ..)
  rw [Finset.card_insert_of_notMem ha] at he
  exact Nat.succ_ne_self _ he

theorem hidden_count (hl : l ∈ D) :
    let M := (Std.modelD16 A).Mt
    let Q := atLeast (D.card + 1)
    EquivSRev M sem (fun _ => ∅) D (Tree.ret .unit) (wide l) (part l (.num 0)) ∧
      M.SafeDRev sem Q (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
      Outbox.Valid M sem Q (fun _ => ∅) D (wide l) (part l (.num 0)) ∧
      ¬ Outbox.Returns M sem Q (fun _ => ∅) D (Tree.ret .unit) (part l (.num 0)) := by
  have h := observations hl
  have hs := fork_count h.1.safe
  exact ⟨⟨h.2, h.1⟩, hs, Outbox.valid_of_safe monotone_const atLeast_mono hs, fun hr =>
    Nat.not_succ_le_self D.card (ret_requires hl hr _ (Finset.Subset.refl D))⟩

theorem incompatible (hl : l ∈ D) (R : Code A → Prop)
    (out : ∀ c, R c → Outbox.Returns (Std.modelD16 A).Mt sem (atLeast (D.card + 1))
      (fun _ => ∅) D c (part l (.num 0)))
    (includeSafe : ∀ c, (Std.modelD16 A).Mt.SafeDRev sem (atLeast (D.card + 1))
      (fun _ => ∅) D c (part l (.num 0)) → R c) :
    ¬ (∀ c c', LeSRev (Std.modelD16 A).Mt sem (fun _ => ∅) D c c' (part l (.num 0)) →
      R c' → R c) := by
  obtain ⟨eqv, safe, _, no⟩ := hidden_count hl
  exact fun down => no (out _ (down _ _ eqv.1 (includeSafe _ safe)))

end Heap

section Temporary
open Observations Observations.Examples Machine.DetCounter

private theorem at_pair {c c' : Program}
    (h : Order (mach ℕ) sem {dead} (fun _ => ∅) ∅ c c' owned) :
    Order (mach ℕ) sem {dead} (fun _ => ∅) {0, 1} c c' owned :=
  ⟨LeRev.mono h.base (Finset.empty_subset _),
    fun E _ d q t T o _ => h.extra E d q t T o (Finset.empty_subset _)⟩

theorem stuck_count :
    let D : Finset ℕ := {0, 1}
    let r : Program := Tree.ret PUnit.unit
    Order (mach ℕ) sem {dead} (fun _ => ∅) D r temporary owned ∧
      Order (mach ℕ) sem {dead} (fun _ => ∅) D temporary r owned ∧
      (mach ℕ).SafeDRev sem (atLeast 3) (fun _ => ∅) D temporary owned ∧
      Outbox.Valid (mach ℕ) sem (atLeast 3) (fun _ => ∅) D temporary owned ∧
      ¬ Outbox.Returns (mach ℕ) sem (atLeast 3) (fun _ => ∅) D r owned := by
  let D : Finset ℕ := {0, 1}
  have eqv := at_pair temporary_equiv.1
  have safe : (mach ℕ).SafeDRev sem (atLeast 3) (fun _ => ∅) D temporary owned := by
    have hs := lock_count eqv.base.safe
    rw [show ({0, 1} : Finset ℕ).card + 1 = 3 by decide] at hs
    exact hs
  refine ⟨at_pair temporary_equiv.2, eqv, safe,
    Outbox.valid_of_safe monotone_const atLeast_mono safe, ?_⟩
  intro h
  obtain ⟨start, ⟨z, hf⟩, _⟩ := wait_dead (d := ⊥)
  have hw : supp (𝔸 := ℕ) z.1 ⊆ D := by rw [supp_tok]; exact Finset.empty_subset _
  have he := ret_at h (Finset.Subset.refl D) start (stopOk_empty _) (fitsAt_one_iff.mp hf) hw
  exact (by decide : ¬ 3 ≤ ({0, 1} : Finset ℕ).card) he

end Temporary

end SSA.Refinement.IndexedPosts.Proofs
