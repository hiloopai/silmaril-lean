module

public import Silmaril.SSA.NamedRunScripts.Realization.Thms

/-! Relating the (T1) environment to the SC tests of a pool run. -/

public section

namespace SSA.NamedRunScripts.Proofs

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A}
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s : Core A S W F X} {v : Finset A × Cfg A S W F X × Cursor A W F}

private theorem image_at (i : ℕ) (π : FinPerm A) {a : A} (ha : a ∈ D) :
    (π • w.atPos D i).image a = some (π a) := by
  have hin : a ∈ w.seen D i := w.seen_mono D (Nat.zero_le i) ha
  change π • (if a ∈ w.seen D i then some a else none) = _
  rw [ite_eq_left hin]
  rfl

private theorem anchor_read {x y : Cursor A W F} {B N : Finset A}
    {l : MvLbl A W F X} {b : Bool} (hx : ∀ a ∈ D, x.image a = some a)
    (r : (observer w D).move x B N l b y) :
    (w.test D).move x B N l b y ∧ ∀ a ∈ D, y.image a = some a := by
  cases r with
  | mk i π hi _ =>
    have fix : ∀ a ∈ D, π a = a := fun a ha =>
      Option.some.inj ((image_at i π ha).symm.trans (hx a ha))
    exact ⟨Read.mk i π hi fix, fun a ha => (image_at (i+1) π ha).trans (congrArg some (fix a ha))⟩

private theorem of_test {x y : Cursor A W F} {B N : Finset A}
    {l : MvLbl A W F X} {b : Bool} (r : (w.test D).move x B N l b y) :
    (observer w D).move x B N l b y := by
  cases r with
  | mk i π hi _ => exact Read.mk i π hi trivial

private theorem anchored (h : (sys M sem (observer w D)).Reach (s.withEnv (w.atPos D 0)) v) :
    (sys M sem (w.test D)).Reach (s.withEnv (w.atPos D 0)) v ∧
      ∀ a ∈ D, v.2.2.image a = some a := by
  induction h with
  | refl =>
    refine ⟨.refl _, fun a ha => ?_⟩
    exact ite_eq_left ha
  | tail _ tick ih =>
    rcases tick with step | ⟨b, mv⟩
    · cases step with
      | mk f st d => exact ⟨ih.1.trans (.step (.mk f st d)), ih.2⟩
    · cases mv with
      | mk f r m f' d =>
        obtain ⟨r', hy⟩ := anchor_read ih.2 r
        exact ⟨ih.1.trans (.move (.mk f r' m f' d)), hy⟩

/-- Beside any pool, the fully equivariant observer and the test fixing
D reach exactly the same endpoints from the literal start. This includes
scheduler knowledge, arbitrary prefixes and trailing selected steps. -/
theorem reach_test_iff :
    (sys M sem (observer w D)).Reach (s.withEnv (w.atPos D 0)) v ↔
      (sys M sem (w.test D)).Reach (s.withEnv (w.atPos D 0)) v := by
  refine ⟨fun h => (anchored h).1, fun h => ?_⟩
  induction h with
  | refl => exact .refl _
  | tail _ tick ih =>
    rcases tick with step | ⟨b, mv⟩
    · exact ih.trans (.step step)
    · cases mv with
      | mk f r m f' d => exact ih.trans (.move (.mk f (of_test r) m f' d))

/-- At every such endpoint the two observers allow identical moves,
including the learnt names. Pool steps and bottom agree by definition. -/
theorem move_at_reach (h : (sys M sem (observer w D)).Reach (s.withEnv (w.atPos D 0)) v)
    {B N : Finset A} {l : MvLbl A W F X} {b : Bool} {y : Cursor A W F} :
    (observer w D).move v.2.2 B N l b y ↔ (w.test D).move v.2.2 B N l b y := by
  exact ⟨fun r => (anchor_read (anchored h).2 r).1, of_test⟩

/-- On words and streams even the same sequence of permutations works.
The start and cursor agreement already enforce the old test's restriction. -/
theorem play_test_iff {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
    (down : ∀ i, w.active (i+1) → w.active i) :
    Play M sem w D (fun _ => True) xs ps ↔
      Play M sem w D (fun π => ∀ a ∈ D, π a = a) xs ps := by
  constructor
  · intro h
    refine ⟨h.start, ?_, h.glue, h.pass⟩
    intro i
    induction i with
    | zero =>
      intro hi a ha
      rw [← agrees (h.glue 0 hi) a ha, h.start]
      rfl
    | succ i ih =>
      intro hi a ha
      rw [← agrees (h.glue _ hi) a (w.seen_mono D (Nat.zero_le _) ha)]
      exact ih (down i hi) a ha
  · exact fun h => ⟨h.start, fun _ _ => trivial, h.glue, h.pass⟩

/-- Infinite marked runs from the literal start coincide, with no bound
on the total set of names or the number of intervening pool steps. -/
theorem inf_test_iff :
    (sys M sem (observer w D)).Inf (s.withEnv (w.atPos D 0)) ↔
      (sys M sem (w.test D)).Inf (s.withEnv (w.atPos D 0)) := by
  constructor
  · intro h
    obtain ⟨live, xs, ps, hs, hp⟩ := inf_iff.mp h
    exact inf_iff.mpr ⟨live, xs, ps, hs, (play_test_iff (fun i _ => live i)).mp hp⟩
  · intro h
    obtain ⟨live, xs, ps, hs, hp⟩ := inf_iff.mp h
    exact inf_iff.mpr ⟨live, xs, ps, hs, (play_test_iff (fun i _ => live i)).mpr hp⟩

variable [∀ k, Nominal A (S.Arg k)]

/-- Use the five clauses of the order at any renamed cursor of a visible
prefix. The scheduler may know more than the observer. The fit must be
checked against the actual renamed frame at this cut. -/
theorem order_at (hv : Visible w D) {i : ℕ} (live : ∀ k < i, w.active k)
    {π : FinPerm A} {d H : Finset A} {T : Tbl A W F} {a : A} {o : Option F}
    {c c' : Tree (thrSigF A F S).R X} {p : Part A W F} {Sp : Finset A → Set (Part A W F)}
    (h : LeR M sem Sp d c c' p) (hd : d ⊆ H) (ha : a ∈ H) (ht : Supports (↑H : Set A) T)
    (hp : supp p ⊆ H) (ho : ∀ f, o = some f → supp f ⊆ H) (hs : StopOk sem Sp o)
    (seen : (w.seen D i).map π.toEmbedding ⊆ H) (fit : Fits sem (Cfg.one T a c p o) (π • w.frame i)) :
    PoolLeR M sem (observer w D) H (Cfg.one T a c p o) (Cfg.one T a c' p o)
      (π • w.atPos D i) := by
  exact h.poolLeR_one _ hd
    ⟨named_at hv H, ha, ht, hp, ho, (cursor_support_iff hv live).mpr seen⟩ hs fit

end SSA.NamedRunScripts.Proofs
