module

public import Silmaril.SSA.RoundNames.Observation.Defs
import Silmaril.SSA.RoundNames.Flow.Thms

public section
namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

open PoolTraces.History

variable {w : 𝔸} {E : Env 𝔸 W Fml X} {T : Tbl 𝔸 W Fml}

/-- Construct the initial private support without bounding the table. -/
theorem apart_one {s : Finset 𝔸} {a : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (avoid : w ∉ s) (id : a ∈ s)
    (code : Supports (↑s : Set 𝔸) c) (part : supp p ⊆ s)
    (token : ∀ Q, o = some Q → supp Q ⊆ s) :
    Apart w (Cfg.one T a c p o) := by
  refine ⟨s, avoid, Cfg.supports_iff.mpr ⟨Tbl.supports_nil, ?_, FMap.supports_empty, ?_, ?_⟩⟩
  · exact FMap.supports_single id (supports_pair code (supports_iff_supp.mpr part))
  · exact supports_iff_supp.mpr (by change supp (emp : Part 𝔸 W Fml) ⊆ s; simp [NomSepAlg.supp_emp])
  · exact supports_tokOne id (fun Q h => supports_iff_supp.mpr (token Q h))

/-- Even if the environment knows the secret, a private step cannot
put it into a clean table or obtain it from such a table. -/
theorem clean_step (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {D B N : Finset 𝔸} {g t} {σ τ : Cfg 𝔸 S W Fml X} (known : Supports (↑D : Set 𝔸) σ)
    (safe : ¬ LFault M sem D σ) (fresh : Disjoint B D) (h : Step M sem σ g t B N τ)
    (mem : w ∈ D) (clean : Apart w σ ∧ ¬ Stored w σ.toTbl) :
    Apart w τ ∧ ¬ Stored w τ.toTbl := by
  obtain ⟨l, localStep, ex⟩ := expose_step hw known safe fresh h
  obtain ⟨⟨s, avoid, bound⟩, table⟩ := clean
  obtain ⟨take, store⟩ := exchange_flow ex table
  have off : w ∉ s ∪ B ∪ l.given := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨avoid, fun made => Finset.disjoint_left.mp fresh made mem⟩, take⟩
  obtain ⟨state, label⟩ := BStep.supports hw hm hi localStep bound
  exact ⟨⟨_, off, state⟩, store (fun h => off (MvLbl.supports_iff.mp label (deposited_subset l h)))⟩

theorem clean_move {σ τ : Cfg 𝔸 S W Fml X} {l g g'}
    (h : Move sem σ g l τ g') (clean : Apart w σ ∧ ¬ Stored w σ.toTbl) :
    w ∉ l.given ∧ (w ∉ deposited l → Apart w τ ∧ ¬ Stored w τ.toTbl) := by
  have next : Apart w τ := by
    obtain ⟨d, off, sup⟩ := clean.1
    exact ⟨d, off, own_move sup h⟩
  cases h with
  | quiet _ => exact ⟨Finset.notMem_empty _, fun _ => clean⟩
  | cont out _ _ => exact ⟨apart_out clean.1 out, fun _ => ⟨next, clean.2⟩⟩
  | node act _ =>
    obtain ⟨take, put⟩ := exchange_flow (exchange_of_eAct (X := X) act) clean.2
    exact ⟨take, fun off => ⟨next, put off⟩⟩

private theorem prior_snoc {es : List (Event E)} {e} (h : PriorSource w T es)
    (last : w ∈ e.label.given → Supplied w T es) : PriorSource w T (es ++ [e]) := by
  intro pre b post split got
  induction post using List.reverseRecOn with
  | nil =>
    have ends : e = b := by simpa using congrArg List.getLast? split
    subst b
    have eq : es = pre := List.append_cancel_right split
    subst pre
    exact last got
  | append_singleton post f _ =>
    have eq : es = pre ++ b :: post := by
      rw [← List.cons_append, ← List.append_assoc] at split
      simpa only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
        List.append_nil] using congrArg List.dropLast split
    exact h pre b post eq got

variable [MulAction (FinPerm 𝔸) E.Q]

/-- One labelling works for every legal prefix, including all prefixes
of an infinite run. Global freshness excludes the entire initial budget. -/
theorem annotate_run (hw : NomSepAlg.W1 𝔸 W)
    (f : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q)
    (known : Known E (f 0).1 (f 0).2.1 (f 0).2.2)
    (safe : ∀ t, (sys M sem E).Reach (f 0) t → ¬ LFault M sem t.1 t.2.1) :
    ∃ (B : ℕ → Finset 𝔸) (l : ℕ → MvLbl 𝔸 W Fml X), ∀ n,
      (∀ i ≤ n, (sys M sem E).tr (f i) (f (i+1))) →
      Tick M sem (f n).2.1 (f (n+1)).2.1 (B n) (l n) ∧ Disjoint (B n) (f 0).1 := by
  classical
  have edge {s t} (pre : (sys M sem E).Reach (f 0) s) (h : (sys M sem E).tr s t) :
      ∃ B l, Tick M sem s.2.1 t.2.1 B l ∧ Disjoint B (f 0).1 := by
    rcases h with step | ⟨_, move⟩
    · have ks := (Known.reach hw pre known).pool
      have nf := safe _ pre
      cases step with
      | mk _ act dis =>
        have fresh := dis.mono_right Finset.subset_union_left
        obtain ⟨l, ownStep, table⟩ := expose_step hw ks nf fresh act
        exact ⟨_, l, .inl ⟨_, _, ownStep, table⟩, fresh.mono_right (reach_names pre)⟩
    · cases move with
      | mk _ _ mv _ _ =>
        exact ⟨∅, .quiet, .inr ⟨rfl, rfl, _, _, _, mv⟩, Finset.disjoint_empty_left _⟩
  have prefixReach (n) (steps : ∀ i < n, (sys M sem E).tr (f i) (f (i+1))) :
      (sys M sem E).Reach (f 0) (f n) := by
    induction n with
    | zero => exact .refl _
    | succ i ih =>
      exact (ih (fun j hj => steps j (Nat.lt_succ_of_lt hj))).tail (steps i (Nat.lt_succ_self i))
  have pick (n) : ∃ B l, (∀ i ≤ n, (sys M sem E).tr (f i) (f (i+1))) →
      Tick M sem (f n).2.1 (f (n+1)).2.1 B l ∧ Disjoint B (f 0).1 := by
    by_cases h : ∀ i ≤ n, (sys M sem E).tr (f i) (f (i+1))
    · obtain ⟨B, l, ok⟩ := edge (prefixReach n (fun i hi => h i hi.le)) (h n le_rfl)
      exact ⟨B, l, fun _ => ok⟩
    · exact ⟨∅, .quiet, fun steps => (h steps).elim⟩
  choose B l ok using pick
  exact ⟨B, l, ok⟩

/-- Name accounting for a concrete native history. The environmental
heap may hold the atom throughout. A quiet update does not supply it. -/
theorem along_source (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {x y : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {word : List (Event E)}
    (path : Along M sem E word x y)
    (known : Known E x.1 x.2.1 x.2.2) (initial : Apart w x.2.1) (mem : w ∈ x.1)
    (safe : ∀ t, (sys M sem E).Reach x t → ¬ LFault M sem t.1 t.2.1) :
    PriorSource w x.2.1.toTbl word ∧
      (¬ Supplied w x.2.1.toTbl word → Apart w y.2.1 ∧ ¬ Stored w y.2.1.toTbl) := by
  induction path with
  | refl =>
    refine ⟨?_, fun h => ⟨initial, fun h' => h (.inl h')⟩⟩
    intro pre e post eq
    simp at eq
  | @step es x t v prev step ih =>
    obtain ⟨prior, clean⟩ := ih known initial mem safe
    refine ⟨prior, fun none => ?_⟩
    have reach := reach_iff.mpr ⟨es, prev⟩
    have src := Known.reach hw reach known
    have seen : w ∈ t.1 := (Pool.reach_names reach) mem
    have nofault := safe t reach
    cases step with
    | mk fit act dis =>
      exact clean_step hw hm hi src.pool nofault (dis.mono_right Finset.subset_union_left)
        act seen (clean none)
  | @move es x t v e prev mv ih =>
    obtain ⟨prior, clean⟩ := ih known initial mem safe
    cases mv with
    | mk _ info h _ _ =>
      have label := congrArg Event.label info.2
      refine ⟨prior_snoc prior ?_, ?_⟩
      · intro given
        by_contra none
        rw [label] at given
        exact (clean_move h (clean none)).1 given
      · intro none
        have before : ¬ Supplied w x.2.1.toTbl es := by
          rintro (stored | ⟨e', he, has⟩)
          · exact none (.inl stored)
          · exact none (.inr ⟨e', List.mem_append_left _ he, has⟩)
        apply (clean_move h (clean before)).2
        intro put
        exact none (.inr ⟨e, by simp, by rw [label]; exact put⟩)

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {A D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {t : 𝔸} {o : Option Fml} {q : E.Q} {word : List (Event E)}

/-- Observable (NI). The source may retain w. The target does not.
Its validity excludes a read using only a frame, and finite coverage
yields the identical public history, even for hidden target schedules. -/
theorem leR_source (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (ord : LeR M sem Sp A c c' p) (more : A ⊆ D) (start : Start E D T t p o q)
    (stop : StopOk sem Sp o) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (apart : Apart w (Cfg.one T t c' p o)) (mem : w ∈ D)
    {y} (source : Along M sem E word (D, Cfg.one T t c p o, q) y) :
    PriorSource w T word := by
  have obs := (shows_iff.mp ord.shows E D q t T o more start stop fit).1
  obtain ⟨D', σ', path⟩ := obs.covers word y.1 y.2.1 y.2.2 source
  have init := start.known (ord.valid'.sup.mono (Finset.coe_subset.mpr more))
  have safe := ord.valid'.runs E D q t T o more start stop (fits_one_iff.mp fit)
  exact (along_source hw hm hi path init apart mem (fun v h => (safe v.1 v.2.1 v.2.2 h).nofault)).1

end SSA.Pool.RoundNames.Proofs
