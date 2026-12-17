module

public import Silmaril.SSA.RoundNames.Access.Defs
import Silmaril.SSA.RoundNames.Observation.Thms

namespace SSA.Pool.RoundNames.Proofs
open _root_.SSA Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

open PoolTraces.History

variable {w : 𝔸} {E : Env 𝔸 W Fml X}

private theorem take_given (k : Port) (a : 𝔸) (r : Part 𝔸 W Fml) :
    (MvLbl.node (X := X) (k.take a r)).given = supp r := by cases k <;> rfl

private theorem take_names (k : Port) (a : 𝔸) (r : Part 𝔸 W Fml) :
    (MvLbl.node (X := X) (k.take a r)).names = insert a (supp r) := by cases k <;> rfl

private theorem key_mem (hw : NomSepAlg.W1 𝔸 W) {k : Port} {a : 𝔸} {T T' g g' r}
    (act : TAct sem T g (k.take a r) T' g') : a ∈ supp g := by
  cases k with
  | lock =>
    obtain ⟨cl, _, _, _, split, _⟩ := act.acquire_inv
    rw [part_W1 hw _ _ _ split, supp_cell]
    simp
  | thread =>
    obtain ⟨Q, _, split, _⟩ := act.join_inv
    rw [part_W1 hw _ _ _ split, supp_hdl]
    simp

private theorem deposit_perm (π : FinPerm 𝔸) (l : MvLbl 𝔸 W Fml X) :
    deposited (π • l) = (deposited l).map π.toEmbedding := by
  cases l with
  | quiet | cont => simp [deposited]
  | node l => cases l <;> simp [deposited, supp_smul]

-- First follow the original observer, rejecting earlier deposits of w.
-- Then read the table. The final summand records a successful receipt.
private abbrev State (E : Env 𝔸 W Fml X) := E.Q ⊕ (Part 𝔸 W Fml ⊕ Part 𝔸 W Fml)

private def part (E : Env 𝔸 W Fml X) : State E → Part 𝔸 W Fml :=
  Sum.elim E.part (Sum.elim id id)

private def readState (b : Bool) (g : Part 𝔸 W Fml) : State E :=
  if b then .inr (.inr g) else .inr (.inl g)

private inductive TestMove (E : Env 𝔸 W Fml X) (w : 𝔸) :
    State E → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml X → Bool → State E → Prop where
  | follow {q B N l m q'} :
      E.move q B N l m q' → w ∉ deposited l → TestMove E w (.inl q) B N l m (.inl q')
  | read (k : Port) (a : 𝔸) (r : Part 𝔸 W Fml) (q : State E) (g : Part 𝔸 W Fml) (b : Bool) :
      a ∈ supp (part E q) → supp (𝔸 := 𝔸) g ⊆ supp (part E q) ∪ supp r → (b = true → w ∈ supp r) →
      TestMove E w q ∅ ∅ (.node (k.take a r)) true (readState b g)

private abbrev test (E : Env 𝔸 W Fml X) (w : 𝔸) : Env 𝔸 W Fml X :=
  ⟨State E, part E, TestMove E w⟩

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}

private instance : MulAction (FinPerm 𝔸) (test E w).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (State E))

private theorem part_perm (env : E.Named D) (π : FinPerm 𝔸) (fixes : ∀ a ∈ D, π a = a)
    (q : State E) : part E (π • q) = π • part E q := by
  rcases q with q | (g | g)
  · exact env.part π fixes q
  · rfl
  · rfl

private theorem named (env : E.Named D) (mem : w ∈ D) : (test E w).Named D where
  part π fixes q := part_perm env π fixes q
  move π fixes q _ _ _ _ _ h := by
    have hw := fixes w mem
    cases h with
    | follow legal off =>
      refine .follow (env.move π fixes _ _ _ _ _ _ legal) ?_
      rw [deposit_perm, ← hw]
      simpa using off
    | read k a r q g b key sub hit =>
      have label : π • MvLbl.node (X := X) (k.take a r) =
          MvLbl.node (k.take (π a) (π • r)) := by cases k <;> rfl
      have next : π • (readState (E := E) b g) = readState b (π • g) := by cases b <;> rfl
      change TestMove E w (π • q) _ _ _ _ (π • readState b g)
      rw [next, label, Finset.map_empty]
      refine .read k _ _ _ _ b ?_ ?_ ?_
      · rw [part_perm env π fixes, supp_smul]
        exact Finset.mem_map.mpr ⟨_, key, rfl⟩
      · rw [part_perm env π fixes, supp_smul, supp_smul, supp_smul, ← Finset.map_union]
        exact Finset.map_subset_map.mpr sub
      · intro hb
        rw [supp_smul]
        exact Finset.mem_map.mpr ⟨_, hit hb, hw⟩
  known _ _ _ _ _ _ h := by
    cases h with
    | follow legal _ => exact env.known _ _ _ _ _ _ legal
    | read => exact Finset.empty_subset _
  fresh _ _ _ _ _ _ h := by
    cases h with
    | follow legal _ => exact env.fresh _ _ _ _ _ _ legal
    | read k => cases k <;> exact Finset.empty_subset _
  made s q _ _ _ _ _ subD bound h := by
    cases h with
    | follow legal _ =>
      obtain ⟨next, label⟩ := env.made _ _ _ _ _ _ _ subD (fun π hp => Sum.inl.inj (bound π hp)) legal
      exact ⟨fun π hp => congrArg Sum.inl (next π hp), label⟩
    | read k a r q g b key sub _ =>
      have prev : supp (part E q) ⊆ s := supports_iff_supp.mp (by
        intro π hp
        rw [← part_perm env π (fun x hx => hp x (subD hx)), bound π hp])
      rw [take_given, Finset.union_empty]
      have ng := supports_iff_supp.mpr (sub.trans (Finset.union_subset_union_left prev))
      refine ⟨fun π hp => ?_, MvLbl.supports_iff.mpr ?_⟩
      · cases b <;> simp [readState, ng π hp]
      · rw [take_names]
        exact Finset.insert_subset (Finset.mem_union_left _ (prev key)) Finset.subset_union_right

private abbrev St (S : ActSig.{u}) (E : Env 𝔸 W Fml X) := Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

private def enter (w : 𝔸) (x : St S E) : St S (test E w) :=
  (x.1, x.2.1, .inl x.2.2)

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
private theorem follow {x y : St S E} {es : List (Event E)}
    (path : Along M sem E es x y) (clean : ∀ e ∈ es, w ∉ deposited e.label)
    (fit : Fits sem x.2.1 (E.part x.2.2)) :
    (sys M sem (test E w)).Reach (enter w x) (enter w y) ∧ Fits sem y.2.1 (E.part y.2.2) := by
  induction path with
  | refl => exact ⟨.refl _, fit⟩
  | step _ move ih =>
    obtain ⟨pre, _⟩ := ih clean fit
    cases move with
    | mk hz act dis => exact ⟨pre.trans (.step (.mk hz act dis)), act.fits ⟨_, hz⟩⟩
  | move e _ mv ih =>
    obtain ⟨pre, _⟩ := ih (fun f hf => clean f (List.mem_append_left _ hf)) fit
    cases mv with
    | mk hz info h hf dis =>
      have off := clean e (by simp)
      rw [congrArg Event.label info.2] at off
      exact ⟨pre.trans (.move (b := e.mark) (.mk hz (.follow info.1 off) h hf dis)), hf⟩

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem read_one (hw : NomSepAlg.W1 𝔸 W) {σ : Cfg 𝔸 S W Fml X} {q : State E}
    {T' g' a r} {k : Port} (fit : Fits sem σ (part E q))
    (act : TAct sem σ.toTbl (part E q) (k.take a r) T' g') (b : Bool) (hit : b = true → w ∈ supp r) :
    ∃ D', (sys M sem (test E w)).Reach (D, σ, q) (D', σ.withTbl T', readState b g') ∧
      Fits sem (σ.withTbl T') g' := by
  obtain ⟨z, hz⟩ := fit
  have plain : (k.take a r).plain := by cases k <;> trivial
  have fit' := act.fitsAt_env plain hz
  have key := key_mem hw act
  have bound := act.supp_part hw
  have names : (k.take a r).names = insert a (supp r) := take_names (X := X) k a r
  rw [names, Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ key)] at bound
  have mv : Move sem σ (part E q) (.node (k.take a r)) (σ.withTbl T') g' :=
    .node (.node plain act) (by cases k <;> exact Finset.disjoint_empty_left _)
  have legal := TestMove.read (w := w) k a r q g' b key bound hit
  refine ⟨D ∪ ∅ ∪ supp z.1, .move (b := true) ?_, fit'⟩
  cases b <;> exact .mk hz legal mv fit' (Finset.disjoint_empty_left _)

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] in
private theorem read_all (hw : NomSepAlg.W1 𝔸 W) {T g}
    (access : Access sem w T g) {σ : Cfg 𝔸 S W Fml X} {q : State E}
    (fit : Fits sem σ g) (tbl : σ.toTbl = T) (eq : part E q = g) :
    ∃ g', Covers M sem (test E w) D σ q (.inr (.inr g')) := by
  induction access generalizing D σ q with
  | hit k act has =>
    obtain ⟨d, p, _⟩ := read_one (D := D) (M := M) hw (eq ▸ fit) (tbl ▸ eq ▸ act) true (fun _ => has)
    exact ⟨_, d, _, p⟩
  | more k act _ ih =>
    obtain ⟨d, p, f⟩ := read_one (D := D) (w := w) (M := M) hw (eq ▸ fit) (tbl ▸ eq ▸ act) false (by simp)
    obtain ⟨g', d', σ', p'⟩ := ih (D := d) (q := readState false _) f rfl rfl
    exact ⟨g', d', σ', p.trans p'⟩

private theorem no_hit (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {x y : St S (test E w)} (path : (sys M sem (test E w)).Reach x y)
    (known : Known (test E w) x.1 x.2.1 x.2.2) (mem : w ∈ x.1)
    (safe : ∀ v, (sys M sem (test E w)).Reach x v → ¬ LFault M sem v.1 v.2.1)
    (init : Apart w x.2.1 ∧ ¬ Stored w x.2.1.toTbl) (before : ∀ g, x.2.2 ≠ .inr (.inr g)) :
    (Apart w y.2.1 ∧ ¬ Stored w y.2.1.toTbl) ∧ ∀ g, y.2.2 ≠ .inr (.inr g) := by
  induction path with
  | refl => exact ⟨init, before⟩
  | tail pre edge ih =>
    rcases edge with step | ⟨_, move⟩
    · have h := Known.reach hw pre known
      have nf := safe _ pre
      have seen := Pool.reach_names pre mem
      cases step with
      | mk _ act dis =>
        exact ⟨clean_step hw hm hi h.pool nf (dis.mono_right Finset.subset_union_left) act seen ih.1, ih.2⟩
    · cases move with
      | mk _ probe mv _ _ =>
        obtain ⟨absent, next⟩ := clean_move mv ih.1
        cases probe with
        | follow _ off => exact ⟨next off, by simp⟩
        | read k _ _ _ _ b _ _ hit =>
          cases b with
          | true => rw [take_given] at absent; exact (absent (hit rfl)).elim
          | false => exact ⟨next (by cases k <;> exact Finset.notMem_empty _), by simp [readState]⟩

variable {T : Tbl 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {A : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {q : E.Q}
  {word : List (Event E)} {y : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- Potential disclosure, even along a finite chain of nested locks and
stopped entries, needs a prior source. Only finite covers and target
validity are used. The source need not be valid. -/
public theorem covers_access (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (cover : CoversAt M sem D (Cfg.one T t c p o) (Cfg.one T t c' p o) (E.part q))
    (valid : ValidRuns M sem (fun _ => Set.univ) Sp A c' p) (more : A ⊆ D)
    (start : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (apart : Apart w (Cfg.one T t c' p o)) (mem : w ∈ D)
    (source : Along M sem E word (D, Cfg.one T t c p o, q) y)
    (read : Access sem w y.2.1.toTbl (E.part y.2.2)) : Supplied w T word := by
  by_contra none
  have table : ¬ Stored w T := fun h => none (.inl h)
  have clean : ∀ e ∈ word, w ∉ deposited e.label := fun e he hw => none (.inr ⟨e, he, hw⟩)
  obtain ⟨pre, fits⟩ := follow source clean fit
  obtain ⟨g, d, σ, post⟩ := read_all (M := M) (D := y.1) (E := E) (q := .inl y.2.2) hw read fits rfl rfl
  have init : Start (test E w) D T t p o (.inl q) :=
    ⟨named start.env mem, start.id, start.tbl, start.part, start.tok,
      fun π hp => congrArg Sum.inl (start.state π hp)⟩
  obtain ⟨d', τ, matched⟩ := cover (test E w) (.inl q) (.inr (.inr g)) init.env init.state rfl
    ⟨d, σ, pre.trans post⟩
  have known := init.known (valid.sup.mono (Finset.coe_subset.mpr more))
  have safe := valid.runs (test E w) D (.inl q) t T o more init stop (fits_one_iff.mp fit)
  exact (no_hit hw hm hi matched known mem (fun v h => (safe v.1 v.2.1 v.2.2 h).nofault)
    ⟨apart, table⟩ (by simp)).2 g rfl

/-- Use the native run order for the test, including the case where
the original observer has no further moves. -/
public theorem leR_access (hw : NomSepAlg.W1 𝔸 W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (ord : LeR M sem Sp A c c' p) (more : A ⊆ D)
    (start : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (apart : Apart w (Cfg.one T t c' p o)) (mem : w ∈ D)
    (source : Along M sem E word (D, Cfg.one T t c p o, q) y)
    (read : Access sem w y.2.1.toTbl (E.part y.2.2)) : Supplied w T word := by
  refine covers_access hw hm hi ?_ ord.valid' more start stop fit apart mem source read
  intro F _ q₀ q₁ env state same reach
  exact ord.shows.covers F D q₀ t T o more ⟨env, start.id, start.tbl, start.part, start.tok, state⟩
    stop (same ▸ fit) q₁ reach

end SSA.Pool.RoundNames.Proofs
