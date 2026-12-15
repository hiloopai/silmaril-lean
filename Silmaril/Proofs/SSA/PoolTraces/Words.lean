module

public import Silmaril.SSA.PoolTraces.Defs

/-! Extraction and replay for the pool semantics of Neel Krishnaswami. -/

public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {more : Tail E} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- Reading strictly advances the word, even if the underlying state repeats. -/
theorem consumes {v v' : Cursor E} {B N l b} {more : Tail E} (h : Read D more v B N l b v') :
    (∃ e : Letter E, v.pending = e :: v'.pending ∧ b = e.mark ∧ v'.block = v.block) ∨
    (∃ f, more = some f ∧ v.pending = [] ∧ b = true ∧
      v'.pending = (f v.block).2 ∧ v'.block = v.block + 1) := by
  induction h with
  | letter e => exact .inl ⟨e, rfl, rfl, rfl⟩
  | block f he => exact .inr ⟨f, he, rfl, rfl, rfl, rfl⟩
  | rename _ _ _ ih => exact ih

private theorem legal (hn : E.Named D) {v v' : Cursor E} {B N l b}
    (hr : Read D more v B N l b v') : E.move v.state B N l b v'.state := by
  induction hr with
  | letter e => exact e.legal
  | block f _ n => simpa only [(f n).1.property] using (f n).1.val.legal
  | rename π hp _ ih => exact hn.move π hp _ _ _ _ _ _ ih

theorem named (hn : E.Named D) (more : Tail E) : (along D more).Named D where
  part π hp v := hn.part π hp v.state
  move π hp _ _ _ _ _ _ h := .rename π hp h
  known _ _ _ _ _ _ h := hn.known _ _ _ _ _ _ (legal hn h)
  fresh _ _ _ _ _ _ h := hn.fresh _ _ _ _ _ _ (legal hn h)
  made s v B N l b v' hs hv h := by
    have hq : Supports (↑s : Set 𝔸) v.state := fun π hp => congrArg Cursor.state (hv π hp)
    obtain ⟨hq', hl⟩ := hn.made s _ B N l b _ hs hq (legal hn h)
    exact ⟨fun π hp => congrArg (fun q => Cursor.mk q v'.pending v'.block) (hq' π hp), hl⟩

private abbrev St (S : ActSig.{u}) (E : Env 𝔸 W Fml X) :=
  Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

private def atWord (s : St S E) (w : List (Letter E)) (n : ℕ) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × Cursor E :=
  (s.1, s.2.1, ⟨s.2.2, w, n⟩)

private def erase (s : Finset 𝔸 × Cfg 𝔸 S W Fml X × Cursor E) : St S E :=
  (s.1, s.2.1, s.2.2.state)

omit [∀ k, Nominal 𝔸 (S.Arg k)]

private theorem replay (hn : E.Named D) (more : Tail E) :
    Sys.Sim (sys M sem (along D more)) (sys M sem E) (fun v s => erase v = s) where
  step := by
    rintro _ _ _ rfl h
    cases h with
    | mk hf hs hd => exact ⟨_, .mk hf hs hd, rfl⟩
  move := by
    rintro _ _ b _ rfl h
    cases h with
    | mk hf hm hv hf' hd => exact ⟨b, _, .mk hf (legal hn hm) hv hf' hd, id, rfl⟩
  bot := by rintro _ _ rfl h; exact h

private theorem step {s t : St S E} (h : (sys M sem E).step s t)
    (w : List (Letter E)) (n : ℕ) :
    (sys M sem (along D more)).step (atWord s w n) (atWord t w n) := by
  cases h with
  | mk hf hs hd => exact .mk hf hs hd

private theorem dive {s : St S E} (h : (sys M sem E).Div s) (w : List (Letter E)) (n : ℕ) :
    (sys M sem (along D more)).Div (atWord s w n) :=
  Sys.div_of (R := fun u v => atWord u w n = v)
    (fun _ _ _ he hs => he ▸ ⟨_, step hs w n, rfl⟩) (fun _ _ he hb => he ▸ hb) rfl h

/-- Record only environment moves, with an arbitrary unread suffix. -/
private theorem record {s t : St S E} (h : (sys M sem E).Reach s t) :
    ∃ w : List (Letter E), ∀ (more : Tail E) (w' : List (Letter E)) (n : ℕ),
      (sys M sem (along D more)).Reach (atWord s (w ++ w') n) (atWord t w' n) := by
  induction h with
  | refl => exact ⟨[], fun _ _ _ => .refl _⟩
  | tail _ ht ih =>
    obtain ⟨w, hw⟩ := ih
    rcases ht with hs | ⟨b, hm⟩
    · exact ⟨w, fun f r i => (hw f r i).trans (.step (step hs r i))⟩
    cases hm with
    | @mk A σ τ q q' B N l z hf he hv hf' hd =>
      let e : Letter E := ⟨q, B, N, l, b, q', he⟩
      refine ⟨w ++ [e], fun f r i => ?_⟩
      rw [List.append_assoc]
      exact (hw f (e :: r) i).trans (.move (b := b) (.mk hf (.letter e r i) hv hf' hd))

private theorem finite {s t : St S E} (h : (sys M sem E).Reach s t) :
    ∃ w : List (Letter E), (sys M sem (along D (none : Tail E))).Reach
      (atWord s w 0) (atWord t [] 0) := by
  obtain ⟨w, hw⟩ := record (D := D) h
  exact ⟨w, by simpa only [List.append_nil] using hw none [] 0⟩

private theorem marked {s t : St S E} (hm : (sys M sem E).move s true t) :
    ∃ e : {e : Letter E // e.mark = true},
      ∀ (f : ℕ → {e : Letter E // e.mark = true} × List (Letter E)) n,
      (f n).1 = e → (sys M sem (along D (some f : Tail E))).move
        (atWord s [] n) true (atWord t (f n).2 (n + 1)) := by
  cases hm with
  | @mk A σ τ q q' B N l z hf he hv hf' hd =>
    let e : Letter E := ⟨q, B, N, l, true, q', he⟩
    refine ⟨⟨e, rfl⟩, fun f n h => ?_⟩
    have hb := Read.block (D := D) f rfl n
    rw [h] at hb
    exact .mk hf hb hv hf' hd

/-- Choose a single coherent sequence of blocks from the productive witness. -/
theorem infinite {A : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : Infs M sem E A σ q) :
    ∃ w : List (Letter E), ∃ f, Infs M sem (along D (some f : Tail E)) A σ ⟨q, w, 0⟩ := by
  let I := {s : St S E // (sys M sem E).Inf s}
  have next : ∀ x : I, ∃ (y : I) (t : St S E) (w : List (Letter E))
      (e : {e : Letter E // e.mark = true}),
      (∀ f n, (sys M sem (along D (some f : Tail E))).Reach
        (atWord x.val w n) (atWord t [] n)) ∧
      (∀ f n, (f n).1 = e → (sys M sem (along D (some f : Tail E))).move
        (atWord t [] n) true (atWord y.val (f n).2 (n + 1))) := by
    intro x
    obtain ⟨t, y, hr, hm, hi⟩ := x.property.unfold
    obtain ⟨w, hw⟩ := record (D := D) hr
    obtain ⟨e, he⟩ := marked (D := D) hm
    exact ⟨⟨y, hi⟩, t, w, e, fun f n => by
      simpa only [List.append_nil] using hw (some f) [] n, he⟩
  choose y t w e hr hm using next
  let xs : ℕ → I := Nat.rec ⟨(A, σ, q), h⟩ (fun _ x => y x)
  let f := fun n => (e (xs n), w (xs (n + 1)))
  refine ⟨w (xs 0), f, fun v => ∃ n, v = atWord (xs n).val (w (xs n)) n, ⟨0, rfl⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨_, _, hr (xs n) f n, hm (xs n) f n rfl, n + 1, rfl⟩

variable {A : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q q' : E.Q}

theorem ends_iff (hn : E.Named D) :
    Ends M sem E A σ q τ q' ↔ ∃ w : List (Letter E),
      Ends M sem (along D (none : Tail E)) A σ ⟨q, w, 0⟩ τ ⟨q', [], 0⟩ := by
  constructor
  · rintro ⟨he, A', hr⟩
    obtain ⟨w, hw⟩ := finite (D := D) hr
    exact ⟨w, he, A', hw⟩
  · rintro ⟨_, he, A', hr⟩
    obtain ⟨_, h, rfl⟩ := (replay hn none).reach rfl hr
    exact ⟨he, A', h⟩

theorem covers_iff (hn : E.Named D) :
    Covers M sem E A σ q q' ↔ ∃ w : List (Letter E),
      Covers M sem (along D (none : Tail E)) A σ ⟨q, w, 0⟩ ⟨q', [], 0⟩ := by
  constructor
  · rintro ⟨A', τ, hr⟩
    obtain ⟨w, hw⟩ := finite (D := D) hr
    exact ⟨w, A', τ, hw⟩
  · rintro ⟨_, A', τ, hr⟩
    obtain ⟨_, h, rfl⟩ := (replay hn none).reach rfl hr
    exact ⟨A', τ, h⟩

theorem divAt_iff (hn : E.Named D) :
    DivAt M sem E A σ q q' ↔ ∃ w : List (Letter E),
      DivAt M sem (along D (none : Tail E)) A σ ⟨q, w, 0⟩ ⟨q', [], 0⟩ := by
  constructor
  · rintro ⟨A', τ, hr, hd⟩
    obtain ⟨w, hw⟩ := finite (D := D) hr
    exact ⟨w, A', τ, hw, dive hd [] 0⟩
  · rintro ⟨_, A', τ, hr, hd⟩
    obtain ⟨_, h, rfl⟩ := (replay hn none).reach rfl hr
    exact ⟨A', τ, h, (replay hn none).div rfl hd⟩

theorem infs_iff (hn : E.Named D) :
    Infs M sem E A σ q ↔ ∃ w : List (Letter E), ∃ f,
      Infs M sem (along D (some f : Tail E)) A σ ⟨q, w, 0⟩ :=
  ⟨infinite, fun ⟨_, f, hi⟩ => (replay hn (some f)).inf rfl hi⟩

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

theorem shows_iff :
    ShowsLeS M sem Sp D c c' p ↔ TraceShows M sem Sp D c c' p := by
  constructor
  · intro h E _ A q t T o hs hk ho hf
    have start (more : Tail E) (w : List (Letter E)) : Start (along A more) A T t p o ⟨q, w, 0⟩ :=
      ⟨named hk.env more, hk.id, hk.tbl, hk.part, hk.tok,
        fun π hp => congrArg (fun a => Cursor.mk a w 0) (hk.state π hp)⟩
    exact ⟨fun w σ q' => h.ends _ A _ t T o hs (start none w) ho hf σ ⟨q', [], 0⟩,
      fun w q' => h.covers _ A _ t T o hs (start none w) ho hf ⟨q', [], 0⟩,
      fun w q' => h.divAt _ A _ t T o hs (start none w) ho hf ⟨q', [], 0⟩,
      fun w f => h.infs _ A _ t T o hs (start (some f) w) ho hf⟩
  · intro h
    constructor
    · intro E _ A q t T o hs hk ho hf σ q' he
      obtain ⟨w, hw⟩ := (ends_iff hk.env).mp he
      exact (ends_iff hk.env).mpr ⟨w, (h E A q t T o hs hk ho hf).ends w σ q' hw⟩
    · intro E _ A q t T o hs hk ho hf q' hc
      obtain ⟨w, hw⟩ := (covers_iff hk.env).mp hc
      exact (covers_iff hk.env).mpr ⟨w, (h E A q t T o hs hk ho hf).covers w q' hw⟩
    · intro E _ A q t T o hs hk ho hf q' hd
      obtain ⟨w, hw⟩ := (divAt_iff hk.env).mp hd
      exact (divAt_iff hk.env).mpr ⟨w, (h E A q t T o hs hk ho hf).divAt w q' hw⟩
    · intro E _ A q t T o hs hk ho hf hi
      obtain ⟨w, f, hw⟩ := (infs_iff hk.env).mp hi
      exact (infs_iff hk.env).mpr ⟨w, f, (h E A q t T o hs hk ho hf).infs w f hw⟩

end SSA.Pool.PoolTraces.Proofs
