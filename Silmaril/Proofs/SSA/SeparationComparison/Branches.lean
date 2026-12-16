module

public import Silmaril.Proofs.SSA.SeparationComparison.Routes

/-! Branch extraction for Neel Krishnaswami's *ssa-v2* (A2–A3).
The infinite case chooses a finite prefix and the next marked move
at each recurrent configuration. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine

variable {A W : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  {X : Type} [Nominal A X] {M : Machine A S W} {E F : Env A W}
  {D B N : Finset A} {c d : Tree S.R X} {h k : W} {q r : E.Q}

private abbrev Leg (E : Env A W) := Finset A × Bool × E.Q

-- Read a finite list of moves and then either stop or take the
-- marked move which loads the next list.
private abbrev Cursor (E : Env A W) (C : Type) := E.Q × List (Leg E) × C
private abbrev Next (E : Env A W) (C : Type) := C → Option (Finset A × Cursor E C)

variable {C : Type}

private def advance (f : Next E C) : Cursor E C → Option (Finset A × Bool × Cursor E C)
  | (_, [], c) => (f c).map fun z => (z.1, true, z.2)
  | (_, (N, b, t) :: xs, c) => some (N, b, (t, xs, c))

private abbrev pathEnv (f : Next E C) : Env A W where
  Q := Cursor E C
  frame t := E.frame t.1
  move t N b u := advance f t = some (N, b, u) ∧ E.move t.1 N b u.1

private theorem segments (r0 : M.ARuns E D c h q B N d k r) :
    ∃ xs, ∀ (C : Type) (f : Next E C) (a : C),
      M.ARuns (pathEnv f) D c h (q, xs, a) B N d k (r, [], a) := by
  induction r0 with
  | refl => exact ⟨[], fun _ _ _ => .refl ..⟩
  | step j s j' hd _ ih =>
    obtain ⟨xs, hi⟩ := ih
    exact ⟨xs, fun C f a => .step j s j' hd (hi C f a)⟩
  | @move D c d h w k q t r B N N' b m j hd hh _ ih =>
    obtain ⟨xs, hi⟩ := ih
    exact ⟨(N, b, t) :: xs, fun C f a => .move ⟨rfl, m⟩ j hd hh (hi C f a)⟩

private def locate (f : Next E C) (t : Cursor E C) : ℕ → Cursor E C
  | 0 => t
  | i+1 => let s := locate f t i
           ((advance f s).map fun e => e.2.2).getD s

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] in
private theorem locate_succ {f : Next E C} {t u : Cursor E C} {i : ℕ} {b : Bool}
    (e : advance f (locate f t i) = some (N, b, u)) : locate f t (i+1) = u := by
  simp [locate, e]

private noncomputable def unfoldPath (f : Next E C) (t : Cursor E C) : Branch E := by
  classical
  refine ⟨fun i => (locate f t i).1, fun i =>
    (advance f (locate f t i)).bind fun e =>
      if E.move (locate f t i).1 e.1 e.2.1 e.2.2.1 then some (e.1, e.2.1) else none, ?_⟩
  intro i N b e
  cases eq : advance f (locate f t i) with
  | none => simp [eq] at e
  | some v =>
    obtain ⟨L, a, u⟩ := v
    simp [eq] at e
    obtain ⟨mv, rfl, rfl⟩ := e
    rwa [locate_succ eq]

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] in
private theorem to_line (f : Next E C) (t : Cursor E C) :
    Routes (pathEnv f) (unfoldPath f t).line (fun u i => locate f t i = u) := by
  constructor
  · rintro _ i rfl
    rfl
  · rintro _ i N b u rfl ⟨eq, mv⟩
    refine ⟨Nat.succ i, ⟨rfl, ?_⟩, locate_succ eq⟩
    simp [unfoldPath, eq, mv]

theorem runs_branch_iff :
    M.ARuns E D c h q B N d k r ↔
      ∃ (p : Branch E) (n : ℕ), p.state 0 = q ∧ p.state n = r ∧ p.event n = none ∧
        M.ARuns p.line D c h (0 : ℕ) B N d k n := by
  constructor
  · intro run
    obtain ⟨xs, hi⟩ := segments run
    let f : Next E Unit := fun _ => none
    let t := (q, xs, ())
    obtain ⟨n, en, hr⟩ := route_runs (to_line f t) (t := (0 : ℕ)) rfl (hi Unit f ())
    refine ⟨unfoldPath f t, n, rfl, congrArg Prod.fst en, ?_, hr⟩
    simp [unfoldPath, en, advance, f]
  · rintro ⟨p, n, e, rfl, _, hr⟩
    obtain ⟨_, rfl, run⟩ := route_runs (project_line p) e hr
    exact run

private abbrev Recurrent (M : Machine A S W) (E : Env A W) (X : Type) [Nominal A X] :=
  {s : Finset A × Tree S.R X × W × E.Q // (M.asys E).Inf s}

private def start (x : Recurrent M E X) (xs : List (Leg E)) : Cursor E (Recurrent M E X) :=
  (x.val.2.2.2, xs, x)

private def lifted (x : Recurrent M E X) (xs : List (Leg E)) :=
  (x.val.1, x.val.2.1, x.val.2.2.1, start x xs)

private theorem block (x : Recurrent M E X) :
    ∃ (xs : List (Leg E)) (L : Finset A) (y : Recurrent M E X), ∀ (f : Next E (Recurrent M E X)) ys,
      f x = some (L, start y ys) → ∃ t,
        (M.asys (pathEnv f)).Reach (lifted x xs) t ∧
        (M.asys (pathEnv f)).move t true (lifted y ys) := by
  obtain ⟨⟨D, c, h, q⟩, hi⟩ := x
  obtain ⟨⟨D', d, k, r⟩, ⟨D'', d', k', u⟩, reach, last, rest⟩ := hi.unfold
  obtain ⟨B, N, run, rfl⟩ := ARuns.of_reach reach
  obtain ⟨L, w, m, j, hd, hh, rfl, rfl, rfl⟩ := asys_move_iff.mp last
  obtain ⟨xs, hx⟩ := segments run
  refine ⟨xs, L, ⟨_, rest⟩, fun f ys e => ?_⟩
  refine ⟨_, (hx _ f ⟨_, hi⟩).reach, asys_move_iff.mpr ⟨L, w, ⟨?_, m⟩, j, hd, hh, rfl, rfl, rfl⟩⟩
  simp [advance, e]

theorem infs_branch_iff :
    M.AInfs E D c h q ↔
      ∃ p : Branch E, p.state 0 = q ∧ M.AInfs p.line D c h (0 : ℕ) := by
  constructor
  · intro hInf
    choose xs L y hh using (block (M := M) (E := E) (X := X))
    let f : Next E (Recurrent M E X) := fun x => some (L x, start (y x) (xs (y x)))
    let x : Recurrent M E X := ⟨(D, c, h, q), hInf⟩
    let t := start x (xs x)
    have hi : M.AInfs (pathEnv f) D c h t := by
      refine ⟨fun s => ∃ z, s = lifted z (xs z), ⟨x, rfl⟩, ?_⟩
      rintro _ ⟨z, rfl⟩
      obtain ⟨u, hr, hm⟩ := hh z f (xs (y z)) rfl
      exact ⟨_, _, hr, hm, y z, rfl⟩
    exact ⟨unfoldPath f t, rfl, route_infs (to_line f t) rfl hi⟩
  · rintro ⟨p, e, hi⟩
    exact route_infs (project_line p) e hi

end SSA.SeparationComparison.Proofs
