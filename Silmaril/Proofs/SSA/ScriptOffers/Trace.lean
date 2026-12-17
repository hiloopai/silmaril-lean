module

public import Silmaril.SSA.ScriptOffers.Defs
public import Silmaril.SSA.KrishnaswamiRenameRun.Thms
public import Silmaril.SSA.PoolScripts.Sequence.Thms
public import Silmaril.SSA.PoolScripts.Runs.Thms

/-! Extracting actual passes with recurrent marks and a D4 name bound. -/

public section

namespace SSA.ScriptOffers.Proofs

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X Y : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [Nominal A Y]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} {s : Core A S W F X} {x : E.Q}
  {w : Script A W F X} {xs : ℕ → Core A S W F X} {q : ℕ → E.Q}

omit [Nominal A X] in
/-- Reach a boundary from any earlier boundary, retaining exact knowledge. -/
theorem Trace.reach (h : Trace M sem E w xs q) {i j : ℕ} (le : i ≤ j) :
    (sys M sem E).Reach ((xs i).withEnv (q i)) ((xs j).withEnv (q j)) := by
  induction j, le using Nat.le_induction with
  | base => exact .refl _
  | succ j _ ih =>
    have p := h.pass j
    rw [h.frame, h.frame] at p
    let b := (w.line j).outside.getD false
    obtain ⟨u, walk, mv⟩ := (pass_iff E.part (fun x B N l y => E.move x B N l b y)
      (w.line j).outside).mpr ⟨_, _, _, h.move j, p⟩
    change (sys M sem E).SReach _ u at walk
    exact ih.trans ((Sys.SReach.reach walk).trans (Sys.Reach.move mv))

omit [Nominal A X] in
/-- Record a run in the restricted system without dropping any unmarked
environment moves. Each post-move boundary satisfies the restriction. -/
theorem record {P : Whole S E → Prop} (h : ((sys M sem E).into P).Inf (s.withEnv x)) :
    ∃ w xs q, xs 0 = s ∧ q 0 = x ∧ Trace M sem E w xs q ∧
      ∀ i, P ((xs (i+1)).withEnv (q (i+1))) := by
  obtain ⟨a, b, init, leg, marks⟩ := infinite_sequence h
  let xs : ℕ → Core A S W F X := fun i => ((a i).1, (a i).2.1)
  let q := fun i => (a i).2.2
  have line (i) : ∃ e : Line A W F X, e.outside = some (b i) ∧
      Pass M sem (xs i) (E.part (q i)) e (xs (i+1)) (E.part (q (i+1))) ∧
      E.move (q i) e.made e.learnt e.label (b i) (q (i+1)) := by
    obtain ⟨u, path, mv, _⟩ := leg i
    have steps : (sys M sem E).SReach (a i) u := Sys.rtg_mono (fun _ _ k => k.1) path
    obtain ⟨B, N, l, r, p⟩ := (pass_iff (s := xs i) (t := xs (i+1)) E.part
      (fun x B N l y => E.move x B N l (b i) y) (some (b i))).mp ⟨u, steps, mv⟩
    exact ⟨⟨B, N, l, some (b i)⟩, rfl, p, r⟩
  choose e hb hp hm using line
  let w : Script A W F X := ⟨fun i => E.part (q i), e, fun _ => True⟩
  refine ⟨w, xs, q, by simp [xs, init, Core.withEnv], by simp [q, init, Core.withEnv],
    ⟨fun _ => trivial, ?_, fun _ => rfl, hp, ?_⟩, ?_⟩
  · intro i
    obtain ⟨j, ge, mark⟩ := marks i
    exact ⟨j, ge, trivial, (hb j).trans (congrArg some mark)⟩
  · intro i
    simpa only [w, hb, Option.getD_some] using hm i
  · intro i
    obtain ⟨_, _, _, ok⟩ := leg i
    exact ok

variable [∀ k, Nominal A (S.Arg k)] [MulAction (FinPerm A) E.Q]

/-- Krishnaswami's D4 restriction supplies one concrete infinite trace.
All knowledge at its boundaries lies in the initial names and the chosen set. -/
theorem record_within (he : M.Equivariant)
    (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hw : NomSepAlg.W1 A W) (k : Known E s.1 s.2 x) {U : Set A} (hu : U.Infinite)
    (h : (sys M sem E).Inf (s.withEnv x)) :
    ∃ w xs q, xs 0 = s ∧ q 0 = x ∧ Trace M sem E w xs q ∧
      ∀ i, (↑(xs i).1 : Set A) ⊆ ↑s.1 ∪ U := by
  obtain ⟨w, xs, q, start, init, tr, bound⟩ :=
    record (s := s) (SC.Pool.Infs.within he hf hw k hu h)
  refine ⟨w, xs, q, start, init, tr, fun i => ?_⟩
  cases i with
  | zero => rw [start]; exact Set.subset_union_left
  | succ i => exact bound i

end SSA.ScriptOffers.Proofs
