module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names
import Silmaril.Proofs.SSA.PoolScripts.Pass
import Silmaril.Proofs.SSA.PoolScripts.Sequence
import Mathlib.Tactic.Choose

public section
namespace SSA.PoolScripts.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {g : Part A W F} {e : Line A W F X}
  {allow : FinPerm A → Prop} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
  {q : ℕ → Side S E}

private abbrev Point (A : Type u) (S : ActSig.{u}) (W F X : Type u) :=
  Finset A × Cfg A S W F X × Cursor A W F


private theorem read_leg {v u' : Point A S W F X} {b : Bool} (h : Leg (sys M sem (w.env D allow)) v b u') :
    let i := v.2.2.pos
    w.active i ∧ u'.2.2.pos = i+1 ∧
    ∃ π, allow π ∧ v.2.2 = π • w.atPos D i ∧ u'.2.2 = π • w.atPos D (i+1) ∧
      Pass M sem (v.1, v.2.1) v.2.2.part ((w.line i).rename π) (u'.1, u'.2.1) u'.2.2.part := by
  dsimp only
  obtain ⟨d, a, c⟩ := v
  obtain ⟨d', a', c'⟩ := u'
  obtain ⟨_, _, _, hr, hp⟩ := (pass_iff (s := (d, a)) (t := (d', a')) Cursor.part
    (fun x B N l y => Read w D allow x B N l b y) (w.line c.pos).outside).mp h
  cases hr with
  | mk i π hi hπ => exact ⟨hi, rfl, π, hπ, rfl, rfl, hp⟩

private theorem positions {vs : ℕ → Point A S W F X} {bs : ℕ → Bool}
    (h₀ : (vs 0).2.2.pos = 0) {i : ℕ}
    (h : ∀ j < i, Leg (sys M sem (w.env D allow)) (vs j) (bs j) (vs (j+1))) :
    (vs i).2.2.pos = i := by
  induction i with
  | zero => exact h₀
  | succ i ih =>
    rw [(read_leg (h i (Nat.lt_succ_self _))).2.1, ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

private theorem recover {vs : ℕ → Point A S W F X} {bs : ℕ → Bool}
    (down : ∀ j i, j < i → w.active i → w.active j)
    (h₀ : (vs 0).2.2 = w.atPos D 0)
    (h : ∀ i, w.active i → Leg (sys M sem (w.env D allow)) (vs i) (bs i) (vs (i+1))) :
    ∃ ps, Play M sem w D allow (fun i => ((vs i).1, (vs i).2.1)) ps ∧
      ∀ i, (∀ j < i, w.active j) → (vs i).2.2 = ps i • w.atPos D i := by
  have sel : ∀ i, ∃ π, w.active i → allow π ∧ (vs i).2.2 = π • w.atPos D i ∧
      (vs (i+1)).2.2 = π • w.atPos D (i+1) ∧ Pass M sem ((vs i).1, (vs i).2.1)
        (vs i).2.2.part ((w.line i).rename π) ((vs (i+1)).1, (vs (i+1)).2.1) (vs (i+1)).2.2.part := by
    intro i
    by_cases hi : w.active i
    · have eq := positions (congrArg Cursor.pos h₀) (fun j hj => h j (down j i hj hi))
      obtain ⟨π, hr⟩ := (read_leg (h i hi)).2.2
      rw [eq] at hr
      exact ⟨π, fun _ => hr⟩
    · exact ⟨1, fun a => (hi a).elim⟩
  choose f hf using sel
  let ps : ℕ → FinPerm A := fun i => Nat.casesOn i 1 f
  have pos : ∀ i, (∀ j < i, w.active j) → (vs i).2.2 = ps i • w.atPos D i := by
    intro i hi
    cases i with
    | zero => exact h₀.trans (one_smul _ _).symm
    | succ i => exact (hf i (hi i (Nat.lt_succ_self _))).2.2.1
  refine ⟨ps, ⟨rfl, fun i hi => (hf i hi).1, ?_, ?_⟩, pos⟩
  · intro i hi
    exact (pos i (fun j hj => down j i hj hi)).symm.trans (hf i hi).2.1
  · intro i hi
    have hp := (hf i hi).2.2.2
    rw [pos i (fun j hj => down j i hj hi), (hf i hi).2.2.1] at hp
    exact hp

theorem inf_iff :
    (sys M sem (w.env D allow)).Inf (s.withEnv (w.atPos D 0)) ↔
      (∀ i, w.active i) ∧ ∃ xs ps, xs 0 = s ∧ Play M sem w D allow xs ps := by
  constructor
  · intro h
    obtain ⟨a, b, h₀, hl, _⟩ := infinite_sequence h
    have init : (a 0).2.2 = w.atPos D 0 := congrArg (·.2.2) h₀
    have live : ∀ i, w.active i := by
      intro i
      have hp := positions (i := i) (congrArg Cursor.pos init) (fun j _ => hl j)
      exact hp ▸ (read_leg (hl i)).1
    obtain ⟨ps, play, _⟩ := recover (fun j _ _ _ => live j) init (fun i _ => hl i)
    exact ⟨live, _, ps, congrArg (fun v => (v.1, v.2.1)) h₀, play⟩
  · rintro ⟨live, _, _, rfl, play⟩
    exact play_inf play live

theorem reach_iff {n : ℕ} (len : ∀ i, w.active i ↔ i < n) {v : Cursor A W F} (hv : v.pos = n) :
    (sys M sem (w.env D allow)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv v) ↔
      ∃ xs ps, xs 0 = s ∧ Play M sem w D allow xs ps ∧ ps n • w.atPos D n = v ∧
        Steps M sem v.part (xs n) t := by
  constructor
  · intro h
    obtain ⟨m, a, b, h₀, hl, hs⟩ := finite_sequence h
    obtain ⟨he, hs⟩ := steps_drop hs
    have init : (a 0).2.2 = w.atPos D 0 := congrArg (·.2.2) h₀
    have hm : m = n := (positions (congrArg Cursor.pos init) hl).symm.trans
      ((congrArg Cursor.pos he.symm).trans hv)
    subst m
    obtain ⟨ps, play, pos⟩ := recover (fun j i lt hi => (len j).mpr (lt.trans ((len i).mp hi)))
      init (fun i hi => hl i ((len i).mp hi))
    refine ⟨_, ps, congrArg (fun v => (v.1, v.2.1)) h₀, play,
      (pos n (fun i hi => (len i).mpr hi)).symm.trans he.symm, ?_⟩
    rw [← he] at hs
    exact hs
  · rintro ⟨xs, ps, rfl, play, eq, hs⟩
    have hrpre := play_reach play (fun i hi => (len i).mpr hi)
    rw [eq] at hrpre
    exact hrpre.trans (Sys.SReach.reach (steps_lift (a := v) rfl hs))

end SSA.PoolScripts.Proofs
