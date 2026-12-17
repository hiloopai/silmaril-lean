module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Recover
import Silmaril.Proofs.SSA.PoolScripts.Relabel
import Silmaril.Proofs.SSA.PoolScripts.Names

public section
namespace SSA.PoolScripts.Proofs

universe u

open Nom Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  {w : Script A W F X} {D : Finset A}

theorem literal_move_iff {x y : Cursor A W F} {B N : Finset A} {l : MvLbl A W F X} {b : Bool} :
    (w.literal D).move x B N l b y ↔
      w.active x.pos ∧ x = w.atPos D x.pos ∧ B = (w.line x.pos).made ∧
      N = (w.line x.pos).learnt ∧ l = (w.line x.pos).label ∧ b = true ∧ y = w.atPos D (x.pos+1) := by
  constructor
  · intro h
    cases h with
    | mk i π hi he =>
      change π = 1 at he
      subst π
      simp only [map_id, one_smul]
      exact ⟨hi, rfl, rfl, rfl, rfl, trivial, rfl⟩
  · rintro ⟨hi, hx, rfl, rfl, rfl, rfl, rfl⟩
    exact hx.symm ▸ read_id (allow := (· = 1)) rfl hi

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {q : ℕ → Side S E}

private theorem record_literal (back : Backing M sem E w q)
    {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
    (hp : Play M sem w D (· = 1) xs ps) : Recording M sem E w xs q := by
  refine ⟨back, fun i hi => ?_⟩
  have eq : ps (i+1) = 1 := hp.allowed i hi
  have hg : ps i • w.frame i = ps (i+1) • w.frame i := congrArg Cursor.part (hp.glue i hi)
  simpa only [hg, eq, one_smul, line_id] using hp.pass i hi

theorem literal_word (back : Backing M sem E w q) {n : ℕ} (len : ∀ i, w.active i ↔ i < n) :
    (sys M sem (w.literal D)).Reach (s.withEnv (w.atPos D 0)) (t.withEnv (w.atPos D n)) ↔
      Word M sem E (s.withEnv (q 0)) (t.withEnv (q n)) w n := by
  constructor
  · intro h
    obtain ⟨xs, _, h₀, hp, _, ht⟩ := (reach_iff len rfl).mp h
    exact ⟨xs, q, t, record_literal back hp, len, by rw [h₀], ht, rfl⟩
  · rintro ⟨xs, _, t', rc, _, h₀, ht, he⟩
    have hs : xs 0 = s := congrArg (fun v => (v.1, v.2.1)) h₀
    have endEq : t' = t := congrArg (fun v => (v.1, v.2.1)) he
    exact (reach_iff len rfl).mpr ⟨xs, _, hs, play rc D rfl, one_smul _ _, endEq ▸ ht⟩

theorem literal_stream (back : Backing M sem E w q) :
    (sys M sem (w.literal D)).Inf (s.withEnv (w.atPos D 0)) ↔ Stream M sem E (s.withEnv (q 0)) w := by
  constructor
  · intro h
    obtain ⟨live, xs, _, h₀, hp⟩ := inf_iff.mp h
    exact ⟨xs, q, record_literal back hp, live, by rw [h₀]⟩
  · rintro ⟨xs, _, rc, live, h₀⟩
    have hs : xs 0 = s := congrArg (fun v => (v.1, v.2.1)) h₀
    exact inf_iff.mpr ⟨live, xs, _, hs, play rc D rfl⟩

end SSA.PoolScripts.Proofs
