module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names

public section
namespace SSA.PoolScripts.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {g : Part A W F} {e : Line A W F X}
  {allow : FinPerm A → Prop} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
  {q : ℕ → Side S E}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem steps_lift {Q : Type u} {f : Q → Part A W F} {a : Q} (hf : f a = g)
    (h : Steps M sem g s t) :
    Relation.ReflTransGen (EStep M sem f) (s.withEnv a) (t.withEnv a) := by
  subst g
  induction h with
  | refl => exact .refl
  | @tail v u _ st ih =>
    obtain ⟨_, _⟩ := v
    obtain ⟨_, _⟩ := u
    cases st with
    | mk fit step fresh => exact ih.tail (.mk fit step fresh)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem steps_drop {Q : Type u} {f : Q → Part A W F} {a b : Finset A × Cfg A S W F X × Q}
    (h : Relation.ReflTransGen (EStep M sem f) a b) :
    b.2.2 = a.2.2 ∧ Steps M sem (f a.2.2) (a.1, a.2.1) (b.1, b.2.1) := by
  induction h with
  | refl => exact ⟨rfl, .refl⟩
  | tail _ st ih =>
    cases st with
    | mk fit step fresh =>
      obtain ⟨eq, ih⟩ := ih
      refine ⟨eq, ih.tail ?_⟩
      rw [← eq]
      exact .mk fit step fresh

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem pass_iff {Q : Type u} (f : Q → Part A W F)
    (mv : Q → Finset A → Finset A → MvLbl A W F X → Q → Prop) (b : Option Bool) {a a' : Q} :
    (∃ r, Relation.ReflTransGen (EStep M sem f) (s.withEnv a) r ∧
      EMove sem f mv r (t.withEnv a')) ↔
    ∃ B N l, mv a B N l a' ∧ Pass M sem s (f a) ⟨B, N, l, b⟩ t (f a') := by
  constructor
  · rintro ⟨r, st, hm⟩
    obtain ⟨D, σ⟩ := t
    cases hm with
    | mk fit legal move fit' hd =>
      obtain ⟨eq, hs⟩ := steps_drop st
      dsimp [Core.withEnv] at eq
      subst a
      exact ⟨_, _, _, legal, _, _, hs, fit, move, fit', hd, rfl⟩
  · rintro ⟨B, N, l, legal, r, z, hs, fit, move, fit', hd, eq⟩
    refine ⟨r.withEnv a, steps_lift rfl hs, ?_⟩
    unfold Core.withEnv
    rw [eq]
    exact .mk fit legal move fit' hd

omit [∀ k, Nominal A (S.Arg k)]

theorem play_step (h : Play M sem w D allow xs ps) (hi : w.active i) :
    let T := sys M sem (w.env D allow)
    ∃ r, T.SReach ((xs i).withEnv (ps i • w.atPos D i)) r ∧
      T.move r true ((xs (i+1)).withEnv (ps (i+1) • w.atPos D (i+1))) := by
  apply (pass_iff _ _ (w.line i).outside).mpr
  refine ⟨_, _, _, ?_, h.pass i hi⟩
  rw [h.glue i hi]
  exact .mk i (ps (i+1)) hi (h.allowed i hi)

theorem play_reach (h : Play M sem w D allow xs ps) {n : ℕ}
    (live : ∀ i < n, w.active i) :
    (sys M sem (w.env D allow)).Reach ((xs 0).withEnv (w.atPos D 0))
      ((xs n).withEnv (ps n • w.atPos D n)) := by
  induction n with
  | zero => rw [h.start, one_smul]; exact .refl _
  | succ n ih =>
    obtain ⟨_, hs, hm⟩ := play_step h (live n (Nat.lt_succ_self _))
    exact ((ih (fun i hi => live i (Nat.lt_succ_of_lt hi))).trans hs.reach).trans (.move hm)

theorem play_inf (h : Play M sem w D allow xs ps) (live : ∀ i, w.active i) :
    (sys M sem (w.env D allow)).Inf ((xs 0).withEnv (w.atPos D 0)) := by
  refine ⟨fun u => ∃ i, u = (xs i).withEnv (ps i • w.atPos D i),
    ⟨0, by rw [h.start, one_smul]; rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨_, hs, hm⟩ := play_step h (live i)
  exact ⟨_, _, hs.reach, hm, i+1, rfl⟩

theorem play_agree (h : Play M sem w D allow xs ps) {j : ℕ} (hij : i ≤ j)
    (live : ∀ k, i ≤ k → k < j → w.active k) :
    ∀ a ∈ w.seen D i, ps i a = ps j a := by
  intro a ha
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    exact (ih (fun k hi hk => live k hi (Nat.lt_succ_of_lt hk))).trans
      (agrees (h.glue j (live j hj (Nat.lt_succ_self _))) a (seen_mono w D hj ha))

end SSA.PoolScripts.Proofs
