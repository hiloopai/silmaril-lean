module

public import Silmaril.SSA.AssertionIdeas.Loops.Defs

/-! # Invariants, guards and simulation on the original precondition -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB

universe u
variable {H X Y Z : Type u} {c c' : X → Beh H (Y ⊕ X)} {d : Z → Beh H (Y ⊕ Z)}
  {I : Post H X} {Q : Post H Y} {m : X → Beh H Z}

theorem InductiveAt.sound (inv : InductiveAt c I Q) (x : X) : I x ⊆ raw (dagger c x) Q := by
  intro h hh
  apply (wp_iSup _ _).mpr
  intro n
  induction n generalizing x h with
  | zero => exact Catastrophic.wp_bot
  | succ n ih =>
    change h ∈ raw (seq (c x) (Sum.elim ret (approx c n))) Q
    rw [raw_seq]
    refine Catastrophic.wp_mono ?_ (inv x hh)
    rintro ⟨y | a, w⟩ hw
    · exact (Catastrophic.wp_pure _).mpr hw
    · exact ih a hw

theorem weakest_invariant (c : X → Beh H (Y ⊕ X)) (Q : Post H Y) :
    InductiveAt c (fun x => raw (dagger c x) Q) Q := by
  intro x
  change raw (dagger c x) Q ⊆ _
  rw [dagger_fix, raw_seq]
  intro h hh
  refine Catastrophic.wp_mono ?_ hh
  rintro ⟨y | a, w⟩ hw
  · change w ∈ raw (ret y) Q at hw
    rwa [raw_ret] at hw
  · exact hw

theorem loop_test {x : X} {h : H} :
    h ∈ raw (dagger c x) Q ↔ ∃ I, InductiveAt c I Q ∧ h ∈ I x := by
  exact ⟨fun ht => ⟨_, weakest_invariant c Q, ht⟩, fun ⟨_, hc, hp⟩ => InductiveAt.sound hc x hp⟩

/-- Relative uniformity (§§5.8–9). The state map can use the heap.
Only its safety and the square on the invariant are needed. -/
theorem simulate (inv : InductiveAt c I Q) (safe : ∀ x h, h ∈ I x → m x h ≠ ⊤)
    (square : ∀ x, Set.EqOn (seq (c x) (liftSim m)) (seq (m x) d) (I x)) (x : X) :
    Equation (I x) (dagger c x) (seq (m x) (dagger d)) Q := by
  have stage (n : Nat) (x : X) : Set.EqOn (approx c n x) (seq (m x) (approx d n)) (I x) := by
    induction n generalizing x with
    | zero => exact fun h hh => ((seq_bot_iff _ _).mpr (safe x h hh)).symm
    | succ n ih =>
      intro h hh
      let k := Sum.elim ret (approx d n)
      have next (a : Y ⊕ X) : Set.EqOn (Sum.elim ret (approx c n) a)
          (seq (liftSim m a) k) (Sum.elim Q I a) := by
        cases a with
        | inl y => simp [liftSim, ret_seq, k, Set.EqOn]
        | inr z => simpa [liftSim, seq_assoc, ret_seq, k] using ih z
      change seq (c x) (Sum.elim ret (approx c n)) h = seq (m x) (fun a => seq (d a) k) h
      rw [seq_congr_at (inv x hh) next, ← seq_assoc, ← seq_assoc]
      exact congrArg (fun v : Catastrophic ((Y ⊕ Z) × H) => v.bind fun z => k z.1 z.2) (square x hh)
  apply equation_iff_guard.mpr
  refine ⟨InductiveAt.sound inv x, guard_iff.mpr fun h hh => ?_⟩
  have sup : dagger d = ⨆ n, approx d n := by funext z a; simp [dagger, iSup_apply]
  rw [sup, seq_iSup_right, iSup_apply]
  exact iSup_congr (fun n => stage n x hh)

theorem loop_congr (inv : InductiveAt c I Q)
    (eq : ∀ x, Set.EqOn (c x) (c' x) (I x)) (x : X) :
    Equation (I x) (dagger c x) (dagger c' x) Q := by
  have lift : liftSim (H := H) (X := X) (Y := Y) ret = ret := by
    funext a
    cases a <;> simp [liftSim, ret_seq]
  have h := simulate (m := ret) (d := c') inv (fun _ _ _ => Catastrophic.pure_ne_top _)
    (by simpa only [lift, seq_ret, ret_seq] using eq) x
  simpa only [ret_seq] using h

theorem guard_invariant (inv : InductiveAt c I Q) (x : X) :
    Equation (I x) (dagger c x) (dagger (fun a => Ghost.guard (I a) (c a)) x) Q := by
  exact loop_congr inv (fun _ _ hh => (ite_eq_left hh).symm) x

theorem fix_inv {s s' : Y → Beh H Z} {R : Post H Z}
    (body : ∀ a, Equation (I a) (c a) (c' a) (Sum.elim Q I))
    (exit : ∀ y, Equation (Q y) (s y) (s' y) R) (x : X) :
    Equation (I x) (seq (dagger c x) s) (seq (dagger c' x) s') R := by
  exact (loop_congr (fun a => (body a).left) (fun a => (body a).agrees) x).seq exit

end Silmaril.Proofs.SSA.AssertionIdeas
