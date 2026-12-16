module

public import Silmaril.SSA.Refinement.Observations.Examples.Defs
public import Silmaril.Proofs.SSA.Refinement.Observations.Return
public import Silmaril.SSA.Krishnaswami.Model.Node.Thms

/-! New open-pool counterexample in Neel Krishnaswami's token machine. -/

public section

namespace SSA.Refinement.Observations.Proofs

open Pool SepAlg Nom Machine.DetCounter
open scoped ProdAlg
open Examples
attribute [local instance] Examples.parts Examples.tokens

variable {d f : Program} {E : Pool.Env ℕ World PUnit PUnit} {D : Finset ℕ}
  {σ : Config} {q : E.Q} {t : ℕ} {T : Tbl ℕ World PUnit} {o : Option PUnit}

theorem sem_equivariant (π : FinPerm ℕ) (φ : PUnit) (r : Part ℕ World PUnit)
    (h : r ∈ sem φ) : π • r ∈ sem (π • φ) := by
  obtain rfl : r = emp := h
  exact smul_eq_of_fixes_supp (by simp [supp_emp])

private theorem whole {g w : World} (h : Join owned.1 g w) : w = .held := by
  rcases h with ⟨e, _⟩ | ⟨_, rfl⟩
  · cases e
  · rfl

private theorem no_take {B : Finset ℕ} {b : PUnit} {w : World} :
    ¬ (mach ℕ).ActStep aTake .held B b w := by
  rintro ⟨_, he, hm, _⟩
  cases (step_take he hm).1

theorem ret_safe : SafeRetRev (mach ℕ) sem D (Tree.ret PUnit.unit) owned :=
  Machine.safeD_retRev (fun π _ => Tree.smul_ret π PUnit.unit) (Set.mem_univ _)

theorem wait_safe (hd : Supports (↑D : Set ℕ) d) :
    SafeRetRev (mach ℕ) sem D (wait d) owned := by
  apply Machine.safeD_baseRev (Tree.supports_node_const (fun _ _ => rfl) hd)
  intro g w hj
  rw [whole hj]
  exact ⟨Option.some_ne_none _, fun _ _ _ h _ => (no_take h).elim⟩

theorem wait_no_step (hp : σ.pool = FMap.single t (wait d, owned)) {v} :
    ¬ (sys (mach ℕ) sem E).step (D, σ, q) v := by
  intro hs
  cases hs with
  | @mk _ _ _ _ a _ _ _ _ st _ =>
    have ha := st.mem_pool
    rw [hp] at ha
    obtain rfl : a = t := Finset.mem_singleton.mp ha
    have ent : σ.pool.val a = some (wait d, owned) := by rw [hp, FMap.val_single_self]
    obtain ⟨_, _, _, _, _, _, hj, act, _⟩ := st.base_inv ent
    rw [whole hj.1] at act
    exact no_take act

-- This relation has only moves on the left. They can all be copied before
-- executing the first instruction on the right.
inductive Waiting (E : Pool.Env ℕ World PUnit PUnit) (d f : Program) :
    Finset ℕ × Config × E.Q → Finset ℕ × Config × E.Q → Prop
  | mk {D : Finset ℕ} {T : Tbl ℕ World PUnit} {t : ℕ} {o : Option PUnit} {q : E.Q} :
      Waiting E d f (D, Cfg.one T t (wait d) owned o, q) (D, Cfg.one T t f owned o, q)

theorem wait_sim : (sys (mach ℕ) sem E).Sim (sys (mach ℕ) sem E) (Waiting E d f) := by
  constructor
  · rintro _ _ _ ⟨⟩ hs
    exact (wait_no_step rfl hs).elim
  · rintro _ _ b ⟨B, τ, r⟩ ⟨⟩ hm
    obtain ⟨_, rfl, _, mv⟩ := copy_move hm f
    exact ⟨b, _, mv, id, .mk⟩
  · rintro _ _ ⟨⟩ hb
    exact (one_not_bot (Ne.symm (Tree.bot_ne_node _ _)) hb).elim

theorem wait_le (hd : Supports (↑D : Set ℕ) d) (hs : SafeRetRev (mach ℕ) sem D f owned) :
    LeRev (mach ℕ) sem D (wait d) f owned := by
  refine ⟨wait_safe hd, hs, showsLe_iff.mpr ?_⟩
  intro E _ B q t T o _ _ _
  have h := (wait_sim (E := E) (d := d) (f := f)).until (fun _ _ => False)
  obtain ⟨e, a, v, i⟩ := PoolLe.of_until h
    (by rintro _ _ ⟨⟩; exact ⟨rfl, fun hn => (Finset.singleton_ne_empty _ hn).elim⟩)
    (fun _ _ h => h.elim) (Waiting.mk (D := B) (q := q) (t := t) (T := T) (o := o))
  exact ⟨e, a, v, i⟩

theorem test_start : Start idle {0, 1} Tbl.nil 0 owned none PUnit.unit := by
  apply start_still
  · simp [supp_emp]
  · simp
  · simp [owned, supp_prod, supp_tok, supp_emp]

theorem test_fit : Fits sem (Cfg.one Tbl.nil 0 d owned none) (idle.part PUnit.unit) :=
  ⟨_, fitsAt_one (join_emp _)⟩

theorem still_disabled (hp : σ.pool = FMap.single t (wait d, owned)) :
    Disabled (sys (mach ℕ) sem idle) (D, σ, PUnit.unit) := by
  rintro _ (hs | ⟨_, hm⟩)
  · exact wait_no_step hp hs
  · cases hm with
    | mk _ mv _ _ _ => exact mv

theorem wait_dead :
    At (mach ℕ) sem dead idle {0, 1} (Cfg.one Tbl.nil 0 (wait d) owned none) .unit .unit :=
  ⟨_, _, .refl _, Finset.singleton_ne_empty _, one_not_bot (Ne.symm (Tree.bot_ne_node _ _)),
    still_disabled rfl⟩

theorem strict :
    LeRev (mach ℕ) sem ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned ∧
    ¬ LeRev (mach ℕ) sem ∅ (Tree.ret PUnit.unit) (wait (Tree.ret PUnit.unit)) owned ∧
    ¬ Order (mach ℕ) sem {dead} (fun _ => ∅) ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned := by
  refine ⟨wait_le ret_safe.supports ret_safe, ?_, ?_⟩
  · intro k
    obtain ⟨_, step⟩ := return_enabled (M := mach ℕ) (D := {0, 1}) (x := PUnit.unit) test_fit
    obtain ⟨_, _, rfl⟩ := return_step step
    obtain ⟨he, _, hr⟩ := k.shows.ends idle _ _ _ _ _ (Finset.empty_subset _) test_start
      (stopOk_empty _) test_fit _ _ ⟨rfl, _, .step step⟩
    rcases hr.cases_head with e | ⟨_, h, _⟩
    · exact Finset.singleton_ne_empty _ ((congrArg (fun v => v.2.1.pool.dom) e).trans he)
    · exact still_disabled rfl _ h
  · intro h
    exact return_no_test test_fit dead_laws.2 rfl
      (h.extra idle _ _ _ _ _ (Finset.empty_subset _) test_start (stopOk_empty _) test_fit dead rfl _ wait_dead)

end SSA.Refinement.Observations.Proofs
