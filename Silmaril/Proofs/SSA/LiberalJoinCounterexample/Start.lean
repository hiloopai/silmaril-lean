module

public import Silmaril.SSA.LiberalJoinCounterexample.Defs
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside.Thms

/-! Independent Silmaril check of the reachability boundary in Neel
Krishnaswami's prose counterexample. -/

public section

namespace SSA.LiberalJoinCounterexample.Proofs

open Pool
open SC.Pool (LibSt)
open scoped ProdAlg

private theorem beside_pool {mark : Bool} {x y : Config × Resource × State}
    {B N : Finset ℕ} {l : Label} {b : Bool}
    (h : BsEnv sem (observer mark) x B N l b y) : y.1.pool = x.1.pool := by
  rcases h with ⟨_⟩ | ⟨_⟩ <;> rfl

private theorem stays_empty {mark : Bool} {x y : LibState}
    {B N : Finset ℕ} {l : Label} {b : Bool}
    (h : (liberal mark).move x B N l b y) (hx : x.pool.pool.dom = ∅) :
    y.pool.pool.dom = ∅ := by
  rcases h with ⟨thr, _⟩ | ⟨env, _⟩
  · rcases thr with ⟨st, _⟩ | ⟨st, _⟩
    all_goals
      have ht := st.mem_pool
      dsimp only at hx
      rw [hx] at ht
      exact (Finset.notMem_empty _ ht).elim
  · have eq : y.pool.pool = x.pool.pool := beside_pool env
    rw [eq, hx]

theorem unreachable (mark : Bool) (d : Finset ℕ) (σ : Config) (q : State) :
    ¬ (sys M sem (liberal mark)).Reach
      (d, σ, LibSt.start S Unit ((observer mark).part q) q) source := by
  have inv {v : Finset ℕ × Config × LibState} (r : (sys M sem (liberal mark)).Reach
      (d, σ, LibSt.start S Unit ((observer mark).part q) q) v) :
      v.2.2.pool.pool.dom = ∅ := by
    induction r with
    | refl => rfl
    | tail _ tr ih =>
      rcases tr with st | ⟨_, mv⟩
      · cases st; exact ih
      · cases mv with
        | mk _ per _ _ _ => exact stays_empty per ih
  intro h
  exact Finset.singleton_ne_empty 0 (inv h)

end SSA.LiberalJoinCounterexample.Proofs
