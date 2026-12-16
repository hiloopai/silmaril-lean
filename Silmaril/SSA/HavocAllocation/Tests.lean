module

import Silmaril.SSA.HavocAllocation.Thms
import Silmaril.SSA.HavocDerivations.Boundary.Thms

/-! # Exchanging allocation with the reset of arbitrarily long chains -/

namespace SSA.HavocAllocation.Client

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

local notation "Loc" => Ty.base SBase.loc
local notation "Q" => chains (𝔸 := ℕ)
local notation "L" => resultType Q SEOp.alloc (numT 0) Tm.unit
local notation "r" => response Loc
local notation "P" => liftA (thr ℕ) Q
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

-- The remainder is empty and the stoup demands the returned cell and
-- a whole restored chain. Both outer placements hold at this contract.
example (p : Placement) :
    CEqReg (poolEq ℕ) L (.new (body p Q (numT 0) r)) (.new (body .after Q (numT 0) r)) P := by
  have e := all_outer_new (poolEq ℕ) OuterSoundness.sat_standard p chains_determinate
    (response_typed (w := numT 0))
  rwa [star_emp] at e

-- Even with the freshness guard and outer rules allowed, the
-- corresponding body equation is impossible.
example (b : Bool) (p : Placement) (h : p ≠ .after) :
    ¬ D (.eqReg b (L).wk (body p Q (numT 0) r) (body .after Q (numT 0) r)
      ((P).wk.and Assn.fresh)) := by
  rw [open_iff b p h chains_determinate]
  intro emp
  obtain ⟨v, hv, sz⟩ := chains_size (𝔸 := ℕ) (PUnit.unit, 0) 2
  have eq : v = Heap.empty := emp _ hv
  rw [eq] at sz
  exact Nat.noConfusion sz

-- A single proof of the removal test would derive exchange and
-- absorption with arbitrary threaded continuations and remainders.
example (b : Bool)
    (test : D (.eqReg b L
      (.exhale .unit (Q).wk (CTm.op SEOp.alloc (numT 0) (supply (Q).wk r)).wk)
      (.op SEOp.alloc (numT 0) (.exhale .unit (Q).wk.wk (supply (Q).wk r).wk)) P))
    (p : Placement) (F : CAssn (thr ℕ) [Loc]) (k : sig.LTy) (K : LTyR (thr ℕ).parts [Loc] k)
    (t : CTm (thr ℕ) [Loc, Loc] k .reg) (ε : Fx)
    (ht : D (.reg .part K.wk t (input (Q).wk (pt (.var .z) (numT 0)) F.wk) ε)) :
    D (.eqReg b K (p.region Q SEOp.alloc (numT 0) t)
      (.op SEOp.alloc (numT 0) (CTm.havoc (Q).wk t)) ((P).star F)) := by
  apply (removal_test_iff chains_determinate).mp test p F k K t ε
  rwa [alloc_postAt_num]

-- To refute the private equation at a fixed flag, the interpretation
-- may vary with the bound on the law contexts.
example (b : Bool) (p : Placement)
    (sep : ∀ n : ℕ, ∃ E : Bool → EqSem (thr ℕ),
      (∀ j : CJudg (thr ℕ) (eff ℕ), Direct j →
        (∀ γ : (model ℕ).env j.ctx, (Nom.supp (𝔸 := ℕ) γ).card ≤ n) → j.Sem E (effSem ℕ)) ∧
      ¬ CEqReg (E b) L (.new (body p Q (numT 0) r)) (.new (body .after Q (numT 0) r)) P) :
    ¬ D (.eqReg b L (.new (body p Q (numT 0) r)) (.new (body .after Q (numT 0) r)) P) := by
  intro e
  obtain ⟨n, hn⟩ := bounded_contexts e
  obtain ⟨E, laws, ne⟩ := sep n
  exact ne (hn E laws)

end SSA.HavocAllocation.Client
