module

public import Silmaril.SSA.QuotientIteration.Positive.Defs
import Silmaril.Proofs.SSA.QuotientIteration.Positive

/-! # Safety and the first entry of the positive-resource loop -/

@[expose] public section

namespace Silmaril.SSA.QuotientIteration.Positive

open _root_.SSA Nom PoolBisimCounter Fork
open scoped PoolBisimCounter

noncomputable def body : Typed.Family M sem ∅ (pos PC) (Typed.Round (pos Unit) (pos PC)) :=
  ⟨step, by exact Proofs.support, by exact Proofs.safe⟩

noncomputable def loop : Typed.Class M sem ∅ (pos PC) (pos Unit) :=
  Typed.dagger hyp (pos_mono PC) body.proj

theorem eval_loop (e : Typed.Entry ∅ (pos PC)) :
    Typed.eval loop e = body.dagger.eval e := rfl

/-- Unfolding both rounds gives an actual check followed by return. -/
theorem first_loop : (body.dagger.tree first.input).val = perform .check (Tree.ret ()) :=
  Proofs.first_loop

/-- Positivity is both necessary and sufficient. Fresh names and tokens
cannot compensate for an absent resource. -/
theorem safe_iff (D : Finset ℤ) (p : Share) :
    M.SafeD sem (pos Unit) (fun _ => ∅) D (body.dagger.tree first.input).val p ↔ 0 < p.1 :=
  Proofs.safe_iff D p

/-- Even dropping the exit postcondition cannot make this representative safe from empty. -/
theorem not_safe_empty : ¬ Safe M sem (body.dagger.tree first.input) := by
  rintro ⟨D, h⟩
  rw [first_loop] at h
  exact (h.unfold.base .check () _ rfl 0 0 rfl).1 rfl

end Silmaril.SSA.QuotientIteration.Positive
