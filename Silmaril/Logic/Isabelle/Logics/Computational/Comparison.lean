module

public import Silmaril.Logic.Isabelle.Logics.Computational.Truth.Thms

/-! # Agreement on recursive truth expressions and separation at sums -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.Computational

/-- An injection on behaviors cannot preserve bottom and the left injection
simultaneously, even when the two translations of the payload and sum differ. -/
theorem no_strict_embedding (A B : DomainCat.{0})
    (payload : CCL.Program → A) (sum : CCL.Program ↪ LCF.StrictSum A B)
    (hp : payload (CCL.cls .bot) = ⊥) (hs : sum (CCL.cls .bot) = ⊥) :
    ¬ (∀ t, sum (CCL.cls (.inl t)) = LCF.inl (payload (CCL.cls t))) := by
  intro h
  have e : sum (CCL.cls (.inl .bot)) = ⊥ := by rw [h, hp]; rfl
  exact (CCL.Value.pair .tt .bot).not_bot (CCL.cls_eq.mp (sum.injective (e.trans hs.symm)))

namespace Truth

/-- The recursive call appears only in the unused branch. -/
def returns : Truth 0 := .fix (.cond (.bit true) (.bit false) .here)

/-- Now the condition itself demands the recursive call. -/
def loops : Truth 0 := .fix (.cond .here (.bit false) (.bit false))

example : returns.value () = some false := rfl
example : loops.value () = none := rfl
example : CCL.eval? 8 (returns.program ()) = some (.bit false) := rfl

/-- Two bindings. The inner one can still name the outer argument. -/
def nested : Truth 1 := .fix (.fix (.up (.up .here)))

example : nested.value ((), some true) = some true := rfl
example : CCL.eval? 12 (nested.program ((), some true)) = some (.bit true) := rfl

theorem returns_pure : (logic.{0} CCL.axioms).Derives Ground.signature ∅
    (CCL.sentence (CCL.evaluation (returns.program ()) (.bit false))) :=
  (result_iff LCF.standard returns () false).mp (denotational LCF.standard returns ())

/-- This obstruction holds at every evaluation bound and for every result. -/
theorem loops_no_result (v : CCL.Value) : ¬ (logic.{0} CCL.axioms).Derives Ground.signature ∅
    (CCL.sentence (CCL.evaluation (loops.program ()) v)) :=
  fun d => (divergence_iff LCF.standard loops ()).mpr (denotational LCF.standard loops ()) v
    ((CCL.eval_iff _ _).mpr d)

end Truth

end Silmaril.Logic.Isabelle.Logics.Computational
