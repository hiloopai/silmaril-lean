module

public import Silmaril.Proofs.SSA.MorphismCompleteness.CounterRigidity

/-!
# When can a label change a counter?

New consequences of Neel Krishnaswami's pinned label typing and
simulation rules. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Counter.Proofs

open _root_.SSA Ref Nom
open scoped Conservativity.Uniformity

variable {Γ : Ctx sig} {l k : sig.LTy} {m : Mode} {L : LTyR model Γ l}
    {M : LTyR model Γ k} {t : RTm model Γ l (.lab k)}
    {γ : model.env Γ} {x : model.lab k} {y : model.lab l} {π : Pred}

/-- One promised predicate suffices, even on a single admitted argument.
The full typing calculus is allowed, including equations and changes of effect. -/
theorem size_preserved (d : Der specs (Grades.blind model) (.lab m L t M))
    (h : PUnit.unit ∈ M.at γ x) (p : (M.fx x).has π) (r : Returns (t.den γ x) y) :
    size l.erase y = size k.erase x := by
  exact (rigid d γ x π h p y r).2.2

/-- Each bounded set of data is finite, even at nested product and sum sorts. -/
theorem finite_size (A : sig.Ty) (n : ℕ) : {x : model.ty A | size A x ≤ n}.Finite := by
  induction A with
  | base b =>
    apply ((Finset.range (n+1)).finite_toSet.image Value.mk).subset
    exact fun x h => ⟨x.num, Finset.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩
  | unit | zero => exact Set.toFinite _
  | prod A B a b =>
    apply (a.prod b).subset
    exact fun x h => (max_le_iff (a := size A x.1) (b := size B x.2) (c := n)).mp h
  | sum A B a b =>
    apply ((a.image (Sum.inl (β := model.ty B))).union (b.image Sum.inr)).subset
    rintro (x|y) h
    · exact .inl ⟨x,h,rfl⟩
    · exact .inr ⟨y,h,rfl⟩

/-- In particular a total deterministic mediator has finite inverse
images on admitted inputs. This includes mediators with ghost code. -/
theorem finite_fiber {φ : Fx} (d : Der specs (Grades.blind model) (.lab m (L.set .one) t (M.set φ)))
    (p : φ.has π) (γ : model.env Γ) (y : model.lab l) :
    {x : model.lab k | PUnit.unit ∈ M.at γ x ∧ Returns (t.den γ x) y}.Finite := by
  apply (finite_size k.erase (size l.erase y)).subset
  rintro x ⟨h,r⟩
  have eq := size_preserved d (by rwa [LTyR.at_set]) (by rwa [LTyR.fx_set_apply]) r (π := π)
  exact eq.ge

theorem total_return {φ : Fx} (d : Der specs (Grades.blind model) (.lab .tot (L.set .one) t (M.set φ)))
    (hx : PUnit.unit ∈ M.at γ x) : ∃ y, Returns (t.den γ x) y := by
  have h := ((validLab_one_iff.mp (sound d)) γ x).1
  obtain ⟨nd, nb⟩ := h.2 _ hx .unit .unit trivial
  obtain ⟨_, y, _, r⟩ := Machine.exists_exit noInvent ((label_sup t γ).apply x)
    (h.1 _ hx .unit .unit trivial).1 nb nd
  exact ⟨y, _, r⟩


/-- Neither guard of direct simulation from the growing round to the
unit label can hold, for *any* total mediator whenever the source
contract admits 1. This result alone does not exclude indirect proofs. -/
theorem no_direct_simulation
    {B : LTyR model [] (.arr sort)} {C : LTyR model [] (.arr .unit)}
    {h : RTm model [] (.arr .unit) (.lab (.arr sort))} {φ ψ χ : Fx}
    (admitOne : PUnit.unit ∈ B.at .unit ⟨1⟩)
    (round : Der specs (Grades.blind model)
      (.lab m ((LTyR.prod .top B).set .one) (.lam (.app (.snd .stoup) next)) (B.set φ)))
    (med : Der specs (Grades.blind model) (.lab .tot (C.set .one) h (B.set χ))) :
    ¬ (χ.det ∨ (φ.det ∧ ψ.nb)) := by
  rintro (pd | ⟨pd, _⟩)
  · obtain ⟨y,r⟩ := total_return med admitOne
    have eq := size_preserved (π := .det) med (by rwa [LTyR.at_set])
      (by rwa [LTyR.fx_set_apply]) r
    exact Nat.zero_ne_one eq
  · have step : Returns ((RTm.lam (.app (.snd .stoup) next) :
        RTm model [] (.prod .top (.arr sort)) (.lab (.arr sort))).den .unit ⟨1⟩) (.inr ⟨2⟩) := by
      simp only [RTm.den, next, Model.val.eq_2, Model.val.eq_1, Model.var.eq_1]
      exact ⟨∅, .ret ..⟩
    have eq := size_preserved (π := .det) round (by rwa [LTyR.at_set])
      (by rwa [LTyR.fx_set_apply]) step
    change 2 = 1 at eq
    cases eq

end Silmaril.SSA.MorphismCompleteness.Counter.Proofs
