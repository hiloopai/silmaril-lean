module

public import Silmaril.SSA.AssertionIdeas.State.Defs

/-! # The original powerset interpretation satisfies the abstract guard rules -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.State

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.State
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB
open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA _root_.SSA.Distributive

universe u w
variable {H S D A B : Type u} (view : S → H) {p : Set (D × H)} {f g : D → Beh S A}

theorem act_eq : act view p f = act view p g ↔ ∀ d s, (d, view s) ∈ p → f d s = g d s := by
  exact ⟨fun h d => guard_iff.mp (congrFun h d), fun h => funext fun d => guard_iff.mpr (h d)⟩

theorem act_bind (p : Set (D × H)) (f : D → Beh S A) (g : D × A → Beh S B) :
    (model S).bind (act view p f) g = act view p ((model S).bind f g) := by
  funext d s
  change seq (act view p f d) (fun a => g (d, a)) s =
    Ghost.guard {s | (d, view s) ∈ p} (seq (f d) fun a => g (d, a)) s
  by_cases hp : (d, view s) ∈ p <;> simp [act, Ghost.guard, seq, hp]

private theorem filter_loop (c : A → Beh S (B ⊕ A)) (I : A → Set S)
    (closed : ∀ a, Set.EqOn (c a) (restrictExits (Sum.elim (fun _ => Set.univ) I) (c a)) (I a))
    (a : A) :
    Set.EqOn (dagger c a) (dagger (fun x => Ghost.guard (I x) (c x)) a) (I a) := by
  let c' := fun x => Ghost.guard (I x) (c x)
  have stage (n : Nat) (a : A) : Set.EqOn (approx c n a) (approx c' n a) (I a) := by
    induction n generalizing a with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro s hs
      have e : c' a s = c a s := ite_eq_left hs
      simp only [approx, seq, e]
      by_cases fault : c a s = ⊤
      · simp [fault]
      have typed : {s} ⊆ raw (c a) (Sum.elim (fun _ => Set.univ) I) := by
        apply typing_iff_guard.mpr
        refine ⟨by rintro _ rfl; exact fault, guard_iff.mpr ?_⟩
        rintro _ rfl
        exact closed a hs
      apply seq_congr_at (typed rfl)
      rintro (b | a')
      · exact fun _ _ => rfl
      · exact ih a'
  exact fun _ m => iSup_congr (fun n => stage n a m)

/-- An invariant guard can be inserted even when the body may fault.
Only preservation by defined back edges is needed. -/
theorem invariant (p : Set ((D × A) × H)) (f : D × A → Beh S (B ⊕ A))
    (h : act view p f = act view p ((model S).bind f ((model S).case
      ((model S).pure (snd (D ⊗ A) B ≫ inl B A))
      (act view ((tests H).pull (fst D A ▷ A) p) ((model S).pure (snd (D ⊗ A) A ≫ inr B A)))))) :
    act view p ((model S).iter f) = act view p ((model S).iter (act view p f)) := by
  apply (act_eq view).mpr
  rintro ⟨d, a⟩ s hs
  let I : A → Set S := fun x => {s | ((d, x), view s) ∈ p}
  let c : A → Beh S (B ⊕ A) := fun x => f (d, x)
  have closed (x : A) : Set.EqOn (c x) (restrictExits (Sum.elim (fun _ => Set.univ) I) (c x)) (I x) := by
    intro t ht
    refine ((act_eq view).mp h (d, x) t ht).trans ?_
    let k := (model S).case ((model S).pure (snd (D ⊗ A) B ≫ inl B A))
      (act view ((tests H).pull (fst D A ▷ A) p) ((model S).pure (snd (D ⊗ A) A ≫ inr B A)))
    change seq (c x) (fun z => k ((d, x), z)) t = seq (c x) _ t
    apply congrArg (fun k => seq (c x) k t)
    funext z
    cases z with
    | inl b => exact funext fun r => (ite_eq_left (Set.mem_univ r)).symm
    | inr y => rfl
  change (contMonad S).iter f (d, a) s = (contMonad S).iter (act view p f) (d, a) s
  rw [iter_eq_dagger, iter_eq_dagger]
  exact filter_loop c I closed a hs

end Silmaril.Proofs.SSA.AssertionIdeas.State
