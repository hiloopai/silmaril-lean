module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Examples.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.SolutionProofs
open Typed Concrete CategoryTheory Powerset
open Denotation.Examples (spin rules)
open scoped Elgot.Nondet

private theorem empty_frame (f : (layout spec Nat).Arrow [] []) :
    (layout spec Nat).frame [] f = f := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  change Stack spec [] at x
  rw [Data.eq_empty x]
  have hf := frame_append [] f Data.empty Data.empty
  have he : (fun z : Stack spec [] => Data.append z Data.empty) = id := by
    funext z
    exact (Data.eq_empty z).symm
  rw [he, id_map] at hf
  exact hf

theorem spin_solves (ρ : Assignment) : Solves (model id (countdown SetM)) spinBodies ρ := by
  funext n e ok
  change some ⟨[], []⟩ = some e at ok
  cases Option.some.inj ok
  change (layout spec Nat).frame [] (ρ n ⟨[], []⟩ rfl) ≫ 𝟙 _ = _
  rw [Category.comp_id, empty_frame]

theorem spin_least : names spin spinBodies (countdown SetM) = emptyNames := by
  apply Included.antisymm (names_below _ spin spinBodies
    (prefixed _ _ _ (spin_solves emptyNames)))
  intro n e ok x w y hy
  exact False.elim hy

theorem different : identityNames ≠ emptyNames := by
  intro he
  have hr : (Data.empty, 0) ∈ₘ
      ((identityNames true ⟨[], []⟩ rfl).of Data.empty : StateT Nat SetM (Stack spec [])).run 0 :=
    Elgot.Nondet.mem_pure _
  rw [he] at hr
  exact hr

theorem poll_required {ρ : Assignment}
    (hs : Included (expand (model rules.test (countdown SetM)) definitions ρ) ρ)
    {s : Shape Unit} (xs : Stack spec s) (w : Nat) :
    (xs.push true, 0) ∈ₘ
      (((model rules.test (countdown SetM)).code ρ (poll.frame s)).of xs :
        StateT Nat SetM (Stack spec (() :: s))).run w := by
  apply meaning_below _ rules definitions hs (poll.frame s)
  rw [meaning_frame rules definitions (realizes SetM)]
  have hf := frame_append s (meaning rules definitions (countdown SetM) poll) Data.empty xs
  change (xs.push true, 0) ∈ₘ
    (((layout spec Nat).frame s (meaning rules definitions (countdown SetM) poll)).of
      (Data.append Data.empty xs) : StateT Nat SetM (Stack spec (() :: s))).run w
  erw [hf, StateT.run_map]
  change (xs.push true, 0) ∈ₘ
    (fun y : Stack spec [()] × Nat => (Data.append y.1 xs, y.2)) <$>
      (run rules definitions (countdown SetM) poll Data.empty).run w
  rw [result, map_pure]
  exact Elgot.Nondet.mem_pure _

theorem poll_encodes : Realizes (SmallModel.encodeHandler pollHandler) pollPrefix := by
  apply SmallModel.realizes_iff.mpr
  intro p e ok s x tail w
  change e = ⟨[], [()]⟩ at ok
  subst e
  change Stack spec [] at x
  rw [Data.eq_empty x]
  change _ = observe (o := [()]) tail <$> SmallModel.decode (SmallModel.decode.symm
    ((fun flag => (Data.empty.push flag, w + 1)) <$> query w))
  rw [Equiv.apply_symm_apply, Functor.map_map]
  rfl

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.SolutionProofs
