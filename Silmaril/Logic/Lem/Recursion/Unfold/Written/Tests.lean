module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Read
public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Targets
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Jobs
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Defs
import all Init.Data.Repr

/-! # The two original imports, actual unfoldr installation and a changed call -/

namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Core Library.Lists
open scoped Shallow
set_option maxRecDepth 40000

variable (isa : Bool) {other : Unfoldr.Outside} (v : Unfoldr.Supply other)

private theorem accepts : Unfoldr.accepts (scope isa) (.value (.recursive .all [binding])) := by
  cases isa <;> lem_rfl

private theorem cons : Unfoldr.ConsLaw (world isa).frame :=
  ((Unfoldr.checkCons (world isa) (by rw [(imports isa).2.files.extension.rules_eq]; rfl)).get
    (by cases isa <;> lem_rfl)).down

private theorem transport {w : Elaboration.World} {D : TypeModel} {c : w.frag.Const Spine.Cons.scheme}
    (he : w.types = D) (cl : ∀ σ, w.runtime _ c σ = List.cons) :
    ∀ σ, w.runtimeAt he _ c σ = List.cons := by cases he; exact cl

public theorem original : ∃ h : Header (world isa) (scope isa) binding, ∀ σ, runtime isa _ h.sym σ = List.cons := by
  obtain ⟨h, hc⟩ := header (w := world isa) (accepts isa) (cons isa)
  exact ⟨h, transport (imports isa).2.files.extension.types_eq hc⟩

public theorem read_project :
    Source.Written.Curried.observe (C := contract (target isa)) (K := law (target isa))
      (standardReader (Unfoldr.plan isa)) (Unfoldr.project isa v).development.files rfl =
        [([Unfoldr.key], true)] := by cases isa <;> lem_rfl

/-- Compare the actual linked assignment and the same original tree
on the domain and on a seed with an infinite run. -/
public theorem guarded_only (δ : TyEnv 2) (x : State δ) :
    ∃ h : Header (world isa) (scope isa) binding,
      let g := (Unfoldr.value isa v).apply
      Guarded h (variant isa).law (runtime isa) g ∧
        g δ (repeatState isa δ) x ≠ value h (variant isa).law (runtime isa) δ (g δ) (repeatState isa δ) x := by
  obtain ⟨h, hc⟩ := original isa
  exact ⟨h, linked isa h hc v, repeat_ne isa h hc δ _ x⟩

-- The opt-in cannot justify a dropped arm. Standard still refuses
-- even the complete declaration without this supplemental policy.
private def missing := lem_files% ["list_extra.lem" => "open import Maybe List
val unfoldr : forall 'a 'b. ('a -> maybe ('b * 'a)) -> 'a -> list 'b
let rec unfoldr f x = match f x with Just (y, x') -> y :: unfoldr f x' end"]

example : (Elaboration.linkFilesWith (Unfoldr.policy isa) (types isa) (Unfoldr.hooks isa v)
    (inputs.val.take 2 ++ missing.val)).isOk = false := by cases isa <;> lem_rfl

example : (Lem.Standard.linkSources (target isa) sources).isOk = false := by rw [rejected]; rfl

end Silmaril.Logic.Lem.Recursion.Unfold.Written
