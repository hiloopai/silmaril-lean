module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Equations
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Syntax
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Meaning
import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Domain

/-! # Which equations can hold for the original producer match? -/

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Core Library.Lists Library.Structural
open Elaboration (World Scope single Single)
variable {w : World} {s : Scope} {b : Source.Binding}

theorem header (h : Unfoldr.accepts s (.value (.recursive .all [b]))) (cl : Unfoldr.ConsLaw w.frame) :
    ∃ z : Header w s b, ∀ δ, w.runtime _ z.sym δ = List.cons :=
  Proofs.header h cl

variable (h : Header w s b) {I : TypeModel} {old : List TypeCtor}
  (m : (Maybe.group old).Realizes I) (M : Model w.frag) (cons : ∀ σ, M _ h.sym σ = List.cons)

include cons in
theorem value_eq (δ : TyEnv 2) (g : Val δ ty) (f : Val δ producer) (x : State δ) :
    value h m M δ g f x = (Unfoldr.next m δ f x).elim [] (fun q => q.1 :: g f q.2) :=
  Proofs.step_eq h m M δ cons g f x

include cons in
theorem guarded_iff (g : Unfoldr.Family I) : Guarded h m M g ↔ Unfoldr.Law m g := by
  refine forall_congr' fun δ => forall_congr' fun f => Iff.trans ?_ (Unfold.Proofs.guarded_iff _ (g δ f))
  exact forall_congr' fun x => imp_congr_right fun _ =>
    iff_of_eq (congrArg (Eq _) (value_eq h m M cons δ (g δ) f x))

include cons in
theorem completion (outside : Unfoldr.Outside) :
    Guarded h m M (Unfoldr.table outside old I) :=
  (guarded_iff h m M cons _).mpr (Unfoldr.supply_law m ⟨_, rfl⟩)

include cons in
/-- Adjoin the guarded function without changing the old interpretation. -/
theorem expansive (outside : Unfoldr.Outside) :
    ∃ N : Model (w.frag.sum (single Unfoldr.scheme)),
      N.reduct Hom.left = M ∧ Guarded h m M (N _ (.inr Single.fresh)) := by
  obtain ⟨N, red, valid⟩ := Unfoldr.expansive m M outside
  exact ⟨N, red, (guarded_iff h m M cons _).mpr valid⟩

include cons in
/-- Exactly the accessible inputs have the same answer in every
guarded completion. The type assignment supplies an item even at
singleton carriers, so two completions can differ at any other input. -/
theorem determined_iff (δ : TyEnv 2) (f : Val δ producer) (x : State δ) :
    Acc (Follows (Unfoldr.next m δ f)) x ↔
    ∀ g k, Guarded h m M g → Guarded h m M k → g δ f x = k δ f x := by
  simp only [guarded_iff h m M cons]
  exact Proofs.forced m δ f x

include cons in
/-- Every emission adds one item. Existence of a total equation
solution at this generator is equivalent to all its runs stopping. -/
theorem total_iff (δ : TyEnv 2) (f : Val δ producer) :
    WellFounded (Follows (Unfoldr.next m δ f)) ↔ ∃ g : Val δ ty, ∀ x, g f x = value h m M δ g f x :=
  ⟨fun wf => ⟨_, fun x => completion h m M cons (fun _ _ _ _ => []) δ f x (wf.apply x)⟩,
    fun ⟨g, hg⟩ => Unfold.Proofs.wf_of_eq _ (g f) fun x => (hg x).trans (value_eq h m M cons δ g f x)⟩

end Silmaril.Logic.Lem.Recursion.Unfold.Written
