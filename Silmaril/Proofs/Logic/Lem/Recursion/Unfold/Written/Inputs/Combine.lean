module

public import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Inputs.Guard
public import Silmaril.Proofs.Logic.Lem.Recursion.Unfold.Written.Inputs.Overlap

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Proofs
open Elaboration Development Library.Lists
open Lem.Standard.Denotation.Whole (inputLaw union_iff pinned_at)
variable {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication} {t : Surface.Target}
  {e : Extension w v}

theorem recovers (x : Reconstruction.Whole.Installation (contract t) e s d pub)
    (ok : inputLaw pinned (meaning t) x) : law t x := by
  have h := (union_iff x).mp ok
  rcases x.authorized with a | b
  · exact .inl ⟨_, rfl, Source.Written.Inputs.recovers _ (h.1 a)⟩
  · have atRuntime := (Lem.Standard.Denotation.Whole.input_iff _).mp (h.2 b) (fixed w) (Development.runtime v)
      ((runtime_admitted e (fixed w)).mpr ⟨rfl, fun _ ha => ha.elim⟩)
    exact .inr ⟨_, rfl, atRuntime.1⟩

theorem lift (x : Reconstruction.Whole.Installation (contract t) e s d pub) (ok : law t x)
    (standard : ∀ a : Reconstruction.Whole.Installation (Source.Written.Curried.all t) e s d pub,
      Source.Written.Curried.Matches t a → inputLaw pinned (Source.Written.Inputs.meaning t) a)
    (opaqueKey : Unfoldr.selected s d.val → v.bodyAt Unfoldr.key = none) :
    inputLaw pinned (meaning t) x := by
  apply (union_iff x).mpr
  rcases ok with ⟨a, rfl, h⟩ | ⟨b, rfl, h⟩
  · exact ⟨fun _ => standard a h, fun other => (disjoint a.authorized other).elim⟩
  · have selected : Unfoldr.selected s d.val := by
      cases h with
      | guarded z rule =>
        have hc := rule.2.1
        simp only [Unfoldr.accepts, Bool.and_eq_true] at hc
        exact hc.1.1.1.1
    exact ⟨fun other => (disjoint other b.authorized).elim,
      fun _ => at_inputs (pinned_at _) b h (opaqueKey selected)⟩

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Proofs
