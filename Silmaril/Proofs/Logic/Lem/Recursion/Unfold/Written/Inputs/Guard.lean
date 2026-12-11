module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Proofs
open Core Elaboration Development Library.Lists Library.Structural
open Reconstruction.Whole (Installation)
open Lem.Standard.Denotation.Whole (Meaning inputLaw ReferenceAt)
variable {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication} {t : Surface.Target}
  {e : Extension w v} {P : InstallPolicy}

theorem at_inputs (ref : ReferenceAt P Unfoldr.key)
    (x : Reconstruction.Whole.Installation (Contract t) e s d pub) (hx : Aligned t x)
    (opaqueKey : v.bodyAt Unfoldr.key = none) : inputLaw P (candidate t) x := by
  apply (Lem.Standard.Denotation.Whole.input_iff x).mpr
  intro C N hn
  refine ⟨hx, ?_⟩
  cases hx with
  | guarded h rule =>
    obtain ⟨_, _, _, free, _, prior, m, c, found, valid⟩ := rule
    obtain ⟨eq, he⟩ := Lem.Standard.Denotation.Whole.opaque_value ref e C free found opaqueKey N hn
    cases N with
    | mk D M =>
      cases eq
      have trace : Unfoldr.Law m (M _ c) := Eq.mpr (congrArg (Unfoldr.Law m) (eq_of_heq he)) valid
      exact ⟨prior, m, c, found, trace, fun _ z cons => (guarded_iff z m _ cons _).mpr trace⟩

end Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.Proofs
