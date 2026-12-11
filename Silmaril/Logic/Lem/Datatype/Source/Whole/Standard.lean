module

public import Silmaril.Logic.Lem.Datatype.Source.Whole.Coverage
public import Silmaril.Logic.Lem.Standard.Thms

/-! # Inverting the actual Standard policy at a local datatype job -/

public section
namespace Silmaril.Logic.Lem.Datatype.Source.Whole
open Elaboration
variable {t : Surface.Target} (a : Standard.Prepared t) {s : Scope} {l ds pub}

/-- Scalar and machine-word opaque declarations have their own contracts. -/
theorem standard
    (localType : ∀ x c, ds = [x] → ¬ Library.Scalar.Declares s.path x c)
    (localWord : s.path = ["Machine_word"] → ∀ x, ds = [x] → Library.Word.opaque? (Standard.wordProfile a.size) x = none) :
    Owns a.groups a.rules (.install s ⟨l, .types ds⟩ pub) :=
  fun _ _ hr auth => a.datatypeDecl (rule hr auth) localType localWord

/-- In Standard, an inductive member rules out both
opaque singletons. Alias-only groups can use the local exclusions above. -/
@[expose] def hasInductive : Job → Bool
  | .install _ ⟨_, .types ds⟩ _ => !(Source.inductives ds).isEmpty
  | _ => false

theorem inductive_install (has : Source.inductives ds ≠ []) :
    Owns a.groups a.rules (.install s ⟨l, .types ds⟩ pub) :=
  standard a (by intro x c eq hk; cases hk; subst ds; exact has rfl)
    (by intro _ x eq; subst ds; unfold Library.Word.opaque?; split <;> first | rfl | exact (has rfl).elim)

theorem inductive_group {j : Job} (ok : hasInductive j) : Owns a.groups a.rules j := by
  unfold hasInductive at ok; split at ok <;> try contradiction
  exact inductive_install a (fun h => by simp [h] at ok)

open Reconstruction.Whole in
/-- Extend the existing reader on inductive groups, even on paths
where a different declaration could install dedicated opaque heads. -/
@[expose] def reader : Reader (Datatypes.alignment a.groups) (some a.rules) :=
  { Datatypes.reader a with
    install {_ s d p} hr i :=
      match d, i with
      | ⟨l, .types ds⟩, i =>
        if h : hasInductive (.install s ⟨l, .types ds⟩ p) then
          some ⟨Datatypes.certificate i.extension (inductive_group a h _ _ hr i.justified)⟩
        else (Datatypes.reader a).install hr i
      | _, i => (Datatypes.reader a).install hr i }

end Silmaril.Logic.Lem.Datatype.Source.Whole
