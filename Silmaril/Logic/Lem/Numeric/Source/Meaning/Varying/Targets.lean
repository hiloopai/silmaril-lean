module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Bindings
public import Silmaril.Logic.Lem.Numeric.Shallow.Equations
public import Silmaril.Logic.Lem.Development.Targets.Equations.Instances

/-! # One target model for the incoming frame and the published numeric family -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
open Core (TypeModel Fragment Hom Model)
open Elaboration (Frame Scope)
open Development.Target (EquationCompiler)
open Silmaril.Inst (Comorphism Institution)

variable {T D : TypeModel} {w v : Frame} {G : Fragment}

/-- Pull values back to the vocabulary of the occurrence, including
the original symbols of a family at every assignment. -/
def pull (hd : w.types = D) (f : Hom w.frag G) (M : @Model D G) : Incoming w :=
  Eq.ndrec (motive := fun A => @Model A w.frag) (@Model.reduct D _ _ f M) hd.symm

theorem at_pull (hd : w.types = D) (f : Hom w.frag G) (M : @Model D G) :
    atModel hd (pull hd f M) = @Model.reduct D _ _ f M := by
  cases hd; rfl

theorem pull_data (hd : w.types = D) (f : Hom w.frag G) (M : @Model D G) :
    data w (pull hd f M) ↔ @Model.reduct D _ _ (w.data.comp f) M = @Core.Data.model D := by
  cases hd; rfl

universe u z
variable {B : Institution.{u,z,0,0,1}} {c : Comorphism Core.institution B}
    {sig : Signature} {key : Elaboration.Key}

/-- Additional obligations for a numeric installation. Both sides
enter the final vocabulary before equation compilation. -/
def equation (E : EquationCompiler c) (out : Whole.Export T v key sig) (term : sig.scheme.Body w.frag)
    (V : Hom Vector.fragment w.frag) (before : Hom w.frag G) (after : Hom v.frag G)
    (ν : Assignment sig.params.sizes.length) (ok : Satisfies sig.scheme.ranges ν) : B.Sen (c.sig G) :=
  E.emit (Indreln.Binders.global (after _ (out.hom _ (.mk ν ok))))
    ((term.lower w.data V ν ok).map before)

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying
