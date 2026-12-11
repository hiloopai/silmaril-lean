module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Scope
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.RankedThms
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Curried.Rules

/-! # Contracts for the non-nominal recursive installers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core Reconstruction
open Elaboration (World Scope Extension Publication)
variable {w v : World} {s : Scope} {b : Source.Binding} {pub : Publication}
  {ps pre : List String} {a : Ty ps.length} {d : Dispatch w ps a}
  {T : @Model w.types (Spine.decl a)} {after : Elaboration.Frame}
  (h : Rule w s b pub after pre d T)

include h in
/-- The equation concerns exactly the symbol in the installed world,
including every type instance, regardless of the extension constructor. -/
theorem Rule.named : after.types = w.types ∧ ∃ c : after.frag.Const ⟨ps.length, a⟩,
    after.lookup (s.key (Source.name b)) = some ⟨_, c⟩ ∧ ∀ δ, HEq (after.runtime _ c δ) (T _ .fresh δ) :=
  Proofs.named h

include h in
theorem Rule.parameters (ok : readable w.frame after s b) : Nonempty (Parameters (ps := ps) b pre a) :=
  Proofs.parameters h ok

include h in
theorem Rule.valid (std : Standard w.frame) (checked : ∀ c ∈ d.premises s, c.Lowered (w := w)) :
    letI := w.types; d.Equations w.runtime T :=
  Proofs.valid h std checked

def all (t : Surface.Target) : Whole.Contract :=
  Whole.Contract.union (GroupContract t) (Whole.Contract.union (RankedBody.Contract t) (RowContract t))

def Matches (t : Surface.Target) {C : Whole.Contract} {f : Extension w v} {src : Surface.Decl}
    (x : Whole.Installation C f s src pub) : Prop :=
  Written.Aligned t x ∨ RankedBody.Aligned t x ∨ RowAligned t x

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
