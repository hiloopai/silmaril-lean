module

public import Silmaril.Logic.Lem.ToHOL.Shared.Defs

/-! # Selected Lem obligations over a common primitive vocabulary -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Inputs
open Core
open Development (linked InstallPolicy Contract CoversInstances)
open Development.Target (permitted)
open Standard.VerifiedTargets (Imports reduce)
open ToHOL.Shared (Goal)

variable {t reg w fs} {F : Fragment} {ι : Type*}

/-- Choose actual obligations, including their lexical scopes. After
eliminating ordinary definitions, the complete typed sentences must be
images of the displayed matrices. Unselected jobs need no counterpart. -/
structure Selection (b : Elaboration.Build t reg w fs) (matrix : ι → Sentence F) where
  job : ι → Goal b
  slots : Hom F (Imports b.files.extension)
  residual : ∀ i, reduce b.files.extension (job i).val.sentence = (matrix i).map slots

variable {b : Elaboration.Build t reg w fs} {matrix : ι → Sentence F}

/-- Consequence between the original obligations, before inlining. -/
abbrev Selection.Entails (s : Selection b matrix) (P : InstallPolicy) (C : Contract w.frag)
    (ps : Set ι) (q : ι) : Prop :=
  (Development.plain.room (linked b P C)).Entails
    ((fun i => i.val.sentence) '' (s.job '' ps)) (s.job q).val.sentence

variable {u reg' v gs} {c : Elaboration.Build u reg' v gs}

/-- For transfer from left to right, each permitted right input needs
one permitted left input. Cover all premises backwards and the conclusion
forwards on those same two reducts. Carriers may differ. -/
def Joint (l : Selection b matrix) (P : InstallPolicy) (C : Contract w.frag)
    (r : Selection c matrix) (Q : InstallPolicy) (D : Contract v.frag) (ps : Set ι) (q : ι) : Prop :=
  ∀ J, permitted Q c.files.extension D J → ∃ I, permitted P b.files.extension C I ∧
    (∀ i ∈ ps, CoversInstances (matrix i) (J.reduct r.slots) (I.reduct l.slots)) ∧
    CoversInstances (matrix q) (I.reduct l.slots) (J.reduct r.slots)

end Silmaril.Logic.Lem.CrossTarget.Inputs
