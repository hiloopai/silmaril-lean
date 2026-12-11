module

public import Silmaril.Logic.Isabelle.Logics.LK.Defs

/-! # The native UFOL sentence fragment of unfolded LK -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK.UFOLImage

open Institution Institution.Examples
universe u

abbrev Sentence := UFOL.Sentence LK0.signature
abbrev truth : LK0.Model → Sentence → Prop := (UFOL.institution.obj LK0.signature).Sat

/-- The empty antecedent and one closed conclusion. -/
def encode (p : Sentence) := sentence (LK0.Native.judgment ⟨0, [], p⟩)

/-- Choose one structure for each realized set of true native sentences. -/
noncomputable def representative (x : Ground.Observations.{u} truth) :=
  expand.{u} x.down.property.choose

noncomputable abbrev fragment : CoIns.{0, 0, 0, u + 1, u + 1} :=
  Syntactic.oneSignature (Image.room ((rooms.{u} axioms).obj Ground.signature)
    (Set.range encode) (Set.range representative))

end Silmaril.Logic.Isabelle.Logics.LK.UFOLImage
