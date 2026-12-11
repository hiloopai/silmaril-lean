module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.History
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Meaning.Varying.Consequence

/-! # Original all-length conclusions in the three development rooms -/

public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History
open Elaboration (World Extension Sources)
open Numeric.Source.Meaning.Varying (pull payloads data)
open Silmaril.Inst (Institution Comorphism)
universe u v
variable {t : Surface.Target} {ss : Sources} (b : Linked t ss)
  {w : World} (q : Sized.Claim w) (f : Extension w b.world)
  {B : Institution.{u,v,0,0,1}} (c : Comorphism Core.institution B)
  (C : Development.Contract b.world.frag) (ps : Set (Core.Sentence b.world.frag))

/-- Premises may include entire sets of other interleaved claims.
Only premise models require the basis at the conclusion's lexical cut.
Each of the three family comorphisms supplies model coverage. -/
theorem Goal.family_entails_iff
    (cover : C.admitted ⊆ Set.range (c.mod b.world.frag))
    (basis : ∀ N ∈ C.admitted, (∀ p ∈ ps, p.holds N) →
      letI := Numeric.Vector.types b.prepared.types
      ∃ M : Core.Model b.world.frag, N = ⟨_, M⟩ ∧
        data w.frame (pull (w := w.frame) (b.operations f).types f.hom M) ∧
        M.reduct ((b.operations f).vec.hom.comp f.hom) = Numeric.Vector.model b.prepared.types ∧
        ∀ ν, payloads w.frame (pull (w := w.frame) (b.operations f).types f.hom M)
          ν (unrestricted ν) q.body.checked.term) :
    (∀ s ∈ (Goal.family q f).sentences b, ((Development.Target.plain c).room ⟨b.world, C⟩).Entails
      (c.sen _ '' ps) (c.sen _ s)) ↔
    (∀ M : @Core.Model (Numeric.Vector.types b.prepared.types) b.world.frag,
      ⟨_, M⟩ ∈ C.admitted → (∀ p ∈ ps, p.holds ⟨_, M⟩) →
      ∀ ν, q.matrixHolds (b.operations f).types ν (pull (w := w.frame) (b.operations f).types f.hom M)) :=
  Proofs.family_entails_iff b q f c C ps cover basis

end Silmaril.Logic.Lem.Shallow.Sized.History
