module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.Claims
public import Silmaril.Logic.Lem.Shallow.Sized.History.Thms

/-! # Vary the final table of an interleaved length-polymorphic claim -/

public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History
open Elaboration (World Extension Sources)
open Numeric.Source.Meaning.Varying (pull payloads data)
open Silmaril.Inst (Institution Comorphism)

universe u v
variable {t : Surface.Target} {ss : Sources} (b : Linked t ss)
  {w : World} (q : Sized.Claim w) (f : Extension w b.world)
  {B : Institution.{u,v,0,0,1}} (c : Comorphism Core.institution B)
  (N : B.Mod (c.sig b.world.frag)) (M : @Core.Model (Numeric.Vector.types b.prepared.types) b.world.frag)

/-- Use the same suffix as the history compiler for both the target
sentences and the incoming model of the original source matrix. -/
theorem Goal.family_target_iff (reduct : c.mod _ N = ⟨_, M⟩)
    (ops : data w.frame (pull (w := w.frame) (b.operations f).types f.hom M))
    (vec : letI := Numeric.Vector.types b.prepared.types
      M.reduct ((b.operations f).vec.hom.comp f.hom) = Numeric.Vector.model b.prepared.types)
    (nums : ∀ ν, payloads w.frame (pull (w := w.frame) (b.operations f).types f.hom M)
      ν (unrestricted ν) q.body.checked.term) :
    (∀ s ∈ (Goal.family q f).sentences b, (B.I.obj _).Sat N (c.sen _ s)) ↔
      ∀ ν, q.matrixHolds (b.operations f).types ν (pull (w := w.frame) (b.operations f).types f.hom M) := by
  let _ := Numeric.Vector.types b.prepared.types
  simp only [Goal.sentences, Set.forall_mem_range]
  exact forall_congr' fun ν => q.matrixHolds_target_iff _ ν c _ f.hom N M reduct ops vec (nums ν)

end Silmaril.Logic.Lem.Shallow.Sized.History
