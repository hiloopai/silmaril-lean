module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Varying.History

public section
namespace Silmaril.Logic.Lem.Shallow.Sized.History.Proofs
open Elaboration (World Extension Sources)
open Numeric.Source.Meaning.Varying (pull payloads data)
open Silmaril.Inst (Institution Comorphism)
universe u v
variable {t : Surface.Target} {ss : Sources} (b : Linked t ss)
  {w : World} (q : Sized.Claim w) (f : Extension w b.world)
  {B : Institution.{u,v,0,0,1}} (c : Comorphism Core.institution B)
  (C : Development.Contract b.world.frag) (ps : Set (Core.Sentence b.world.frag))

theorem family_entails_iff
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
      ∀ ν, q.matrixHolds (b.operations f).types ν (pull (w := w.frame) (b.operations f).types f.hom M)) := by
  let _ := Numeric.Vector.types b.prepared.types
  let S : Development.Signature := ⟨b.world, C⟩
  have law (s : Core.Sentence b.world.frag) := Development.Target.entails_iff c S ps s cover
  simp only [Goal.sentences, Set.forall_mem_range]
  constructor
  · intro h M hm hp ν
    obtain ⟨N, eq, ops, vec, nums⟩ := basis _ hm hp
    have e : M = N := eq_of_heq (Core.Interpretation.mk.inj eq).2
    subst N
    exact (q.matrixHolds_ground_iff _ ν _ f.hom M ops vec (nums ν)).mp
      ((law _).mpr (h ν) ⟨_, hm⟩ hp)
  · intro h ν
    apply (law _).mp
    rintro ⟨N, hm⟩ hp
    obtain ⟨M, rfl, ops, vec, nums⟩ := basis N hm hp
    exact (q.matrixHolds_ground_iff _ ν _ f.hom M ops vec (nums ν)).mpr (h M hm hp ν)

end Silmaril.Logic.Lem.Shallow.Sized.History.Proofs
