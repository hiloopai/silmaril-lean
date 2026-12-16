module

public import Silmaril.Calculi.CompiledInstitution.Natural
public import Silmaril.SSA.CalculusInstitution.ModelTransport

/-! Isomorphisms on exact syntax images. Source equality here is
equality of denotations in one interpretation at a time. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Backend

open CategoryTheory Logic.Institution CalculusInstitution
open _root_.SSA (Sig Eff Tm)
open Calculi.SSABridge Relational

universe u
variable (b : Backend) {S T : Sig} {ε : Eff} {j : Index S}

/-- Also excludes wrong labels and malformed outputs. -/
theorem exits_emit (M : Model.{u} S) (a : Tm S ε j.1 j.2)
    (d : M.interp.ctx j.1) (l : Nat) (v : Isotope.Value (Atom M.interp)) :
    b.exits M (b.emit a) d l v ↔
      l = 0 ∧ ∃ y, y ∈ M.interp.interp a d ∧ pack M.interp j.2 y = v := by
  cases b
  · exact and_congr Iff.rfl (eval_iff M.interp a d v)
  · exact region_iff M.interp a d v l

theorem test_compile (M : Model.{u} S) (e : Source ε S) :
    b.test M (b.compile e) ↔ holds M e := by
  unfold test compile holds
  rw [interp_eq_iff]
  simp only [exits_emit, region_iff]

/-- Compare directly with the linked Freyd institution after inlining
the signature map into both source terms. -/
theorem linked_iff (M : Model.{u} S) (p : Sentence (direct ε) S) :
    b.test M (b.compile (Freyd.inlineIter p)) ↔
      (((Freyd.iter ε).withIsos background).room S).Sat M p :=
  (b.test_compile M _).trans (holds_map p.link M p.equation)

/-- The original proof calculus gives sufficient evidence for an
equation in every model of this comparison. -/
theorem sound (M : Model.{u} S) (e : Source .imp S) (h : _root_.SSA.Eqv e.lhs e.rhs) :
    b.test M (b.compile e) :=
  (b.test_compile M e).mpr (M.interp.sound h)

/-- Category of models and reducts are the same on both sides.
The target test uses native evaluation. -/
def target (ε : Eff) : ClassicInstitution Sig :=
  Image.target (source.{u} ε) (b.compilation ε) (fun _ => b.test)
    (fun _ => b.test_compile) (b.compile_onto ε)

/-- Source equations modulo equality of the two compiled spellings
at the same judgment. Truth uses the source interpretation. -/
def quotient (ε : Eff) : ClassicInstitution Sig :=
  Image.quotient (source.{u} ε) (b.compilation ε) (fun _ => b.test) (fun _ => b.test_compile)

noncomputable def iso (ε : Eff) :
    (b.quotient.{u} ε).toRoomFunctor ≅ (b.target.{u} ε).toRoomFunctor :=
  Image.iso (source ε) (b.compilation ε) (fun _ => b.test)
    (fun _ => b.test_compile) (b.compile_onto ε)

/-- The isomorphism includes natural inverses and both identity laws in coINS. -/
noncomputable def institutions (ε : Eff) :
    (show CoIns from ⟨_, (b.quotient.{u} ε).toRoomFunctor⟩) ≅
    (show CoIns from ⟨_, (b.target.{u} ε).toRoomFunctor⟩) :=
  IndexedProducts.coInsIso (b.iso ε)

/-- From the original syntax there is a surjective comorphism. -/
def raw (ε : Eff) :
    Inst.CoHom ⟨_, (source.{u} ε).toRoomFunctor⟩ ⟨_, (b.target.{u} ε).toRoomFunctor⟩ :=
  ⟨𝟭 Sig, { app := fun _ => ⟨b.compile, 𝟭 _, b.test_compile⟩
            naturality := fun _ _ f => Room.hom_ext (funext (b.natural f)) rfl }⟩

theorem satisfaction (f : SigMap S T) (M : Model.{u} T) (e : b.Target ε S) :
    b.test M (b.map f e) ↔ b.test (M.restrict f) e :=
  (b.target ε).satisfaction f M e

/-- Truth is invariant along model arrows as well as reducts. -/
theorem test_modelIso {M N : Model.{u} S} (h : Freyd.ModelIso M N) (e : b.Target ε S) :
    b.test N e ↔ b.test M e := by
  obtain ⟨p, rfl⟩ := b.compile_onto ε S e
  rw [b.test_compile, b.test_compile]
  exact h.direct_iff p.lhs p.rhs

theorem entails_iff (premises : Set (Source ε S)) (e : Source ε S) :
    ((source.{u} ε).room S).Entails premises e ↔
      ((b.target.{u} ε).room S).Entails (b.compile '' premises) (b.compile e) := by
  change (∀ M : Model S, (∀ p ∈ premises, holds M p) → holds M e) ↔
    (∀ M : Model S, (∀ p ∈ b.compile '' premises, b.test M p) → b.test M (b.compile e))
  simp only [Set.forall_mem_image, test_compile]

end Silmaril.SSA.CompiledInstitution.Backend
