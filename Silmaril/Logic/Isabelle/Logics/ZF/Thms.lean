module

public import Silmaril.Logic.Isabelle.Logics.ZF.Native.Thms

/-! # Isabelle/ZF as an extension of FOL -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

universe u v

/-- Ground instances of the object rules over the shared sequent coding. -/
def axioms : Isabelle.Axioms := Ground.axioms system FOL.code

abbrev inst := Isabelle.family.{u}.obj axioms

abbrev fromNative := Ground.fromNative.{u} system FOL.code

noncomputable abbrev fragmentIso := Ground.fragmentIso.{u} system FOL.code

theorem modelExpansive : fromNative.{u}.ModelExpansive := Ground.modelExpansive system FOL.code

theorem axioms_ne_bot : axioms ≠ ⊥ :=
  Ground.rules_ne_bot FOL.sentence (D := system) (Step.infinity (k := 0) (Γ := []))

theorem derives_iff (Γ : List FOL.Seq) (j : FOL.Seq) :
    system.derives Γ j ↔ (Isabelle.logic.{0} axioms).Derives Ground.signature
      (FOL.sentence '' {p | p ∈ Γ}) (FOL.sentence j) :=
  Ground.derives_iff system FOL.code Γ j

theorem fol_le_axioms : FOL.axioms ≤ axioms :=
  Ground.axioms_le ofFOL (fun _ => rfl)

open CategoryTheory in
def inclusion : FOL.inst.{u} ⟶ inst.{u} := Isabelle.family.map (homOfLE fol_le_axioms)

theorem nativeLocallySound : system.LocallySound nativeValid.{v} :=
  fun N => locallySound (algebra (N.zf 4))

/-- The observational institution of native models and its Pure image. -/
noncomputable abbrev setTheoryIso := Ground.concreteIso.{u} FOL.code nativeLocallySound.{v}

noncomputable abbrev expand (N : NativeModel) :=
  Ground.expand.{u} system FOL.code (Ground.theoryOf nativeLocallySound N)

open SetTheory.Inductive (Formula) in
/-- An iff for arbitrary local contexts and assignments in the original membership model. -/
theorem sat_expand (N : NativeModel.{v}) {k} (Γ : List (Formula k)) (p : Formula k) :
    ((Isabelle.rooms.{u} axioms).obj Ground.signature).Sat (expand N)
      (FOL.sentence (judgment Γ p)) ↔
    ∀ η : Fin k → N.carrier, (∀ q ∈ Γ, q.eval η) → p.eval η :=
  (Ground.concrete_iff FOL.code nativeLocallySound N _).trans (nativeValid_iff N Γ p)

theorem sat_of_setTheory (N : NativeModel.{v}) {k Γ p}
    (d : SetTheory.Inductive.ZF.Derivation (n := k) Γ p) :
    ((Isabelle.rooms.{u} axioms).obj Ground.signature).Sat (expand N)
      (FOL.sentence (judgment Γ p)) :=
  (sat_expand N Γ p).2 (SetTheory.Inductive.ZF.sound N.zf d)

theorem sound {Γ j} (d : system.derives Γ j) (N : NativeModel) (h : ∀ p ∈ Γ, nativeValid N p) :
    nativeValid N j :=
  Consequence.DerivationSystem.derives_soundFor nativeLocallySound _ _ d N h

end Silmaril.Logic.Isabelle.Logics.ZF
