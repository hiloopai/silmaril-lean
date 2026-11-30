module

public import Silmaril.Logic.ACL2.Structural.Defs
public import Silmaril.Logic.ACL2.Standard.Objects.CdrSize
import Silmaril.Proofs.Logic.ACL2.Structural.Calculus

@[expose] public section

namespace Silmaril.Logic.ACL2.Structural

open CategoryTheory Institution.Metatheory

variable {S T U : Signature} {n : Nat} {Γ Δ : Set (Sentence S)}
  {locals : List (Term S n)} {t : Term S n}

theorem objectLaws : Laws Standard.objectPrimitives :=
  Proofs.Logic.ACL2.Structural.objectLaws

theorem Laws.reduct (σ : S ⟶ T) (M : Model T) (h : Laws M.primitives) :
    Laws (M.reduct σ).primitives := h

theorem cdrSubstitution_eval (M : Model S) (env : Fin n → M.primitives.Value) (i : Fin n)
    (t : Term S n) : (t.subst (cdrSubstitution i)).eval M env =
      t.eval M (Function.update env i (M.primitives.cdr (env i))) :=
  Proofs.Logic.ACL2.Structural.cdrSubstitution_eval M env i t

theorem Proof.bind (h : Proof Γ locals t) (f : ∀ p ∈ Γ, Proof Δ [] p.term) :
    Proof Δ locals t := Proofs.Logic.ACL2.Structural.bind h f

theorem Proof.weaken (h : Proof Γ locals t) (sub : Γ ⊆ Δ) : Proof Δ locals t :=
  h.bind fun _ hp => .global (sub hp)

theorem Proof.map (σ : S ⟶ T) (h : Proof Γ locals t) :
    Proof (Sentence.map σ '' Γ) (locals.map (Term.map σ)) (t.map σ) :=
  Proofs.Logic.ACL2.Structural.map σ h

theorem Proof.sound (h : Proof Γ locals t) (M : Model S) (laws : Laws M.primitives)
    (hΓ : ∀ p ∈ Γ, p.Holds M) (env : Fin n → M.primitives.Value)
    (hLocals : ∀ p ∈ locals, p.eval M env ≠ M.primitives.nil) :
    t.eval M env ≠ M.primitives.nil :=
  Proofs.Logic.ACL2.Structural.sound h M laws hΓ env hLocals

theorem Proof.primitive (h : ACL2.Derives ∅ ⟨n, t⟩) : Proof Γ locals t :=
  .weak ∅ h fun _ => False.elim

theorem Derives.ofWeak {p : Sentence S} (h : ACL2.Derives Γ p) : Derives Γ p :=
  .weak Γ h fun _ hp => .global hp

theorem Derives.sound {p : Sentence S} (h : Derives Γ p) (M : Model S) (laws : Laws M.primitives)
    (hΓ : ∀ p ∈ Γ, p.Holds M) : p.Holds M :=
  fun env => Proof.sound h M laws hΓ env (by simp)

/-- Models of the structural profile form a full subcategory of the existing weak models. -/
def modelProperty (S : Signature) : ObjectProperty (Model S) := fun M => Laws M.primitives

def room (S : Signature) : Institution.Room.{0, 0, 1} :=
  ⟨Sentence S, Cat.of (modelProperty S).FullSubcategory, fun M p => p.Holds M.obj⟩

def corridor (σ : S ⟶ T) : room S ⟶ room T :=
  ⟨Sentence.map σ,
    (modelProperty S).lift ((modelProperty T).ι ⋙ Model.functor (Model.reduct σ))
      (fun M => M.property.reduct σ M.obj),
    fun M p => p.holds_map σ M.obj⟩

theorem corridor_id (S : Signature) : corridor (𝟙 S) = 𝟙 (room S) := by
  apply Institution.Room.hom_ext (funext Sentence.map_id)
  apply Institution.Theory.lift_ι_comp_eq_id
  apply Functor.ext (fun _ => rfl)

theorem corridor_comp (σ : S ⟶ T) (τ : T ⟶ U) :
    corridor (σ ≫ τ) = corridor σ ≫ corridor τ := by
  apply Institution.Room.hom_ext (funext (Sentence.map_comp σ τ))
  apply Institution.Theory.lift_ι_comp_eq_comp
  apply Functor.ext (fun _ => rfl)

def institution : Signature ⥤ Institution.Room.{0, 0, 1} where
  obj := room
  map := corridor
  map_id := corridor_id
  map_comp := corridor_comp

def toPresentation : ACL2.Presentation ⥤ Institution.Presentation institution where
  obj P := ⟨P.signature, P.equations⟩
  map f := ⟨f.signature, ACL2.Presentation.equations_map f⟩

def presentedInst : Institution.Inst.{0, 0, 0, 0, 1} :=
  ⟨ACL2.Presentation, toPresentation ⋙ Institution.Theory.ofPresentation institution ⋙
    Institution.Theory.institution institution⟩

def entailment : ACL2.Presentation ⥤ ER where
  obj P :=
    { Sen := Sentence P.signature
      Derives := Presentation.Derives P
      refl p := .global (Or.inr (Set.mem_singleton p))
      mono sub h := Proof.weaken h (Set.union_subset_union_right _ sub)
      trans cut h := Proof.bind h fun p hp => hp.elim
        (fun hd => .global (Or.inl hd)) (fun hp => hp.elim (fun hg => .global (Or.inr hg)) (cut p)) }
  map f := ⟨Sentence.map f.signature, fun h => (Proof.map f.signature h).weaken (by
    rintro _ ⟨p, hp, rfl⟩
    exact hp.elim (fun hd => Or.inl (ACL2.Presentation.equations_map f hd))
      (fun hg => Or.inr ⟨p, hg, rfl⟩))⟩
  map_id _ := ER.hom_ext (funext Sentence.map_id)
  map_comp f g := ER.hom_ext (funext (Sentence.map_comp f.signature g.signature))

/-- Syntactic π consequence for the opt-in structural profile. -/
def pi : Institution.PiCoIns.{0, 0, 0} := ⟨ACL2.Presentation, entailment⟩

def weakToStructural : Institution.Diagram.CoHom ACL2.pi pi where
  Φ := 𝟭 _
  ρ :=
    { app := fun P => ⟨id, fun {Γ p} h => by
        change Presentation.Derives P (id '' Γ) p
        rw (config := { transparency := .default }) [Set.image_id]
        exact Derives.ofWeak h⟩
      naturality := fun _ _ _ => ER.hom_ext rfl }

def piSound : Institution.Diagram.CoHom pi (Institution.semanticPi presentedInst) where
  Φ := 𝟭 _
  ρ :=
    { app := fun P => ⟨id, fun {_ _} h M hΓ =>
        Derives.sound h M.obj.obj M.obj.property fun p hp =>
          hp.elim (fun hd => M.property p ((room P.signature).subset_closure P.equations hd))
            (fun hg => hΓ p ⟨p, hg, rfl⟩)⟩
      naturality := fun _ _ _ => ER.hom_ext rfl }

variable {W V : ACL2.World}

theorem World.Checked.ofWeak (h : ACL2.World.Checked W) : Checked W :=
  fun p hp => Derives.ofWeak (h p hp)

theorem World.Checked.pi_derives (h : Checked W) {p : Sentence W.signature}
    (proof : Provable W p) : Presentation.Derives W.presentation ∅ p :=
  Proof.bind proof fun q hq => hq.elim (fun he => .global (Or.inl he))
    (fun ht => (h q ht).weaken Set.subset_union_left)

theorem World.Checked.models (h : Checked W) (M : Model W.signature) (laws : Laws M.primitives)
    (hM : W.presentation.Models M) : W.Models M :=
  fun p hp => hp.elim (hM p) fun ht => Derives.sound (h p ht) M laws hM

theorem Book.checked (b : Book W V) (hW : World.Checked W) : World.Checked V :=
  Proofs.Logic.ACL2.Structural.bookChecked b hW

end Silmaril.Logic.ACL2.Structural
