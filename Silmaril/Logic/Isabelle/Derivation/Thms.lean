module

public import Silmaril.Logic.Isabelle.Derivation.Defs
import Silmaril.Proofs.Logic.Isabelle.Derivation.Trees

@[expose] public section

/-! # Composition of proof substitutions and the witness functor -/

namespace Silmaril.Logic.Isabelle.Derivation

open CategoryTheory HOLLight Institution Isabelle.Pure Consequence
open Institution.Metatheory (HolSig)

namespace Proof

variable {S T U : HolSig} {E P : Set (Sentence S)} {F Q : Set (Sentence T)}
    {G R : Set (Sentence U)} {Γ : List Ty} {H : List Formula} {p : Formula}

theorem derives (d : Proof E P Γ H p) : Derives (E ∪ P) Γ H p :=
  Proofs.Logic.Isabelle.Derivation.derives d

theorem nonempty_iff : Nonempty (Proof E P Γ H p) ↔ Derives (E ∪ P) Γ H p :=
  ⟨fun ⟨d⟩ => d.derives, Proofs.Logic.Isabelle.Derivation.nonempty⟩

@[simp] theorem bind_id (d : Proof E P Γ H p) :
    d.bind (le_refl S) extra premise = d := by
  induction d <;> simp [bind, *]

/-- Composition is equality of trees, including the subtrees substituted at global leaves. -/
theorem bind_bind (d : Proof E P Γ H p) (h : S ≤ T) (k : T ≤ U)
    (e : ∀ φ ∈ E, Proof F Q [] [] φ.val) (b : ∀ φ ∈ P, Proof F Q [] [] φ.val)
    (f : ∀ φ ∈ F, Proof G R [] [] φ.val) (c : ∀ φ ∈ Q, Proof G R [] [] φ.val) :
    (d.bind h e b).bind k f c =
      d.bind (h.trans k) (fun φ hx => (e φ hx).bind k f c) (fun φ hx => (b φ hx).bind k f c) := by
  induction d <;> simp [bind, *]

/-- Use a premise-free proof under any set of additional premises. -/
def withPremises (d : Proof E ∅ Γ H p) (P : Set (Sentence S)) : Proof E P Γ H p :=
  d.bind (le_refl S) extra (fun φ h => .premise φ (False.elim h))

theorem bind_withPremises {F : Set (Sentence S)} (d : Proof E ∅ Γ H p)
    (e : ∀ φ ∈ E, Proof F ∅ [] [] φ.val) (P : Set (Sentence S)) :
    (d.bind (le_refl S) e premise).withPremises P =
      (d.withPremises P).bind (le_refl S) (fun φ h => (e φ h).withPremises P) premise := by
  unfold withPremises
  rw [bind_bind, bind_bind]
  rfl

end Proof

variable {A B C : Axioms}

theorem erase_proofs (A : Axioms) : (proofs A).erase = judgments A :=
  funext fun _ => funext fun _ => propext Proof.nonempty_iff

theorem map_judgments (t : WTranslation (proofs A) (proofs B)) :
    judgments A ≤ System.pullback t.ax t.c (judgments B) := by
  rw [← erase_proofs, ← erase_proofs]
  exact t.erase.sound

/-- The empty local context recovers the derivability of the existing logic. -/
theorem judgments_global (A : Axioms) (S : HolSig) (P : Set (Sentence S)) (φ : Sentence S) :
    judgments A (.global S P) φ.val ↔ (logic.{0} A).Derives S P φ := Iff.rfl

/-- A closed proof in the target for every source axiom instance. -/
def Replacement (A B : Axioms) :=
  ∀ S (φ : Sentence S), φ ∈ A.obj S → Proof (B.obj S) ∅ [] [] φ.val

def Replacement.translation (r : Replacement A B) : system A ⟶ system B :=
  ⟨id, id, fun x _ d => Proof.bind (le_refl x.sig)
    (fun φ hx => (r x.sig φ hx).withPremises x.premises) Proof.premise d⟩

def Replacement.ofLE (h : A ≤ B) : Replacement A B :=
  fun S φ hx => .extra φ (h S hx)

/-- Substitute the second assignment into the first one. -/
def Replacement.comp (r : Replacement A B) (s : Replacement B C) : Replacement A C :=
  fun S φ h => (r S φ h).bind (le_refl S) (s S) Proof.premise

theorem Replacement.map_comp (r : Replacement A B) (s : Replacement B C)
    (x : Context) (p : Formula) (d : proofs A x p) :
    (r.comp s).translation.map x p d = s.translation.map x p (r.translation.map x p d) := by
  dsimp only [Replacement.translation, id_eq]; erw [Proof.bind_bind]
  congr 1
  exact funext fun φ => funext fun h => Proof.bind_withPremises (r x.sig φ h) (s x.sig) x.premises

theorem Replacement.translation_comp (r : Replacement A B) (s : Replacement B C) :
    (r.comp s).translation = r.translation ≫ s.translation :=
  congrArg (WTranslation.mk id id)
    (funext fun x => funext fun p => funext fun d => r.map_comp s x p d)

/-- Raw inclusion keeps both kinds of leaf and every rule. -/
def proofFamily : Axioms ⥤ WSys where
  obj := system
  map f := (Replacement.ofLE f.le).translation
  map_id A := by
    apply congrArg (WTranslation.mk id id)
    exact funext fun _ => funext fun _ => funext fun d => Proof.bind_id d
  map_comp f g := (Replacement.ofLE f.le).translation_comp (Replacement.ofLE g.le)

end Silmaril.Logic.Isabelle.Derivation
