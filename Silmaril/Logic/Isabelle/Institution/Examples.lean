module

public import Silmaril.Logic.Isabelle.Institution.Thms
public import Silmaril.Logic.HOLLight.Consistency

@[expose] public section

/-! # Deduction, model separation and composition in the Isabelle family -/

namespace Silmaril.Logic.Isabelle.Examples

open CategoryTheory HOLLight Institution
open Institution.Metatheory (HolSig)

universe u

variable {S : HolSig} {A : Ty}

/-- The new variable is bound at index zero. -/
theorem allRefl (hA : A.WellFormed S.sig.tyOps) :
    Pure.Derives (S := S) ∅ [] [] (.all A (.eq A (.bvar 0) (.bvar 0))) :=
  .allI hA (by simp) (.refl (.bvar rfl hA))

theorem specializeRefl {t : Tm} (ht : HasType S.sig [] t A) :
    Pure.Derives (S := S) ∅ [] [] (.eq A t t) :=
  Pure.Derives.allE ht (allRefl ht.wf)

/-- Substitution under the inner binder keeps the inserted index free of that binder. -/
example : (Pure.Formula.all .bool (.eq .bool (.bvar 1) (.bvar 0))).instantiate (.bvar 2) =
    .all .bool (.eq .bool (.bvar 3) (.bvar 0)) := rfl

/-- Discharge a local assumption with Pure implication, then use the object rule `impI`. -/
theorem objectIdentity {p : Tm} (hp : HasType S.sig [] p .bool) :
    Pure.Derives (HOL.axioms.obj S) [] [] (.trueprop (Tm.imp p p)) :=
  .impE (.extra ⟨.imp (.imp (.trueprop p) (.trueprop p)) (.trueprop (Tm.imp p p)),
      ⟨hp, hp⟩, hp.imp hp⟩ (HOL.Rule.impI p p))
    (.impI hp (.hyp hp (.head _)))

/-- Local substitution via the HOL reflection rule and Pure equality elimination. -/
theorem boolSubst {p q : Tm} (hp : HasType S.sig [] p .bool) (hq : HasType S.sig [] q .bool) :
    Pure.Derives (HOL.axioms.obj S) [] [.trueprop (Tm.equal .bool p q), .trueprop p]
      (.trueprop q) :=
  let r : Pure.Sentence S := ⟨.imp (.trueprop (Tm.equal .bool p q)) (.eq .bool p q),
    HasType.equal trivial hp hq, hp, hq⟩
  .substEq (p := .trueprop (.bvar 0)) (HasType.bvar rfl trivial)
    (.impE (.reuse (.extra r (HOL.Rule.eqReflection .bool p q)))
      (.hyp (HasType.equal trivial hp hq) (.head _))) (.hyp hp (.tail _ (.head _)))

def initial : HolSig := ⟨initialSignature⟩

def truth : Pure.Sentence initial := ⟨.trueprop Tm.truth, HasType.truth⟩
def falsity : Pure.Sentence initial := ⟨.trueprop Tm.falsity, HasType.falsity⟩

/-- A concrete strict increase in what is derivable, without collapsing the logic. -/
theorem hol_derives_truth : (logic.{u} HOL.axioms).Derives initial ∅ truth :=
  Pure.Derives.extra truth (.inl (HOL.Rule.refl _ _))

def rejecting : Pure.Model.{0} initial := ⟨Model.standard, fun _ => False⟩

theorem rejects_truth : ¬ Pure.Valid rejecting truth := by
  let ρ : TypeValuation.{0} := fun _ => Carrier.unit
  let ν : FreeEnv rejecting.object ρ := fun _ B => Classical.choice (B.denote _ ρ).property
  exact fun h => (h ρ ν (fun _ => True)).choose_spec.2

theorem pure_not_derives_truth : ¬ (logic.{0} ⊥).Derives initial ∅ truth := by
  intro d
  let M := AxiomFamily.model Pure.inst ⊥ initial (Discrete.mk rejecting) (fun _ h => h.elim)
  exact rejects_truth (logic_sound ⊥ initial ∅ truth d M (fun _ h => h.elim))

def standard : ((rooms.{u} HOL.axioms).obj initial).Mod :=
  HOL.model (S := initial) Model.standard

theorem hol_not_derives_falsity : ¬ (logic.{u} HOL.axioms).Derives initial ∅ falsity := by
  intro d
  have h := logic_sound HOL.axioms initial ∅ falsity d standard.{u} (fun _ hx => hx.elim)
  exact standard_not_valid_falsity (fun ρ ν => h ρ ν (fun _ => True))

/-- Factor the canonical comorphism through the extension by a single closed sentence. -/
def truthOnly : Axioms := instances fun p => p = truth.val

theorem truthOnly_le : truthOnly ≤ HOL.axioms := by
  rintro _ ⟨_, _⟩ rfl
  exact HOL.Rule.refl _ _

example : family.{u}.map (homOfLE (bot_le : ⊥ ≤ truthOnly)) ≫
    family.map (homOfLE truthOnly_le) = HOL.fromPure :=
  (family.map_comp _ _).symm

end Silmaril.Logic.Isabelle.Examples
