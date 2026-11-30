module

public import Silmaril.Logic.Milawa.ACL2.Defs
import Silmaril.Proofs.Logic.Milawa.ACL2.Transport
import Silmaril.Proofs.Logic.Milawa.ACL2.Translation

@[expose] public section

namespace Silmaril.Milawa.ACL2Bridge

open CategoryTheory Silmaril.Logic Institution
open ACL2 (Signature Model Presentation)

variable {S : Signature} {scope : Scope} {M : Model S} {interpret : Interpretation}
variable {n : Nat} {P Q : Presentation}

/-- The core quotation constructors denote the corresponding objects in any ACL2 model. -/
theorem Quotation.eval_translate (q : Quotation) (env : Fin n → M.primitives.Value) :
    q.translate.eval M env = q.denote M.primitives :=
  Proofs.quote_eval M env q

theorem ScopedFormula.sentence_map (σ : P ⟶ Q) (p : ScopedFormula P.signature n) :
    (p.map σ.signature).sentence = p.sentence.map σ.signature :=
  congrArg (ACL2.Sentence.mk n) (Proofs.formula_map σ.signature p)

theorem ScopedFormula.sentence_holds (p : ScopedFormula S n) :
    p.sentence.Holds M ↔ ∀ env, p.holds M env :=
  forall_congr' fun env => Proofs.formula_eval M env p

/-- The formula encoding takes exactly the two Boolean values of the target model. -/
theorem ScopedFormula.eval_boolean (p : ScopedFormula S n) (env : Fin n → M.primitives.Value) :
    p.translate.eval M env = M.primitives.truth ∨ p.translate.eval M env = M.primitives.nil :=
  Proofs.formula_boolean M env p

/-- A successful check is stable under a presentation inclusion, with the same translated
sentence after reindexing. The larger presentation may admit additional source formulas. -/
theorem check_map (σ : P ⟶ Q) {source : Formula}
    {target : ScopedFormula P.signature scope.names.length}
    (h : checkFormula P.signature scope source = some target) :
    checkFormula Q.signature scope source = some (target.map σ.signature) :=
  Proofs.check_formula_map σ.signature source h

/-- At an embedded valuation the checked sentence is true exactly when the Milawa formula is. -/
theorem check_eval (c : Correspondence M interpret) (valuation : Valuation) {source : Formula}
    {target : ScopedFormula S scope.names.length} (h : checkFormula S scope source = some target) :
    target.translate.eval M (fun i => c.embed (valuation scope.names[i])) ≠ M.primitives.nil ↔
      source.holds interpret valuation :=
  Proofs.check_eval c h

/-- Coverage of all assignments upgrades the pointwise theorem to ACL2 sentence satisfaction. -/
theorem check_valid (c : Correspondence M interpret) (onto : Function.Surjective c.embed)
    {source : Formula} {target : ScopedFormula S scope.names.length}
    (h : checkFormula S scope source = some target) :
    target.sentence.Holds M ↔ source.Valid interpret :=
  Proofs.check_valid c onto h

/-- The appeal checker supplies validity; the bridge transports it to every embedded assignment. -/
theorem accepted_eval (c : Correspondence M interpret) {ctx : Context} {appeal : Appeal}
    (valid : ctx.Valid interpret) (accepted : appeal.check ctx = true) (valuation : Valuation)
    {target : ScopedFormula S scope.names.length}
    (translated : checkFormula S scope appeal.conclusion = some target) :
    target.translate.eval M (fun i => c.embed (valuation scope.names[i])) ≠ M.primitives.nil :=
  (check_eval c valuation translated).mpr (appeal.check_sound valid accepted valuation)

/-- A checked conclusion is satisfied by a corresponding ACL2 model when the Milawa context is valid. -/
theorem accepted_holds (c : Correspondence M interpret) (onto : Function.Surjective c.embed)
    {ctx : Context} {appeal : Appeal} (valid : ctx.Valid interpret) (accepted : appeal.check ctx = true)
    {target : ScopedFormula S scope.names.length}
    (translated : checkFormula S scope appeal.conclusion = some target) :
    target.sentence.Holds M :=
  (check_valid c onto translated).mpr (appeal.check_sound valid accepted)

/-- Alternatively discharge context validity by satisfying checked translations of its premises.
This gives semantic consequence in every model with the stated correspondence and coverage. -/
theorem accepted_of_premises (c : Correspondence M interpret) (onto : Function.Surjective c.embed)
    {ctx : Context} {appeal : Appeal} (accepted : appeal.check ctx = true)
    (premises : ∀ source ∈ ctx.axioms ++ ctx.theorems,
      ∃ target, checkFormula S scope source = some target ∧ target.sentence.Holds M)
    {target : ScopedFormula S scope.names.length}
    (translated : checkFormula S scope appeal.conclusion = some target) :
    target.sentence.Holds M :=
  accepted_holds c onto (Proofs.context_valid c premises) accepted translated

/-- Checked axiom and theorem leaves derive from their translated ACL2 hypotheses. -/
theorem accepted_leaf_derives {ctx : Context} {method : Method} {source : Formula}
    {target : ScopedFormula P.signature scope.names.length} {Γ : Set (ACL2.Sentence P.signature)}
    (rule : method = .axiom ∨ method = .theorem)
    (accepted : (Appeal.node method source [] none).check ctx = true)
    (translated : checkFormula P.signature scope source = some target)
    (premises : ∀ f ∈ ctx.axioms ++ ctx.theorems, ∀ q,
      checkFormula P.signature scope f = some q → q.sentence ∈ Γ) :
    P.Derives Γ target.sentence :=
  Proofs.leaf_derives rule accepted translated premises

/-- Ordinary ACL2 π-derivability for admitted reflexive equalities, available in checked books. -/
theorem checked_reflexivity {source : Term} {target : ScopedFormula P.signature scope.names.length}
    {Γ : Set (ACL2.Sentence P.signature)}
    (h : checkFormula P.signature scope (.pequal source source) = some target) :
    P.Derives Γ target.sentence :=
  Proofs.reflexivity h

def fragmentRoom (P : Presentation) : Room.{0, 0, 1} :=
  ⟨Σ n, ScopedFormula P.signature n, (ACL2.presentedInst.I.obj P).Mod,
    fun M p => ∀ env, p.2.holds M.obj env⟩

def translation (P : Presentation) : fragmentRoom P ⟶ (ACL2.presentedInst.I.obj P) :=
  ⟨fun p => p.2.sentence, 𝟭 _, by
    intro M p
    exact ScopedFormula.sentence_holds p.2⟩

def fragmentCorridor {P Q : Presentation} (σ : P ⟶ Q) :
    fragmentRoom P ⟶ fragmentRoom Q where
  sen p := ⟨p.1, p.2.map σ.signature⟩
  mod := (ACL2.presentedInst.I.map σ).mod
  sat M p := by
    exact forall_congr' fun env => Proofs.formula_holds_map σ.signature M.obj env p.2

/-- The scoped fragment over ACL2 presentations, with their definition-satisfying models
and an independent interpretation of Milawa connectives as propositions. -/
def fragmentInst : Inst.{0, 0, 0, 0, 1} where
  Sign := Presentation
  I :=
    { obj := fragmentRoom
      map := fragmentCorridor
      map_id := fun P => Room.hom_ext
        (by exact funext fun p => congrArg (Sigma.mk p.1) (Proofs.formula_map_id p.2))
        (congrArg (fun f : (ACL2.presentedInst.I.obj P) ⟶ (ACL2.presentedInst.I.obj P) => f.mod)
          (ACL2.presentedInst.I.map_id P))
      map_comp := fun {P Q R} f g => Room.hom_ext
        (by
          funext p
          exact congrArg (Sigma.mk p.1) (Proofs.formula_map_comp f.signature g.signature p.2))
        (congrArg (fun h : (ACL2.presentedInst.I.obj P) ⟶ (ACL2.presentedInst.I.obj R) => h.mod)
          (ACL2.presentedInst.I.map_comp f g)) }

/-- The actual comorphism on the supported presentation category. Sentences translate
forwards and models are shared at each presentation. -/
def comorphism : Inst.CoHom fragmentInst ACL2.presentedInst where
  Φ := 𝟭 _
  ρ :=
    { app := translation
      naturality := fun P Q σ => Room.hom_ext
        (funext fun p => p.2.sentence_map σ)
        (by
          change (ACL2.presentedInst.I.map σ).mod ⋙ 𝟭 _ = 𝟭 _ ⋙ (ACL2.presentedInst.I.map σ).mod
          rw [Functor.comp_id, Functor.id_comp]) }

/-- The comorphism preserves and reflects semantic entailment on the scoped fragment. -/
theorem entails_iff (Γ : Set (fragmentInst.I.obj P).Sen) (p : (fragmentInst.I.obj P).Sen) :
    (fragmentInst.I.obj P).Entails Γ p ↔
      (ACL2.presentedInst.I.obj P).Entails ((comorphism.ρ.app P).sen '' Γ)
        ((comorphism.ρ.app P).sen p) :=
  (comorphism.ρ.app P).entails_map_iff (fun M => ⟨M, rfl⟩) Γ p

/-- Compose ACL2 π-soundness with semantic reflection on translated premises and conclusions. -/
theorem entails_of_pi_derives (Γ : Set (fragmentInst.I.obj P).Sen) (p : (fragmentInst.I.obj P).Sen)
    (h : P.Derives ((comorphism.ρ.app P).sen '' Γ) ((comorphism.ρ.app P).sen p)) :
    (fragmentInst.I.obj P).Entails Γ p :=
  (entails_iff Γ p).mpr fun M hΓ =>
    (ACL2.piSound.ρ.app P).map_derives h M fun _ ⟨q, hq, eq⟩ => eq ▸ hΓ q hq

/-- The semantic π-institution map induced by the checked comorphism. -/
def semanticPiMap : Diagram.CoHom (semanticPi fragmentInst) (semanticPi ACL2.presentedInst) :=
  semanticPiFunctor.map comorphism

end Silmaril.Milawa.ACL2Bridge
