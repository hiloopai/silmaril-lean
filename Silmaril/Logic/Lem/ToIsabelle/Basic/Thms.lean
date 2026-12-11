module

public import Silmaril.Logic.Lem.ToIsabelle.Basic.Parsed
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Congruence
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Adapter
public import Silmaril.Logic.Lem.ToIsabelle.Boolean.Primitives
public import Silmaril.Logic.Lem.Development.Source.Thms
public import Silmaril.Logic.Lem.Development.Targets.Instances
import Silmaril.Logic.Lem.Shallow.Notation

/-! # From a Pure congruence derivation to named Lem claims -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToIsabelle.Basic.Example

open scoped Silmaril.Logic.Lem.Shallow
open Library.Basic (Op)
open Core

private noncomputable def w := Elaboration.World.start policy table

private noncomputable def L : @Sugar.Library table _ w.runtime :=
  ⟨w.dataIncludes (r := policy) rfl rfl, w.listsIncludes (r := policy) rfl rfl⟩

private noncomputable def Q : @Sugar.Full table _ w.runtime :=
  let cmp := Elaboration.Component.left (a := logic) (b := Classes.Adapter.rules .isabelle) (D := table) rfl
  Elaboration.includeThrough (cmp.includes (w := w) rfl rfl)
    (Elaboration.Basis.onSelf (@Indreln.Compile.quantifierModel table))

/-- The final key still denotes the library's checked Leibniz body. -/
private theorem eq_val (δ : TyEnv 1) :
    imported.development.world.runtime Op.structural.scheme eqRef.symbol δ =
      @Term.value _ table _ _ w.runtime (Library.Basic.structural L Q) δ := by lem_rfl

theorem eq_found : imported.development.world.lookup Op.structural.key = some ⟨_, eqRef.symbol⟩ :=
  (congrArg _ eq_key.symm).trans eqRef.found

theorem eq_realized : Op.structural.Realized imported.development.world.frame :=
  ⟨eqRef.symbol, eq_found, fun δ =>
    (congrArg (Op.structural.Law (D := table) δ) (eq_val δ)).mpr (Library.Basic.structural_law L Q δ)⟩

abbrev unpoint (A : HOL.Pointed) : HOLLight.Carrier.{0} := ⟨A.carrier, ⟨A.point⟩⟩

theorem eqRef_iff (A : HOL.Pointed) (x y : A.carrier) :
    (lem_at% eqRef [A]) x y = true ↔ x = y :=
  eq_realized.shallow eqRef eq_key #v[A].get x y

variable (A B : HOL.Pointed) (x : A.carrier) (y z : B.carrier)

/-- Pointwise preservation and reflection at independently chosen carriers. -/
theorem sameRight_iff : sameRight A B x y z = true ↔ atPair (unpoint A) (unpoint B) x y z result.formula :=
  (congrArg (· = true) (sameRight_eq A B x y z)).to_iff.trans
    ((eqRef_iff (Core.prodCarrier A B) (x, y) (x, z)).trans (result_iff (unpoint A) (unpoint B) x y z).symm)

/-- Transfer the proof in the empty signature at these two carriers. -/
theorem sameRight_of_eq (h : y = z) : sameRight A B x y z = true :=
  (sameRight_iff A B x y z).mpr (proved (unpoint A) (unpoint B) x y z h)

theorem viaEq_iff (f g : A.carrier → A.carrier → Bool) (tag : Bool) (w : A.carrier) :
    viaEq A f g tag x w = true ↔ x = w := by
  rw [viaEq_eq]
  exact eqRef_iff A x w

universe u
variable {sig : HOLLight.Signature} {Γ : List HOLLight.Ty}
  {N : HOLLight.Model.{u} sig} {ρ : HOLLight.TypeValuation.{u}} {ν : HOLLight.FreeEnv N ρ}
  {η : HOLLight.BoundEnv N ρ Γ} {C : HOLLight.Ty} {s t : HOLLight.Tm}

/-- The selected operations agree even for a dictionary containing
unlawful methods. Only the representation of the operands matters. -/
theorem methods_eval (i : A.carrier ↪ (HOLLight.Value N ρ C).val)
    (f g : A.carrier → A.carrier → Bool) (tag : Bool) (w : A.carrier)
    (hs : HOLLight.Eval N ρ ν η s C (i x)) (ht : HOLLight.Eval N ρ ν η t C (i w)) :
    HOLLight.Eval N ρ ν η (.equal C s t) .bool (.up (viaEq A f g tag x w)) ∧
    HOLLight.Eval N ρ ν η (.neg (.equal C s t)) .bool (.up (viaNe A f g tag x w)) := by
  have he := equal_eval i hs ht (fun l r => viaEq_iff A l f g tag r)
  rw [viaNe_eq]
  exact ⟨he, Boolean.evalNeg he⟩

abbrev bit : HOL.Pointed := ⟨Bool, false⟩

noncomputable def pairTest := lem_claim% products.development ["Products", "pair_test"]
noncomputable def extTest := lem_claim% products.development ["Products", "ext_test"]

abbrev fnBit := Core.arrCarrier bit bit

def copyBit (b : Bool) : Bool := if b then true else false

theorem pairTest_eq : pairTest.claim.run = sameRight bit bit false true true := by lem_rfl

theorem extTest_eq : extTest.claim.run = sameRight bit fnBit false copyBit id := by lem_rfl

noncomputable def counter := lem_claim% via.development ["Qualified", "counter"]

theorem counter_eq : counter.claim.run = sameRight bit bit false true false := by lem_rfl

attribute [local irreducible] counter imported products via pairTest extTest

theorem pairTest_holds : pairTest.Holds :=
  pairTest_eq.trans (sameRight_of_eq bit bit false true true rfl)

/-- Extensionality and Boolean case analysis discharge the local hypothesis. -/
theorem extTest_holds : extTest.Holds :=
  extTest_eq.trans (sameRight_of_eq bit fnBit false copyBit id (funext fun b => by cases b <;> rfl))

/-- The occurrence compiler in the pinned room agrees with the
judgment in the empty signature at the two client functions. -/
theorem extTest_compare :
    (Development.isabelle.I.obj (Development.adapted products.development)).Entails ∅
      (translate (Development.assertion extTest.claim)) ↔
      atPair (unpoint bit) (unpoint fnBit) false copyBit id result.formula :=
  (Development.native_target_iff extTest (Development.toIsabelle.ρ.app _)
    (Development.isabelle_expansive _)).symm.trans
      ((congrArg (· = true) extTest_eq).to_iff.trans (sameRight_iff bit fnBit false copyBit id))

theorem refuted : sameRight bit bit false true false = false := by
  rw [Bool.eq_false_iff, ne_eq, sameRight_iff, result_iff]
  exact fun h => Bool.false_ne_true (congrArg Prod.snd h.symm)

theorem counter_invalid :
    ¬(Development.isabelle.I.obj (Development.adapted via.development)).Entails ∅
      (translate (Development.assertion counter.claim)) := fun h =>
  Bool.false_ne_true ((counter_eq.trans refuted).symm.trans
    ((Development.native_target_iff counter (Development.toIsabelle.ρ.app _) (Development.isabelle_expansive _)).mpr h))

end Silmaril.Logic.Lem.ToIsabelle.Basic.Example
