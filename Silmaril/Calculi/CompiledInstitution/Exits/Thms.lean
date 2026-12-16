module

public import Silmaril.Calculi.CompiledInstitution.Exits.Defs

/-! Compiler-kernel isomorphisms over the full category of Freyd signatures.
Signature change postcomposes the link from the common local vocabulary. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Presentation

open CategoryTheory Logic.Institution CalculusInstitution
open _root_.SSA (Sig lty)
open Calculi.SSABridge Relational

universe u
variable (P : Presentation) {S T : Sig} {j : Interface S}

theorem typed (r : P.image S j) :
    r.val.HasType (context j.1).toList (context j.2).toList ∧ r.val.Scoped j.2.length j.1.length := by
  obtain ⟨a, ha⟩ := r.property
  rw [← ha]
  exact ⟨recordRegion_typed (P.nest a).tr,
    Isotope.Morphism.SSAIter.decode_scoped _ (recordCode (P.nest a).tr)⟩

/-- No out-of-range exits, no spurious payloads, and every source jump
appears with its original number. -/
theorem returns_emit (M : Model.{u} S) (a : P.Raw S j)
    (d : M.interp.ctx j.1) (l : Nat) (v : Isotope.Value (Atom M.interp)) :
    returns M j.1 (P.emit a) d l v ↔ l < j.2.length ∧
      ∃ y, y ∈ M.interp.interpL (P.nest a).tr d ∧
        pack M.interp (lty j.2).erase y = recordTag l v :=
  record_iff M.interp _ d l v

theorem adequate (M : Model.{u} S) (a b : P.Raw S j) :
    returns M j.1 (P.emit a) = returns M j.1 (P.emit b) ↔
      M.interp.interpL (P.nest a).tr = M.interp.interpL (P.nest b).tr := by
  simp only [funext_iff, eq_iff_iff, returns, emit]
  exact (record_interp_eq_iff M.interp _ _).symm

theorem compile_iff (M : Model.{u} S) (e : Equation P.language S) :
    P.target.Holds M (P.compile.equation S e) ↔ P.source.Holds M e :=
  P.adequate M e.lhs e.rhs

def raw : Inst.CoHom P.source.{u}.inst P.target.{u}.inst :=
  Semantics.comorphism _ _ P.compile.equation (𝟙 _) (fun _ => P.compile_iff)

theorem natural (f : S ⟶ T) (p : Sentence P.language S) :
    (p.map f).translate P.compile.equation = (p.translate P.compile.equation).map f := rfl

theorem satisfaction (f : S ⟶ T) (M : Model.{u} T) (p : Sentence P.language S) :
    (P.target.room T).Sat M ((p.translate P.compile.equation).map f) ↔
      (P.source.room S).Sat (M.restrict f) p :=
  (P.target.satisfaction f M _).trans (P.raw.satisfaction S (M.restrict f) p)

theorem entails_iff (premises : Set (Sentence P.language S)) (p : Sentence P.language S) :
    (P.source.{u}.room S).Entails premises p ↔
      (P.target.{u}.room S).Entails (Sentence.translate P.compile.equation '' premises)
        (p.translate P.compile.equation) :=
  Corridor.entails_map_iff (P.raw.ρ.app S) (fun M => ⟨M, rfl⟩) premises p

theorem modelIso {M N : Model.{u} S} (h : Freyd.ModelIso M N) (p : Sentence P.native S) :
    (P.target.room S).Sat N p ↔ (P.target.room S).Sat M p := by
  obtain ⟨_, f, j, ⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩ := p
  exact (P.adequate _ a b).trans
    (((h.restrict f).label_iff _ _).trans (P.adequate _ a b).symm)

theorem class_eq (a b : P.Raw S j) : P.classOf a = P.classOf b ↔ P.emit a = P.emit b :=
  Quotient.eq.trans Subtype.ext_iff

theorem onto : Function.Surjective (P.side (S := S) (j := j)) := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

noncomputable def equiv (j : Interface S) : P.Classes S j ≃ P.image S j :=
  Setoid.quotientKerEquivOfSurjective P.side P.onto

theorem read_compile (a : P.Raw S j) : (P.equiv j).symm (P.side a) = P.classOf a :=
  (P.equiv j).symm_apply_apply (P.classOf a)

theorem compile_read (r : P.image S j) : P.equiv j ((P.equiv j).symm r) = r :=
  (P.equiv j).apply_symm_apply r

/-- The source interpretation descends independently of the native evaluator. -/
def quotient : Semantics P.classes where
  models := models.{u}
  Den := P.source.Den
  eval {_} M {j} := Quotient.lift (P.source.eval M (a := j)) fun a b h =>
    (P.adequate M a b).mp (congrArg (fun r => returns M j.1 r.val) h)

noncomputable def equations (S : Sig) : Equation P.classes S ≃ Equation P.native S where
  toFun e := ⟨e.judgment, P.equiv _ e.lhs, P.equiv _ e.rhs⟩
  invFun e := ⟨e.judgment, (P.equiv _).symm e.lhs, (P.equiv _).symm e.rhs⟩
  left_inv e := congrArg₂ (Equation.mk e.judgment)
    ((P.equiv _).symm_apply_apply e.lhs) ((P.equiv _).symm_apply_apply e.rhs)
  right_inv e := congrArg₂ (Equation.mk e.judgment) (P.compile_read e.lhs) (P.compile_read e.rhs)

def classify : Lowering P.language P.classes := ⟨id, P.classOf⟩

theorem factor (p : Sentence P.language S) :
    IndexedProducts.sentenceEquiv P.equations S (p.translate P.classify.equation) =
      p.translate P.compile.equation := rfl

/-- The two operand classes give exactly the kernel on whole linked
sentences, even when local signatures, links and judgments vary. -/
theorem classify_eq (p q : Sentence P.language S) :
    p.translate P.classify.equation = q.translate P.classify.equation ↔
      p.translate P.compile.equation = q.translate P.compile.equation :=
  (IndexedProducts.sentenceEquiv P.equations S).injective.eq_iff.symm

theorem classify_iff (M : Model.{u} S) (p : Sentence P.language S) :
    (P.quotient.room S).Sat M (p.translate P.classify.equation) ↔
      (P.source.room S).Sat M p := Iff.rfl

theorem read_map (f : S ⟶ T) (p : Sentence P.native S) :
    (IndexedProducts.sentenceEquiv P.equations T).symm (p.map f) =
      ((IndexedProducts.sentenceEquiv P.equations S).symm p).map f := rfl

noncomputable def iso : P.quotient.{u}.institution ≅ P.target.{u}.institution :=
  IndexedProducts.equationIso _ _ P.equations (Iso.refl models)
    (fun _ M ⟨_, a, b⟩ => Quotient.inductionOn₂ a b (P.adequate M))

/-- Instantiate at `tree` or `graph`. Local links, interfaces and model
arrows are retained. Only identical compiled operands are identified. -/
noncomputable def institutions :
    (show CoIns from P.quotient.{u}.inst) ≅ (show CoIns from P.target.{u}.inst) :=
  IndexedProducts.coInsIso P.iso

end Silmaril.SSA.CompiledInstitution.Exits.Presentation
