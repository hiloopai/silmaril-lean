module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.FixedJ.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.FreeCodes.Thms

/-! # Proofs: ordered validity of checked captured flat tables -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Positional.Capture (Table)
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent labelInject singletonLabelPayload
  packLabelExit unpackLabelExit unpackLabelExit_packLabelExit)
open LambdaSSA.Semantics.Categorical.SingletonDispatcher (labelInject_payload)
open LetIter.Semantics.Categorical (TypeModel InstructionModel)
open LetIter.Semantics.Categorical.Ordered (Laws)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreProd (PTy)
open scoped MonoidalCategory

set_option backward.isDefEq.respectTransparency false

section Model

universe u v x y h k

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel τ V) [InstructionModel J M Φ]
  [RegionTypingCoherent (Φ := Φ) J M] [∀ X Y : C, Preorder (X ⟶ Y)]
  {d : Nat} {β : BoundCtx τ d} {L : LCtx τ} {n n' : Nat}

/-- In one ordered model, the native flat arrows are ordered exactly when the
packed LetCase arrows are: the context comparison is an isomorphism and the
singleton-then-decode exit map has the retraction `packLabelExit ≫ payload`. -/
theorem table_denote_le_iff_letCase_proof (laws : Laws C) (p : Table Φ β L n) (q : Table Φ β L n')
    (ok : p.check = true) (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Φ β (p.types i))
    (j : Fin (n' + 1)) (b : Operand Φ β (q.types j)) :
    denoteRegion J M (p.toSSA_hasType i a) ≤ denoteRegion J M (q.toSSA_hasType j b) ↔
      LetCase.Semantics.Categorical.denote J M (p.toLetCase ok i a).2 ≤
        LetCase.Semantics.Categorical.denote J M (q.toLetCase ok' j b).2 := by
  rw [p.toLetCase_denote J M ok i a, q.toLetCase_denote J M ok' j b]
  have := Acyclic.contextMap_isIso M β
  have back : J.map (inv (Acyclic.contextMap M β)) ≫ J.map (Acyclic.contextMap M β) = 𝟙 _ := by
    rw [← J.map_comp, IsIso.inv_hom_id, J.map_id]
  have out : J.map (labelInject M (L := [Region.packedExitType L]) 0 rfl ≫ unpackLabelExit M L) ≫
      J.map (packLabelExit M L ≫ singletonLabelPayload M (Region.packedExitType L)) = 𝟙 _ := by
    rw [← J.map_comp, Category.assoc, ← Category.assoc (unpackLabelExit M L), unpackLabelExit_packLabelExit,
      Category.id_comp, labelInject_payload, J.map_id]
  constructor
  · intro hle
    have h' := laws.comp_mono (laws.comp_mono (le_refl (J.map (inv (Acyclic.contextMap M β)))) hle)
      (le_refl (J.map (packLabelExit M L ≫ singletonLabelPayload M (Region.packedExitType L))))
    simp only [Category.assoc, reassoc_of% back, out, Category.comp_id] at h'
    exact h'
  · intro hle
    exact laws.comp_mono le_rfl (laws.comp_mono hle le_rfl)

end Model

variable {α : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))

variable {d : Nat} {β : BoundCtx (Ty α) d} {k : Nat} {E : Fin k → Ty α} {n n' : Nat}

section Fixed

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (M : TypeModel (Ty α) V) (ord : ∀ X Y : C, Preorder (X ⟶ Y))

/-- Fixed-functor validity of the original flat tables is fixed-functor
validity of their structured realizations: the arrows are equal model by
model (`Table.toFiniteExit_denote`, region coherence over free type codes). -/
theorem table_fixed_valid_iff_proof (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n')
    (ok : p.check = true) (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i))
    (j : Fin (n' + 1)) (b : Operand Σ' β (q.types j)) :
    FixedInterpretationValidity TEff.pure R J M ord (p.toSSA_hasType i a) (q.toSSA_hasType j b) ↔
      FixedInterpretationValidity TEff.pure R J M ord (p.toFiniteExit ok i a).toSSA_hasType
        (q.toFiniteExit ok' j b).toSSA_hasType := by
  constructor
  · intro hv inst laws coh shared pure sound
    let _ := ord
    have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
    have hle := hv laws coh shared pure sound
    rw [p.toFiniteExit_denote J M ok i a, q.toFiniteExit_denote J M ok' j b]
    exact hle
  · intro hv inst laws coh shared pure sound
    let _ := ord
    have := RegionTypingCoherent.freeCodes (Φ := Σ') J M
    have hle := hv laws coh shared pure sound
    rw [p.toFiniteExit_denote J M ok i a, q.toFiniteExit_denote J M ok' j b] at hle
    exact hle

end Fixed

/-- Validity of the original flat tables is validity of their structured
realizations, model by model. -/
theorem table_valid_iff_proof (p : Table Σ' β (List.ofFn E) n) (q : Table Σ' β (List.ofFn E) n')
    (ok : p.check = true) (ok' : q.check = true) (i : Fin (n + 1)) (a : Operand Σ' β (p.types i))
    (j : Fin (n' + 1)) (b : Operand Σ' β (q.types j)) :
    Morphism.SSAIter.OrderedRegionValidity TEff.pure R (p.toSSA_hasType i a) (q.toSSA_hasType j b) ↔
      Morphism.SSAIter.OrderedRegionValidity TEff.pure R (p.toFiniteExit ok i a).toSSA_hasType
        (q.toFiniteExit ok' j b).toSSA_hasType := by
  constructor
  · intro hv V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
    exact (table_fixed_valid_iff_proof J M ord p q ok ok' i a j b).mp
      (Morphism.SSAIter.OrderedRegionValidity.fixed hv J M ord) laws coh shared pure sound
  · intro hv V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ ord laws coh shared pure sound
    exact (table_fixed_valid_iff_proof J M ord p q ok ok' i a j b).mpr
      (Morphism.SSAIter.OrderedRegionValidity.fixed hv J M ord) laws coh shared pure sound

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
