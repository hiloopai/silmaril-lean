module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Extrinsic
public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Models

/-!
# Isolated MLIR at the existing pure SSA interfaces

The signature category retains the ordered source profiles. The operands
are native code at the generated signature, observed by finite λSSA exits.
-/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution (Term Model Assignment Equation)
open Silmaril.MLIRSSA (Backend sig packet exits region)
open Silmaril.Calculi.SSABridge (Op toRegion)
open CategoryTheory Silmaril.Logic.Institution

inductive Presentation
  | binary (backend : Backend)
  | spelling (dialect : Dialect)
  | extrinsic (language : Extrinsic) (dialect : Dialect)

namespace Presentation

variable (b : Presentation) {S : Vocabulary} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}

/-- Exactly the old MLIR compiler fragment on the generated dialect at data ports.
For indexed syntax the quotient identifies precisely equal binary expansions. -/
def Normal (b : Presentation) (S : Vocabulary) (Γ : Fin n → S.Ty) (Δ : Fin m → S.Ty) : Type :=
  match b with
  | .binary c => c.Normal (target S) (data ∘ Γ) (data ∘ Δ)
  | .spelling d => MLIR.Normal d (target S) (data ∘ Γ) (data ∘ Δ)
  | .extrinsic t d => t.Normal d (target S) (data ∘ Γ) (data ∘ Δ)

/-- Reuse the first-order fragment of each existing compiler unchanged. -/
noncomputable def present (b : Presentation) :
    Silmaril.MLIR.Institution.Block (target S) (data ∘ Γ) (data ∘ Δ) ≃ b.Normal S Γ Δ :=
  match b with
  | .binary c => c.blocks
  | .spelling d => MLIR.blocks d
  | .extrinsic t d => t.blocks d

noncomputable def blocks : Silmaril.MLIR.Institution.Block S Γ Δ ≃ b.Normal S Γ Δ :=
  firstOrder.trans b.present

/-- Observe code directly, without decompiling it to MLIR. -/
def native (b : Presentation) : b.Normal S Γ Δ → Silmaril.Isotope.LambdaSSA.Region (Op (sig (target S))) :=
  match b with
  | .binary c => fun u => c.native u.val
  | .spelling d => fun u => toRegion (MLIR.lower d u).val
  | .extrinsic t d => fun u => t.native d u.val

theorem native_blocks (u : Silmaril.MLIR.Institution.Block S Γ Δ) : b.native (b.blocks u) = region (lower u) := by
  cases b with
  | binary c => exact c.native_emit _
  | extrinsic t d => exact t.native_written d (lower u)
  | spelling d =>
    exact congrArg (fun v : Backend.intrinsic.Normal (target S) (data ∘ Γ) (data ∘ Δ) => toRegion v.val)
      ((MLIR.lower d).apply_symm_apply (Backend.intrinsic.blocks (lower u)))

structure Sentence (S : Vocabulary) where
  inputs : Nat
  outputs : Nat
  context : Fin inputs → S.Ty
  results : Fin outputs → S.Ty
  lhs : b.Normal S context results
  rhs : b.Normal S context results

noncomputable def sentences (S : Vocabulary) : Equation S ≃ b.Sentence S where
  toFun e := ⟨e.inputs, e.outputs, e.context, e.results, b.blocks e.lhs, b.blocks e.rhs⟩
  invFun e := ⟨e.inputs, e.outputs, e.context, e.results, b.blocks.symm e.lhs, b.blocks.symm e.rhs⟩
  left_inv e := congrArg₂ (Equation.mk _ _ e.context e.results)
    (b.blocks.symm_apply_apply _) (b.blocks.symm_apply_apply _)
  right_inv e := congrArg₂ (Sentence.mk _ _ e.context e.results)
    (b.blocks.apply_symm_apply _) (b.blocks.apply_symm_apply _)

def room (S : Vocabulary) : Room.{0,1,1} where
  Sen := b.Sentence S
  Mod := Cat.of (Discrete (Packed S))
  Sat M e := exits (standard M.as.unpack) (data ∘ e.context) (b.native e.lhs) =
    exits (standard M.as.unpack) (data ∘ e.context) (b.native e.rhs)

theorem satisfaction (M : Packed S) (e : Equation S) :
    (b.room S).Sat ⟨M⟩ (b.sentences S e) ↔ e.Holds M.unpack := by
  change exits _ _ (b.native (b.blocks e.lhs)) = exits _ _ (b.native (b.blocks e.rhs)) ↔ _
  rw [native_blocks, native_blocks]
  exact (Silmaril.MLIRSSA.region_agree _ _ _).trans (Regions.satisfaction M.unpack e)

noncomputable def comparison (S : Vocabulary) :
    Silmaril.MLIR.Institution.institution.obj S ≅ b.room S :=
  Silmaril.SSA.IndexedProducts.roomIso (b.sentences S) (Packed.iso S) (fun M e => b.satisfaction M.as e)

noncomputable def institution : Vocabulary ⥤ Room.{0,1,1} where
  obj := b.room
  map {S T} f := (b.comparison S).inv ≫ Silmaril.MLIR.Institution.institution.map f ≫ (b.comparison T).hom
  map_id _ := by simp
  map_comp _ _ := by simp [Category.assoc]

noncomputable def iso : Silmaril.MLIR.Institution.institution (withRegions := true) ≅ b.institution :=
  NatIso.ofComponents b.comparison (fun f => by
    change _ ≫ _ = _ ≫ (b.comparison _).inv ≫ _ ≫ _
    exact ((b.comparison _).hom_inv_id_assoc _).symm)

noncomputable def institutions :
    (show CoIns from ⟨_, Silmaril.MLIR.Institution.institution (withRegions := true)⟩) ≅
      (show CoIns from ⟨_, b.institution⟩) :=
  Silmaril.SSA.IndexedProducts.coInsIso b.iso

/-- Compare any two of intrinsic λ_iter, native LetIter, λSSA and their indexed spellings. -/
noncomputable def compare (c : Presentation) : b.institution ≅ c.institution :=
  b.iso.symm ≪≫ c.iso

theorem reduct {T : Vocabulary} (f : S ⟶ T) : (b.institution.map f).mod =
    Discrete.functor (fun M : Packed T => Discrete.mk (M.reduct f)) :=
  CategoryTheory.Functor.ext (fun (M : Discrete (Packed T)) =>
    congrArg Discrete.mk (Packed.pack_unpack (M.as.reduct f)))

/-- On the underlying first-order equation, signature change is precisely
the ambient dialect map, without a choice of names or inverse sort map. -/
theorem rename_sentence {T : Vocabulary} (f : S ⟶ T) (e : b.Sentence S) :
    equation ((b.sentences T).symm ((b.institution.map f).sen e)) =
      (equation ((b.sentences S).symm e)).map (rename f) := by
  change equation ((b.sentences T).symm ((b.sentences T) (((b.sentences S).symm e).map f))) = _
  rw [Equiv.symm_apply_apply]
  exact (equation_map f _).symm

end Presentation
end SSA.Indexed.MLIR.Regions
