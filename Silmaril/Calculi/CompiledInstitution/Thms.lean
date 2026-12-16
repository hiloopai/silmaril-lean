module

public import Silmaril.Calculi.CompiledInstitution.Comparison

/-!
# The compiled LetIter and λSSA institutions

The two translations of Neel Krishnaswami's λ_iter factor through the
existing CPS compiler. Its kernel can be larger than that of type erasure.
-/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution

open _root_.SSA (Sig Eff)
open CategoryTheory Logic.Institution CalculusInstitution
open Calculi.SSABridge
open Isotope.LetIter.LocallyNameless (HasType Pure)
open Isotope.Morphism.SSAIter (compileSingle)
open Backend (iter region)

universe u v
variable {S T : Sig} {j : Index S} {ε : Eff}

/-- These checks completely characterize the LetIter image. -/
def Typed (ε : Eff) (j : Index S) (t : Iter S j.1.length) : Prop :=
  HasType (Op S) .nil (context j.1) t (typeCode j.2) ∧ (ε = .pure → Pure false t)

theorem iter_iff (t : Iter S j.1.length) : t ∈ iter.Side ε S j ↔ Typed ε j t := by
  change (∃ a : _root_.SSA.Tm S ε j.1 j.2, toIter a = t) ↔ _
  cases ε
  · simpa [Typed] using toIter_image_pure (A := j.2) t
  · simpa [Typed] using toIter_image (A := j.2) t

theorem region_iff (r : Region S) :
    r ∈ region.Side ε S j ↔ ∃ t, Typed ε j t ∧ compileSingle t = r := by
  simp only [← iter_iff]
  exact ⟨fun ⟨a, h⟩ => ⟨toIter a, ⟨a, rfl⟩, h⟩,
    fun ⟨_, ⟨a, ha⟩, h⟩ => ⟨a, (congrArg compileSingle ha).trans h⟩⟩

theorem region_typed (r : region.Side ε S j) :
    r.val.HasType (context j.1).toList [typeCode j.2] ∧ r.val.Scoped 1 j.1.length := by
  obtain ⟨a, h⟩ := r.property
  rw [← h]
  exact ⟨toRegion_typed a, toRegion_scoped a⟩

/-- The effectful image represents arbitrary exactly typed single-exit
regions up to native operational observation. This does not assert
literal membership of the original region. -/
theorem represent {r : Region S} (hr : r.HasType (context j.1).toList [typeCode j.2]) :
    ∃ s : region.Side .imp S j, Isotope.LambdaSSA.Region.Obs.{0,u,v} s.val r := by
  obtain ⟨a, h⟩ := region_representable hr
  exact ⟨⟨toRegion a, a, rfl⟩, h⟩

namespace CPS

def side (t : iter.Side ε S j) : region.Side ε S j :=
  ⟨compileSingle t.val, (region_iff _).mpr ⟨_, (iter_iff _).mp t.property, rfl⟩⟩

def compile (e : iter.Target ε S) : region.Target ε S :=
  ⟨e.judgment, side e.lhs, side e.rhs⟩

theorem factor (e : Source ε S) : compile (iter.compile e) = region.compile e := rfl

theorem onto (ε : Eff) (S : Sig) : Function.Surjective (compile (ε := ε) (S := S)) := by
  intro r
  obtain ⟨e, rfl⟩ := region.compile_onto ε S r
  exact ⟨iter.compile e, factor e⟩

theorem natural (f : SigMap S T) (e : iter.Target ε S) :
    compile (iter.map f e) = region.map f (compile e) := by
  obtain ⟨p, rfl⟩ := iter.compile_onto ε S e
  rw [← iter.natural, factor, factor, region.natural]

theorem satisfaction (M : Model.{u} S) (e : iter.Target ε S) :
    region.test M (compile e) ↔ iter.test M e := by
  obtain ⟨p, rfl⟩ := iter.compile_onto ε S e
  rw [factor, Backend.test_compile, Backend.test_compile]

def compilation (ε : Eff) : (iter.action ε).equations ⟶ (region.action ε).equations where
  app _ := ↾compile
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (natural f)

/-- Raw CPS compilation is a comorphism before taking classes. -/
def raw (ε : Eff) :
    Inst.CoHom ⟨_, (iter.target.{u} ε).toRoomFunctor⟩ ⟨_, (region.target.{u} ε).toRoomFunctor⟩ :=
  ⟨𝟭 Sig, { app := fun _ => ⟨compile, 𝟭 _, satisfaction⟩
            naturality := fun _ _ f => Room.hom_ext (funext (natural f)) rfl }⟩

theorem chain (ε : Eff) : (iter.raw.{u} ε).comp (raw ε) = region.raw ε := rfl

/-- Quotient positional LetIter equations by identical CPS regions,
retaining their common context and result type. -/
def quotient (ε : Eff) : ClassicInstitution Sig :=
  Image.quotient (iter.target.{u} ε) (compilation ε) (fun _ => region.test)
    (fun _ => satisfaction)

noncomputable def iso (ε : Eff) :
    (quotient.{u} ε).toRoomFunctor ≅ (region.target.{u} ε).toRoomFunctor :=
  Image.iso (iter.target ε) (compilation ε) (fun _ => region.test)
    (fun _ => satisfaction) (onto ε)

noncomputable def institutions (ε : Eff) :
    (show CoIns from ⟨_, (quotient.{u} ε).toRoomFunctor⟩) ≅
    (show CoIns from ⟨_, (region.target.{u} ε).toRoomFunctor⟩) :=
  IndexedProducts.coInsIso (iso ε)

end CPS
end Silmaril.SSA.CompiledInstitution
