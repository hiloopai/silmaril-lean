module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Defs

/-! # Exact numeric instances and the least solution of the written rules -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized
open Core Reconstruction.Expression
open Elaboration (Namespace World)
variable {w : World} {ns : Namespace} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {D : TypeModel} {L : Dialect D} {T : TypeModel}

private theorem transport {n : Nat} {a b : Ty n} {F : Fragment} (M : Model F) (δ : TyEnv n)
    (c : F.Const ⟨n, b⟩) (h : a = b) :
    h ▸ M ⟨n, a⟩ (h.symm ▸ c) δ = M ⟨n, b⟩ c δ := by cases h; rfl

/-- Applying the family symbol at the erased type is precisely
reading the corresponding member of the simultaneous signature. -/
theorem Headers.read (b : Headers ns ms) (M : @Model T b.fragment)
    (v : b.Index) (i : Fin ms.length) (δ : TyEnv b.params.types.length) :
    b.observe M v i δ =
      M _ (b.slice v _ (.rel i)) δ :=
  transport M δ _ (b.specializes v i)

namespace Family
variable (f : Family L w ns ms rs) (M : @Model T w.frag) (h : f.Admitted M)

/-- One named assignment satisfies all the original headers together,
including constraints absent from the argument types. -/
theorem domain (f : Family L w ns ms rs) :
    ∃ env, ∀ i : Fin ms.length, ∀ r ∈ ((ms.get i).scheme.quant.getD ⟨[], [], []⟩).ranges,
      Numeric.Source.rangeHolds env r := by
  obtain ⟨ν⟩ := f.populated
  exact ⟨_, fun i => (f.header.admits_iff i ν.val).mp ν.property⟩

theorem compiled : f.definitions.model (Indreln.Compile.model M) = f.model M h := by
  funext s ⟨v, c⟩
  exact congrFun (congrFun (Indreln.Positive.Compile.definitions_model M _ (h v)) s) c

theorem atSize (v : f.header.Index) :
    (f.model M h).reduct (f.header.slice v) =
      Indreln.Positive.model M (f.group v).clauses (h v) := rfl

variable (v : f.header.Index) (δ : TyEnv f.header.params.types.length)
    (μ : Handler (f.header.forms L w v) (Site.Value δ))
    (a : (f.group v).Agrees M δ μ (f.ok v))

include a in
/-- The published functions satisfy the written implications and are
contained in every simultaneous interpretation that satisfies them. -/
theorem isLeast :
    IsLeast {Y | (f.group v).Closed M δ μ Y}
      (relations (fun i => f.header.observe (f.model M h) v i δ)) := by
  simp only [Headers.read, Headers.slice, model, Indreln.Positive.model, relations_characteristic]
  exact a.isLeast (h v δ)

include a in
theorem member (i : Fin ms.length) (xs : Args T (f.header.sig v) δ i) :
    Binders.applyPred (f.header.sig v i).types
      (f.header.observe (f.model M h) v i δ) xs = true ↔
      ∀ Y, (f.group v).Closed M δ μ Y → xs ∈ Y i := by
  rw [Headers.read]
  exact a.member (h v) i xs

end Family
end Silmaril.Logic.Lem.Indreln.Source.Sized
