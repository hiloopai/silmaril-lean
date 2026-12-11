module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Meaning

/-! # Qualified permutations as instances of the recursive family equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
open Core

variable {D : TypeModel} {F : Fragment} {n k : Nat} {S : Signature n k} {p : Prefix n}

namespace Orders
variable (a : Orders S p)

/-- Specialize each member and forward dictionaries in its own order.
Use the actual checked wrapper, including its rigid class goals. -/
def instances : Family.Instances a.publicSig.fragment (shared S p) :=
  fun i => (a.align i).wrapper (.fn i)

theorem table_eq (v : Model a.publicSig.fragment) :
    Family.table a.instances v = (shared S p).table (a.toShared v) :=
  funext fun δ => funext fun x =>
    congrFun (congrFun ((a.align x.1).wrapper_family v (.fn x.1)) δ) x.2

private theorem reassemble (v : Model S.fragment) : S.model (S.table v) = v := by
  funext σ c; cases c; rfl

/-- The two permutations lose no information about any assignment or
dictionary. This inverse is specific to the bijective case. -/
def tableEquiv : Model a.publicSig.fragment ≃ ((δ : TyEnv n) → Table (shared S p) δ Id) where
  toFun := Family.table a.instances
  invFun f := a.toPublic ((shared S p).model f)
  left_inv v := by simp only [table_eq, reassemble, toPublic_shared]
  right_inv f := by simp only [table_eq, toShared_public]; rfl

variable (u : Bodies F (shared S p))

theorem family_iff (M : Model F) (v : Model a.publicSig.fragment) :
    Family.solutions a.instances u ⟨D, M⟩ v ↔ solutions u ⟨D, M⟩ (a.toShared v) := by
  unfold Family.solutions solutions
  rw [table_eq]

theorem family_targets_iff (N : Model (F.sum a.publicSig.fragment)) :
    ClosedTargets (Family.sides a.instances u) N ↔ ClosedTargets (a.sides u) N := by
  rw [Family.targets_iff, a.targets_iff, family_iff]

variable {u} {M : Model F}

/-- The public model is the one used by the qualified installer. -/
def familySolution (all : ∀ δ, Solution u M δ) : Family.Solution a.instances u M :=
  Family.ofTables a.instances all (a.toPublic (Solution.model all)) a.tableEquiv.injective
    (fun δ => congrFun (a.tableEquiv.apply_symm_apply (fun η => (all η).eval)) δ)

def pointwise (q : Family.Solution a.instances u M) (δ : TyEnv n) : Solution u M δ :=
  q.toInstance a.tableEquiv.surjective δ

theorem public_roundtrip (q : Family.Solution a.instances u M) :
    a.toPublic (Solution.model (a.pointwise q)) = q.model :=
  a.tableEquiv.symm_apply_apply q.model

end Orders

/-- Even when the equations have no unique solution, the family
relation has exactly the models of the original typed lexical rows. -/
theorem Origin.family_iff {w s info ps xs S p a} (o : Origin w s info ps xs S p a)
    (M : Model w.frag) (hd : M.reduct w.data = Data.model) (v : Model a.publicSig.fragment) :
    Family.solutions a.instances o.bodies ⟨D, M⟩ v ↔ o.relation ⟨D, M⟩ v := by
  rw [a.family_iff]
  exact forall_congr' fun δ => (o.equations_iff M δ hd _).symm

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified
