module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Order
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Equations

/-! # Dictionary forwarding and target equations at the exported schemes -/

public section
namespace Silmaril.Logic.Lem
open Core Indreln.Binders

variable {T : TypeModel} {F : Fragment}

theorem CrossTarget.Order.Alignment.wrapper_family {q p : Classes.Qualified}
    (a : CrossTarget.Order.Alignment q p) (M : @Model T F) (c : F.Const q.lower) :
    (a.wrapper c).value M = a.families (M _ c) :=
  CrossTarget.Order.Alignment.Proofs.wrapper_family a M c

namespace Recursion.HigherOrder.Mutual.Qualified
variable {n k : Nat} {S : Signature n k} {p : Prefix n}

theorem Prefix.values (p : Prefix n) (b : Ty n) {δ : TyEnv n} (ds : @Env _ _ T δ p.domains) :
    p.bindings.values ds = (p.scheme b).arguments ds :=
  Proofs.values p b ds

theorem eval_close (M : @Model T F) (δ : TyEnv n) (i : Fin k)
    (u : Term F (under (ctx S) p.domains) (ctx S i))
    (f : Table (shared S p) δ Id) (ds : Env δ p.domains) :
    Curried.uncurry δ p.domains (ctx S i) ((close S p i u).eval M δ (env f)) ds =
      u.eval M δ (extend (locals S p f ds) ds) :=
  Proofs.close M δ i u f ds

namespace Orders
variable (a : Orders S p)

theorem toShared_public (N : @Model T (shared S p).fragment) : a.toShared (a.toPublic N) = N := by
  funext s c; cases c with
  | fn i => exact (a.align i).families.apply_symm_apply _

theorem toPublic_shared (N : @Model T a.publicSig.fragment) : a.toPublic (a.toShared N) = N := by
  funext s c; cases c with
  | fn i => exact (a.align i).families.symm_apply_apply _

/-- Every occurrence of member i receives the current dictionaries in
i's own order, even at assignments that identify two carriers. -/
theorem forward (N : @Model T a.publicSig.fragment) (δ : TyEnv n) (ds : Env δ p.domains) (i : Fin k) :
    locals S p ((shared S p).table (a.toShared N) δ) ds i =
      ((a.align i).body ▸ (a.spec i).invoke N δ (.fn i) (Ty.param ∘ (a.align i).params)
        ((a.align i).arguments Ty.param (Val δ) ds) : Val δ (p.scheme (ctx S i)).plain.body) := by
  have h := (a.align i).eval_wrapper N (.fn i) δ ds
  erw [(a.align i).wrapper_family] at h
  exact h

theorem targets_iff (u : Bodies F (shared S p)) (N : @Model T (F.sum a.publicSig.fragment)) :
    ClosedTargets (a.sides u) N ↔ solutions u ⟨T, N.reduct Hom.left⟩ (a.toShared (N.reduct Hom.right)) :=
  Proofs.targets a u N

theorem targets_unique {u : Bodies F (shared S p)} (N : @Model T (F.sum a.publicSig.fragment))
    (v : ∀ δ, Solution u (N.reduct Hom.left) δ) :
    ClosedTargets (a.sides u) N ↔ N.reduct Hom.right = a.toPublic (Solution.model v) := by
  rw [a.targets_iff, Solution.model_iff v]
  exact ⟨fun e => (a.toPublic_shared _).symm.trans (congrArg a.toPublic e),
    fun e => e.symm ▸ a.toShared_public _⟩

theorem realizes {u : Bodies F (shared S p)} {M : @Model T F} (v : ∀ δ, Solution u M δ) :
    ClosedTargets (a.sides u) (M.sum (a.toPublic (Solution.model v))) :=
  (a.targets_unique (M.sum (a.toPublic (Solution.model v))) v).mpr rfl

end Orders
end Recursion.HigherOrder.Mutual.Qualified
end Silmaril.Logic.Lem
