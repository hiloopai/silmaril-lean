module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Thms

/-! # Exact requirements, weakening and the joint target equations -/

public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
open Core Indreln.Binders
open Classes (Requirement Backend)

variable {n k d : Nat} {F : Fragment} {T : TypeModel}

theorem exact_of_requirements {Γ : Ctx n d} {a : Ty n} (B : Backend F) (t : Term (Classes.source F) Γ a)
    {qs : Needs n} (h : B.requirements t = some qs) : Exact B.data B.instances t qs :=
  Proofs.exact_of_requirements B t h

theorem mem_union (uses : Fin k → Needs n) (r : Requirement n) : r ∈ union uses ↔ ∃ i, r ∈ uses i := by
  rw [union, (Classes.Adapter.orderedRequirements_perm _).mem_iff, List.mem_eraseDups]
  simp [List.mem_flatten, List.mem_ofFn]

/-- Enlarging the partial dictionary assignment preserves existing derivations,
including through factory prerequisites and under lambdas. -/
theorem weaken {δ : TyEnv n} {M : @Model T F} {xs ys : Classes.Values T δ}
    (ext : ∀ p v, xs p = some v → ys p = some v)
    {rs : List (Classes.Entry F)} {Γ : Ctx n d} {a : Ty n} {u : Term (Classes.source F) Γ a}
    {ρ v} (h : Classes.Denotes M rs δ xs u ρ v) : Classes.Denotes M rs δ ys u ρ v :=
  Proofs.weaken ext h

/-- Directly restoring a qualified call requires *every* callee key
at a rigid assignment. Extra factory entries cannot fill an absent key. -/
theorem direct_iff {δ : TyEnv n} (M : @Model T F)
    (caller callee : Prefix n) (b : Ty n) (c : F.Const (callee.scheme b).lower)
    (rs : List (Classes.Entry F)) (ds : Env δ caller.domains) :
    (∃ v, Classes.Denotes M rs δ (caller.bindings.values ds)
      (.global (⟨_, .qualified (callee.scheme b) c, Ty.param⟩ : Ref (Classes.source F) n)) (emptyEnv δ) v) ↔
      callee.needs ⊆ caller.needs :=
  Proofs.direct_iff caller callee b c rs ds

variable (S : Signature n k) (qs : Needs n) (ps : Fin k → Prefix n) (cover : ∀ i, qs ⊆ (ps i).needs)

theorem present (r : Requirement n) : (places qs r).isSome ↔ r ∈ qs := Proofs.present qs r

theorem projection_key (p : Prefix n) (h : qs ⊆ p.needs) (j : Fin qs.length) :
    p.needs.get ((projection p h) j).val = qs.get j :=
  List.getElem_idxOf _

theorem projection_values {δ : TyEnv n} (p : Prefix n) (h : qs ⊆ p.needs)
    (ds : @Env _ _ T δ p.domains) (r : Requirement n) (hr : r ∈ qs) :
    (places qs).values ((projection p h).pull ds) r = p.bindings.values ds r :=
  Proofs.projection_values qs p h ds r hr

theorem forward (W : @Model T (worker S qs).fragment) (δ : TyEnv n) (i : Fin k)
    (ds : Env δ (ps i).domains) :
    Curried.uncurry δ (ps i).domains (ctx S i) (publish S qs ps cover W _ (.fn i) δ) ds =
      localValues S qs ((worker S qs).table W δ) ((projection (ps i) (cover i)).pull ds) i :=
  Proofs.forward S qs ps cover W δ i ds

theorem targets {G : Fragment} (a : Family.Instances G (exports S ps))
    (u : Bodies F (worker S qs)) (M : @Model T F) (W : Model (worker S qs).fragment)
    (V : Model G) :
    ClosedTargets (sides S qs ps cover a u) ((M.sum W).sum V) ↔
      solutions u ⟨T, M⟩ W ∧ Family.table a V = (exports S ps).table (publish S qs ps cover W) :=
  Proofs.targets S qs ps cover a u M W V

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual
