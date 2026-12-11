module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Compile
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Mutual.Descent

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Proofs
open Core
open HigherOrder.Mutual (ctx)
variable {n k : Nat} {F : Fragment} {S : Signature n k} {a : Ty n} {p : Positions S a}
  {T : TypeModel} (u : Branches F p) (D : Hom Data.fragment F) (L : Hom Lists.fragment F)
  (M : Model F) (hd : M.reduct D = Data.model) (hl : M.reduct L = Lists.model) (δ : TyEnv n)

include hd hl in
theorem body_eval (f : Env δ (ctx S)) (i : Fin k) :
    (u.bodies D L i).eval M δ f = (p i).diagonal fun xs => (p i).ignore (u.row M δ f i xs) := by
  unfold Branches.bodies
  rw [Ordered.dispatchAt_eval _ _ _ hd hl]
  apply congrArg
  funext xs
  cases xs with
  | nil =>
    exact ((p i).restore_eval M δ true _ f).trans
      (congrArg (p i).ignore (Ordered.weaken_eval M δ f (u.base i)))
  | cons x xs => exact (p i).restore_eval M δ true (u.step i) ((f.push x).push (a := .list a) xs)

include hd hl in
theorem targets_iff (Y : Model S.fragment) :
    ClosedTargets (HigherOrder.Mutual.sides (u.bodies D L)) (M.sum Y) ↔ u.Valid M Y := by
  rw [HigherOrder.Mutual.targets_iff]
  apply forall_congr'
  intro η
  let f : Env η (ctx S) := fun i => Y _ (.fn i) η
  have hit (i) (xs) : (p i).At xs ((u.bodies D L i).eval M η f) ((p i).ignore (u.row M η f i xs)) := by
    rw [body_eval _ _ _ _ hd hl]
    exact (p i).at_diagonal _ xs
  constructor
  · intro h i xs
    have eq : (u.bodies D L i).eval M η f = f i := funext fun x => congrFun h ⟨i, x⟩
    simpa only [eq, f] using hit i xs
  · rintro h
    funext x
    obtain ⟨i, x⟩ := x
    exact congrFun ((p i).at_ext fun ys => at_trans _ (hit i ys) (at_symm _ (h i ys))) x

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Proofs
