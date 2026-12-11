module

public import Silmaril.Calculi.ForspElgot.ITree.Defs
public import Silmaril.Calculi.ForspElgot.Thms
import Silmaril.Proofs.Calculi.ForspElgot.ITree

/-! # Weak-tree sequencing and interpretation in complete Elgot monads -/

public section
namespace Silmaril.Calculi.ForspElgot

open Forsp Elgot
open ITree.Interpret (fold)

universe u

variable {S D P W : Type} [DecidableEq S] (rules : Rules S W)

/-- The request handler recovers the independently defined weak tree. -/
theorem denoteConfig_request (c : ListConfig S D P W) :
    denoteConfig rules request c = ForspITree.denote rules c :=
  Proofs.denoteConfig_request rules c

theorem code_request (b : Obj S D P) :
    code rules request b = ForspITree.code rules b :=
  funext fun st => denoteConfig_request rules ⟨.code b, st, []⟩

/-- Concatenation composes the trees themselves, before interpreting requests. -/
theorem tree_append {xs : List (Obj S D P)} (hx : ForspTyped.Partial.Boundary rules.quote xs)
    (ys : List (Obj S D P)) (st : ListStore S D P W) :
    ForspITree.code rules (.list (xs ++ ys)) st =
      ITree.bind (ForspITree.code rules (.list xs) st) (after (ForspITree.code rules (.list ys))) := by
  simp only [← code_request]
  exact code_append rules request hx ys st

theorem tree_save (c : ListConfig S D P W) (rest : Obj S D P) (env : Env S D P)
    (k : List (Obj S D P × Env S D P)) :
    ForspITree.denote rules (c.save ((rest, env) :: k)) =
      ITree.bind (ForspITree.denote rules c)
        (after (fun st => ForspITree.denote rules ⟨.code rest, { st with env }, k⟩)) := by
  simp only [← denoteConfig_request]
  exact denoteConfig_save rules request c rest env k

variable {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (h : HandlerM m S D P (Env S D P) (Stack S D P) W)

omit [DecidableEq S] in
theorem fold_request : (foldHom h).handler request = h := by
  funext p st
  exact ITree.Interpret.fold_trigger (E := ForspITree.Event S D P W) (m := m)
    (eventHandler h) (.prim p st)

/-- The independent event fold and the direct interpreter agree even for
infinite trees. This uses the target's chosen iteration throughout. -/
theorem fold_denote (c : ListConfig S D P W) :
    fold (eventHandler h) (ForspITree.denote rules c) = denoteConfig rules h c :=
  Proofs.fold_denote rules h c

theorem fold_denoteValue (expr : Obj S D P) (st : ListStore S D P W) :
    fold (eventHandler h)
      (ForspITree.denote rules ⟨.code expr, st, []⟩ >>= pure ∘ valueResult) =
      (denoteValue rules h expr).run.run st := by
  rw [ITree.Interpret.fold_map, fold_denote]
  rfl

/-- Tree equations transport to every handler. The request handler above
also witnesses the converse when testing against all targets. -/
theorem denoteConfig_eq_of_tree_eq {c d : ListConfig S D P W}
    (eq : ForspITree.denote rules c = ForspITree.denote rules d) :
    denoteConfig rules h c = denoteConfig rules h d := by
  rw [← fold_denote, ← fold_denote, eq]

end Silmaril.Calculi.ForspElgot
