module

public import Silmaril.Calculi.ForspElgot.ITree.Defs
public import Silmaril.Calculi.ForspElgot.Thms

/-! # The actual tree and its interpretations -/

public section
namespace Silmaril.Calculi.ForspElgot.Proofs

open Forsp Elgot
open ITree.Interpret (fold)

universe u

variable {S D P W : Type} [DecidableEq S] (rules : Rules S W)

omit [DecidableEq S] in
private theorem classify_tree (r : ListResult S D P W) :
    ForspITree.classify r = classify r := by cases r <;> rfl

variable {m : Type → Type u} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (h : HandlerM m S D P (Env S D P) (Stack S D P) W)

private theorem fold_body (c : ListConfig S D P W) :
    fold (eventHandler h) (ForspITree.body rules c) = body rules h c := by
  unfold ForspITree.body body stepM
  split <;> simp [*, classify_tree, eventHandler]

theorem fold_denote (c : ListConfig S D P W) :
    fold (eventHandler h) (ForspITree.denote rules c) = denoteConfig rules h c := by
  change fold (eventHandler h) (iter (ForspITree.body rules) c) = _
  rw [ITree.Interpret.fold_iter]
  simp only [fold_body, denoteConfig]

theorem denoteConfig_request (c : ListConfig S D P W) :
    denoteConfig rules request c = ForspITree.denote rules c := by
  have trigger : @eventHandler S D P W _ request = @ITree.trigger (ForspITree.Event S D P W) := by
    funext R e
    cases e
    rfl
  rw [← fold_denote, trigger, ITree.Interpret.fold_self]

end Silmaril.Calculi.ForspElgot.Proofs
