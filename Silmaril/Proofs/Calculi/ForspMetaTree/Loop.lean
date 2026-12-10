module

public import Silmaril.Proofs.Calculi.ForspMetaTree.Blocks
public import Silmaril.Proofs.Calculi.ForspMetaTree.Iteration

/-! # Unbounded simulation for any complete Elgot monad -/

public section
namespace Silmaril.Calculi.ForspMetaTree.Proofs
open Forsp ForspMeta Elgot
open ForspElgot (body classify denoteConfig)

universe v
variable {S D P W : Type} [DecidableEq S] (g : Rules S W)
  {m : Type → Type v} [Monad m] (h : GuestHandler m S D P W)

omit [DecidableEq S] in
theorem expected (r : ListResult S D P W) :
    Meaning h (expect 0 self r) (pure (classify r)) := by
  cases r with
  | more c => exact .call c
  | done st => exact .ret (.ok st)
  | error e st => exact .ret (.error (e, st))

variable [LawfulMonad m]

theorem tick (c : ListConfig S D P W) :
    Meaning h (walk g Program.tick [.data (.result (.more c)), .data (.num 0), self])
      (body g h c) := by
  rw [walk_tick, body_eq]
  split <;> rename_i he <;> rw [he]
  · exact expected h _
  · exact .ask (fun a => expected h _)

variable [Iterate m] [LawfulElgotMonad m]

theorem joint (x : Joint S D P W) : Coupled (body g h x.1) (group g h (head x)) := by
  let xs := [Obj.data (.result (.more x.1)), .data (.num 0), self]
  have startTick : quiet g 2 (head x) = some (.inr (block Program.tick.object xs x.2)) := rfl
  rw [advance g h startTick, Sum.elim_inr]
  exact blocks g h xs x.2 Program.tick (tick g h x.1)

/-- Codiagonal removes the grouping, and uniformity on the two projections
removes the administrative frames. -/
theorem execute (c : ListConfig S D P W) :
    denoteConfig rules (forward g h) (start c) = encode <$> denoteConfig g h c := by
  unfold denoteConfig
  rw [← iter_partition_target _ inner]
  change iter (group g h) (start c) = _
  rw [congrFun (LawfulElgotMonad.fixpoint (group g h)) (start c), boot, pure_bind, Sum.elim_inr]
  exact iterSpan (body g h) (group g h) Prod.fst head encode (joint g h) (c, [])

end Silmaril.Calculi.ForspMetaTree.Proofs
