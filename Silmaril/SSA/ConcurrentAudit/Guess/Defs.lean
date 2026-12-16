module

public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Thms

/-! Neel Krishnaswami's motivating example for named pool environments,
`notes/concurrent/model.md` §5.10. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.ConcurrentAudit.Guess

open Nom SepAlg SSA.Std
open scoped ProdAlg

noncomputable section

abbrev S := (model ℕ).sig
abbrev M := (model ℕ).Mt
abbrev F := SSA.Std.Fml ℕ
local instance : SepAlg (Tok ℕ F) := (inferInstance : NomSepAlg ℕ (Tok ℕ F)).toSepAlg
abbrev T := Tree S.R ℕ

/-- A quiet move vacates location 0 and occupies location 1.
It declares no fresh names and the initial knowledge omits 1. -/
def frames : Env ℕ (Heap ℕ) where
  Q := Bool
  frame q := if q then Heap.single 1 (.num 7) else Heap.single 0 (.num 5)
  move q B acc q' := q = false ∧ B = ∅ ∧ acc = true ∧ q' = true

instance : MulAction (FinPerm ℕ) frames.Q := (Nominal.discrete ℕ Bool).toMulAction

abbrev observer := frames.pool F ℕ
abbrev sys := Pool.sys M (thr ℕ).sem observer

/-- Both trees return the fresh name. The inhale has a unit witness. -/
abbrev addCell : S.Act := inhaleA .unit (ptF 0 (.num 0))

def before : T := Tree.node (newA' ℕ) fun x => Tree.node addCell fun _ => Tree.ret x
def after : T := Tree.node addCell fun _ => Tree.node (newA' ℕ) Tree.ret

/-- Main id 2, empty table, no run token. -/
def one (c : T) (h : Heap ℕ) : Pool.Cfg ℕ S (Heap ℕ) F ℕ :=
  .one .nil 2 (Tree.thrF c) (h, emp) none

/-- The final outbox contains a literal name and the cell acquired by inhale. -/
def done (x : ℕ) : Pool.Cfg ℕ S (Heap ℕ) F ℕ :=
  .oneRet .nil 2 x (Heap.single 0 (.num 0), emp) none

end
end SSA.ConcurrentAudit.Guess
