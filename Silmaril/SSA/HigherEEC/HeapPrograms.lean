module

public import Silmaril.SSA.HigherEEC.HeapTerms
public import Silmaril.SSA.HeapLocal.Allocation.Defs

/-! # Executing a loop supplied as a higher-order value -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory
open _root_.SSA (NomSepAlg Sig)
open HeapSlice (Family Hom pts)
open HeapLocal

noncomputable section

variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  (X : Family A H) {S : Sig} (I : _root_.SSA.EEC.Interp S (heapModel X)) (p q : Ports S.Base)

/-- Supply a semantic procedure as a value without capturing a live resource. -/
def stored (f : vt I p.payload → Action X true (vt I q.payload)) :
    vt I (.hom p.returns q.returns) :=
  (indexedProcedure (heapDirect X true) (p.ret I) (q.ret I) Unit).symm (↾fun z => f z.2) ()

/-- Run the procedure variable on the incoming returner. It can either
exit to q or reenter p. The term has no constants or primitives. -/
def runStored : Term (noConstants S) (.hom p.returns (.sum q.returns p.returns))
    (.hom p.returns q.returns) := .iter p q .id

theorem stored_call (f : vt I p.payload → Action X true (vt I q.payload)) (i : vt I p.payload) :
    heapRet X I (emptyEnv I) p q .id (stored X I p q f, i) = f i := by
  let e := indexedProcedure (heapDirect X true) (p.ret I) (q.ret I) Unit
  let g := e.symm (↾fun z => f z.2)
  exact _root_.SSA.TypeModel.congr_app ((indexedProcedure_reidx (heapDirect X true)
    (p.ret I) (q.ret I) g (𝟙 _)).symm.trans (e.apply_symm_apply _)) ((), i)

theorem runStored_apply (f : vt I p.payload → Action X true (vt I q.payload ⊕ vt I p.payload))
    (i : vt I p.payload) :
    heapRet X I (emptyEnv I) p q (runStored p q) (stored X I p (.branch q p) f, i) = loop X f i := by
  rw [runStored, heapRet_iter]
  exact congrArg (fun g => loop X g i) (funext (stored_call X I p (.branch q p) f))

/-- Run an arbitrary endocommand n times. -/
def countdown (k : K X X) : ℕ → Action X true (PUnit ⊕ ℕ)
  | 0 => put X true (.inl .unit)
  | n + 1 => kc k (put X true (.inr n))

theorem countdown_zero (k : K X X) : loop X (countdown X k) 0 = put X true .unit := by
  rw [loop_fix, countdown, put_feed]
  rfl

theorem countdown_succ (k : K X X) (n : ℕ) :
    loop X (countdown X k) (n + 1) = kc k (loop X (countdown X k) n) := by
  rw [loop_fix, countdown, feed, kc_assoc, put, ret_kc]
  rfl

namespace Cell

open _root_.SSA (Val Heap)

variable (A : Type) [DecidableEq A] [Infinite A] (u : ℕ → ℕ)

/-- Transform numeric contents and leave names alone. -/
def changeValue : Val A → Val A
  | .num n => .num (u n)
  | .name a => .name a

def argument : Hom (pts A) (HeapSlice.param (Val A) (pts A)) where
  toFun t := (changeValue A u t.2, t)
  map_smul π t := by rcases t with ⟨_, _ | _⟩ <;> rfl
  map_fp _ := rfl

/-- Write the new value using the local heap instruction. -/
def update : K (pts A) (pts A) :=
  (argument A u).comp (((HeapSlice.laws A (Heap A)).pureTensor (Val A) (pts A)).inv ≫ write A true)

theorem update_run (a : A) (v : Val A) :
    (update A u (a, v)).run = Out.ok ∅ (a, changeValue A u v) := rfl

end Cell
end
end Silmaril.SSA.HigherEEC.Structural
