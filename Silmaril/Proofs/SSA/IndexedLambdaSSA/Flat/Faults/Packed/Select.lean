module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Route

/-! # The native decoder selects the corresponding row for both finite observations -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed

open Silmaril.Isotope LambdaSSA LambdaSSA.Region LambdaSSA.FiniteCFG
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed (rows)
open LambdaSSA.Semantics (Env extend)
open SyntacticCategory (iterationBody iterationDispatch)

universe u v w x
variable {τ : Type u} {Φ : Type v} {α : Type w} {σ : Type x}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {faults : Φ → Value α → σ → σ → Prop} {env : Env α} {s t : σ} {a z : Value α}

private def Sees (instr : Φ → Value α → σ → Value α → σ → Prop)
    (faults : Φ → Value α → σ → σ → Prop) (s t : σ) (out : Option (Nat × Value α))
    (env : Env α) (body : Region Φ) : Prop :=
  match out with
  | some (j, v) => Semantics.Region.Eval instr env body s j v t
  | none => Semantics.Region.Fault instr faults env body s t

variable {o : Option (Nat × Value α)}
local notation "sees" => Sees instr faults s t o

private theorem skip {k : Nat → Region Φ} {i : Nat} {tmp : Value α} :
    sees (extend (extend env tmp) a) (liftLSubstVars k i) ↔ sees (extend env a) (k i) := by
  cases o with
  | none => exact Semantics.Region.Fault.renameVars_iff (Semantics.extend_rename (fun _ => rfl) a)
  | some => exact Semantics.Region.Eval.renameVars_iff (Semantics.extend_rename (fun _ => rfl) a)

private theorem left (l r : Region Φ) :
    sees (extend env (.inl a)) (.case (.var 0) l r) ↔ sees (extend (extend env (.inl a)) a) l := by
  cases o <;> constructor
  all_goals first
    | exact fun h => .case_inl .var h
    | intro h
      cases h <;> first | cases ‹Semantics.Tm.Fault ..› | cases ‹Semantics.Tm.Eval ..›
      assumption

private theorem right (l r : Region Φ) :
    sees (extend env (.inr a)) (.case (.var 0) l r) ↔ sees (extend (extend env (.inr a)) a) r := by
  cases o <;> constructor
  all_goals first
    | exact fun h => .case_inr .var h
    | intro h
      cases h <;> first | cases ‹Semantics.Tm.Fault ..› | cases ‹Semantics.Tm.Eval ..›
      assumption

private theorem select (L : LCtx τ) {i : Nat} (hi : i < L.length) (k : Nat → Region Φ) :
    sees (extend env (packedExitValue i a)) ((unpackExits L).lsubst k) ↔
      sees (extend (extend env (packedExitValue i a)) a) (k i) := by
  induction L generalizing i k env with
  | nil => simp at hi
  | cons A L ih =>
    cases i with
    | zero =>
      change sees (extend env (.inl a)) (.case (.var 0) (compLSubst labelId k 0) _) ↔ _
      rw [compLSubst_id_left, left]; rfl
    | succ i =>
      rw [unpackExits, packedExitValue, Region.lsubst, lsubst_renameLabels, right,
        ih (Nat.lt_of_succ_lt_succ hi)]
      exact skip

variable [TypeFormers τ] [HasTy Φ τ] {b e n j : Nat}
  {β : BoundCtx τ n} {R : Fin b → τ} {D : Fin e → τ} {h : LambdaSSA.FiniteCFG Φ b e n}

private theorem row (typed : h.HasType β R D) (i : Fin b) :
    sees (extend env (packedExitValue i.val a)) (rows typed 0) ↔
      sees (extend env a) (iterationBody (routedFlat b (h.block i))) := by
  let k := compLSubst (blockFamily typed).val (routeFamily (List.ofFn R) (List.ofFn D) β.toList).val
  let ret : Nat → Region Φ := fun _ => iterationDispatch
  have lift : liftLSubstVars ret = ret := rfl
  change sees _ (((unpackExits (List.ofFn R)).lsubst (liftLSubstVars k)).lsubst ret) ↔ _
  have ki : k i.val = routedFlat b (h.block i) := by
    simp only [k, compLSubst, blockFamily, ContinuationFamily.ofTyped, dite_eq_left i.isLt,
      routeFamily, List.length_ofFn, liftLSubstVars_routeExit, routedFlat]
  rw [lsubst_comp, ← lift, compLSubst_liftVars, select _ (by simp), skip]
  simp only [compLSubst, ki, lift, ret, iterationBody]

theorem row_eval (typed : h.HasType β R D) (i : Fin b) :
    Semantics.Region.Eval instr (extend env (packedExitValue i.val a)) (rows typed 0) s j z t ↔
      ∃ l v, Semantics.Region.Eval instr (extend env a) (h.block i).erase s l v t ∧
        (if l < b then j = 0 ∧ z = packedExitValue l v
         else j = 1 ∧ z = packedExitValue (l - b) v) :=
  (row (o := some (j, z)) (faults := fun _ _ _ _ => False) typed i).trans (body_eval _)

theorem row_fault (typed : h.HasType β R D) (i : Fin b) :
    Semantics.Region.Fault instr faults (extend env (packedExitValue i.val a)) (rows typed 0) s t ↔
      Semantics.Region.Fault instr faults (extend env a) (h.block i).erase s t :=
  (row (o := none) typed i).trans (body_fault _)

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed
