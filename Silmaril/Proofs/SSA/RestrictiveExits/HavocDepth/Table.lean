module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Cell

/-! Lift the twelve cases of `Cycles.HeapLaws` for the full original table. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {P Q F : CAssn (thr 𝔸) Γ} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {a b : Prop} {f g : Cmd 𝔸 ((model 𝔸).lab l)}

private theorem cell {l : Tm sig .pure Γ (.base .loc)} {w : Tm sig .pure Γ (.base .val)}
    (h : Here γ z (((liftA T (pt l w)).star .top).sat γ) s) :
    s.2.val ((I).val l γ) = some ((I).val w γ) := by
  obtain ⟨_, _, _, q, j⟩ := h
  exact Heap.join_val j.1.1 (val_of_pt q)

private theorem zval (γ : (I).env Γ) (a : (I).ty A) :
    (I).val (Γ := A :: Γ) (.var .z) (γ, a) = a := by simp [Model.val]; rfl

theorem heapLaw {r r' : CTm T Γ l .reg}
    (d : ax 𝔸 L r r' P) (h : Here γ z (P.sat γ) s) (n : Meter 𝔸) :
    test r γ n s = test r' γ n s := by
  cases d with
  | read l w r t =>
    have c := cell (h.map (t γ))
    have i : Same s (run false (act .read ((I).val l γ))) (pureC ((I).val w γ)) := by
      apply sing
      intro B x g
      change (B = ∅ ∧ s.2.val _ = some x ∧ _) ↔ _
      rw [c]
      exact and_congr_right fun _ => and_congr ⟨fun p => (Option.some.inj p).symm, fun p => congrArg some p.symm⟩ Iff.rfl
    rw [test_one]
    exact i.use (g := fun x => test r (γ, x) n) (test_wait ..) s .self
  | writeSame l w r t =>
    have c := cell (h.map (t γ))
    have i : Same s (run false (wr ((I).val l γ) ((I).val w γ))) (pureC ()) := by
      apply sing
      intro B x g
      simp only [wr, act, keep, Heap.mem_dom_of_eq_some c, set_eq_self c, true_and]
    simp only [test, update, id_eq, val_pair, test_wk (𝔸 := 𝔸)]
    exact i.use (g := fun _ => test r' γ n) (test_wait ..) s .self
  | writeWrite | writeFree =>
    simp only [test, update, id_eq, val_pair, (I).val_wk', test_wk (𝔸 := 𝔸)]
    rw [← seq_assoc, chain_run]
    first | rw [writes] | rw [eraseWrite]
    rfl
  | allocWrite v w r =>
    simp only [test, update, id_eq, tick, val_pair, zval (𝔸 := 𝔸), (I).val_wk', test_wk (𝔸 := 𝔸)]
    rw [combine (al _) (fun x => wr x _) (fun x _ => x) (fun x => test r (γ, x) (push {x} n)) false false, setAlloc]
    rfl
  | allocFree =>
    simp only [test, update, pop_push, tick, zval (𝔸 := 𝔸), test_wk (𝔸 := 𝔸)]
    rw [eraseAlloc _ _ h.heap, test_wait]
  | commute f g v u e e' r t =>
    obtain ⟨_, ⟨w, y, a, b, j⟩, _, i, _⟩ := (h.map (t γ)).split
    simp only [test, (I).val_wk', test_swap]
    exact exchange_updates (knows_val v h.1) (knows_val u h.1)
      (exchange h.heap a b j i) (exchange h.heap b a (join_comm j) i) (fun x y => test r ((γ, x), y))
  | allocNew w r =>
    simp only [test, fam_pt_new (𝔸 := 𝔸), test_wk (𝔸 := 𝔸)]
    change _ = seq (run false fresh) (fun x =>
      deposit (ptF x ((I).val w γ)) (fun _ => test r (γ, x)) n) s
    refine ((makeAlloc ((I).val w γ) (fun x => test r (γ, x) (push {x} n)) h.heap).symm).trans ?_
    apply Ans.congrBind
    rintro _ ⟨x, t⟩ _
    exact (congrFun (put_cell x ((I).val w γ) (test r (γ, x))) t).symm
  | freeExhale l r =>
    simp only [test, fam_ptAny_wk]
    exact (congrFun (drop_cell ((I).val l γ) (fun x => test r (γ, x))) s).symm
  | readObserve =>
    simp only [test, fam_pt_val]
    rw [read_eq]; rfl
  | writeHavoc =>
    simp only [test, update, id_eq, test_havoc, fam_ptAny_wk, val_pair, (I).val_wk',
      test_wk (𝔸 := 𝔸), cell_reset, havoc, ← free_eq (𝔸 := 𝔸)]
    rw [← seq_assoc, chain_run, eraseWrite]; rfl
  | havocFree =>
    simp only [test_havoc, test, update, fam_ptAny_wk, test_wk (𝔸 := 𝔸), cell_reset, pop_push]
    exact freeHavoc _ _ h.heap (test_wait ..)

end SSA.HeapTest.Depth
