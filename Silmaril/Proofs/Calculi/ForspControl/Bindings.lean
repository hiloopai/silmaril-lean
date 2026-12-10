module

public import Silmaril.Proofs.Calculi.ForspControl.Words

@[expose] public section
namespace Silmaril.Calculi.ForspControl.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Forsp (lookup)

variable {α Φ W : Type} {rel : Spec α Φ W} {input env : Env α} {instr : Instr α Φ W}
  {e : Bindings α Φ} {xs ys : Code α Φ} {s t : W} {d : Nat}

/-- The newest de Bruijn index occupies the highest bound level. -/
structure Context (input env : Env α) (d : Nat) (e : Bindings α Φ) : Prop where
  lib : Installed e
  bound : ∀ i, i < d → lookup (.slot (.var (d - (i + 1)))) e = some (box (env i))
  free : ∀ i, d ≤ i → input (i - d) = env i

theorem initial : Context input input 0 (library (Φ := Φ)) :=
  ⟨installed, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩

theorem Context.test (c : Context input env d e) (v : Object α Φ) :
    Context input env d (put e .test v) :=
  ⟨c.lib.put _ _, c.bound, c.free⟩

theorem Context.self (c : Context input env d e) (v : Object α Φ) :
    Context input env d (put e .self v) :=
  ⟨c.lib.put _ _, c.bound, c.free⟩

theorem Context.bind (c : Context input env d e) (v : Value α) :
    Context input (extend env v) (d + 1) (put e (.var d) (box v)) := by
  refine ⟨c.lib.put _ _, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simp [lookup, extend]
    | succ j =>
        have hj : j < d := by omega
        have ne : d - (j + 1) ≠ d := by omega
        simpa [lookup, put, extend, ne] using c.bound j hj
  · intro i hi
    cases i with
    | zero => omega
    | succ j => simpa [extend] using c.free j (by omega)

variable (H : Supports rel input instr)
include H

theorem getVar (c : Context input env d e) (i : Nat) :
    Prefix rel (variableCode d i) e xs s e (box (env i) :: xs) s := by
  unfold variableCode
  split
  · exact fetch H (c.lib.prim .push) (c.bound i ‹_›)
  · rw [← c.free i (by omega)]
    exact (data _).seq (op H (c.lib.prim .input) rfl)

theorem bind₁ (i : Installed e) {body : Code α Φ} {v : Value α}
    (hb : Prefix rel body (put e (.var d) (box v)) xs s (put e (.var d) (box v)) ys t) :
    Prefix rel (bindOne d body) e (box v :: xs) s e ys t :=
  runScope H i ((save H (i.prim .pop) (.var d) _).seq hb)

theorem bind₂ (i : Installed e) {body : Code α Φ} {v w : Value α}
    (hb : Prefix rel body (put (put e (.var d) (box v)) (.var (d + 1)) (box w)) xs s
      (put (put e (.var d) (box v)) (.var (d + 1)) (box w)) ys t) :
    Prefix rel (bindTwo d body) e (box (.pair v w) :: xs) s e ys t := by
  have unpack : Prefix rel [callOp .unpair] e (box (.pair v w) :: xs) s e
      (box v :: box w :: xs) s := op H (i.prim _) rfl
  exact runScope H i (((unpack.seq (save H (i.prim _) _ _)).seq
    (save H ((i.put _ _).prim _) _ _)).seq hb)

/-- Both the tag test and payload projection run in the lexical
environment captured before the call to `endif`. -/
theorem cases_eval (i : Installed e) {l r : Code α Φ} {v : Value α} (q : Bool)
    (hb : let e₁ := put e .test (box (if q then .inl v else .inr v))
          Prefix rel (if q then l else r) e₁ (box v :: xs) s e₁ ys t) :
    Prefix rel (casesOnSum l r) e (box (if q then .inl v else .inr v) :: xs) s e ys t := by
  let tag := box (Φ := Φ) (if q then .inl v else .inr v)
  let e₁ := put e .test tag
  have lib := i.put .test tag
  have get (tail : Code α Φ) :
      Prefix rel (push (.slot .test)) e₁ tail s e₁ (tag :: tail) s :=
    fetch H (lib.prim _) rfl
  have cond (tail : Code α Φ) : Prefix rel (push (.slot .test) ++ [callOp .isLeft])
      e₁ tail s e₁ (flag q :: tail) s :=
    (get tail).seq (op H (lib.prim _) (by cases q <;> rfl))
  have arg : Prefix rel (push (.slot .test) ++ [callOp .payload]) e₁ xs s e₁ (box v :: xs) s :=
    (get xs).seq (op H (lib.prim _) (by cases q <;> rfl))
  refine runScope H i ((save H (i.prim .pop) .test tag).seq (choose_eval (e'' := e₁) H lib cond ?_))
  cases q <;> exact arg.seq hb

end Silmaril.Calculi.ForspControl.Proofs
