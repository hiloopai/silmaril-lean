module

public import Silmaril.Calculi.Forth.ToSSA.RoundTrip.Defs
public import Silmaril.Calculi.Forth.ToSSA.Thms
public import Silmaril.Calculi.Forth.Control.Thms

/-! Relate successful erased execution to λSSA's separate big-step rules. -/

public section
namespace Silmaril.Calculi.Forth.ToSSA.Proofs

open Typed Isotope Isotope.LambdaSSA.Semantics
variable {A N P T Φ : Type} {S : Spec A P T}

section Terms
variable {op : Erasure.Primitive (Except Fault) Φ A}

private theorem eval_ok {env e s v t} (h : Tm.Eval (succeeds op) env e s v t) :
    Erasure.term (.error .invalidOperand) op env e = .ok v := by
  induction h <;> simp_all [Erasure.term, succeeds] <;> first | rfl | assumption

private theorem bind_ok {X Y : Type} {x : Except Fault X} {f : X → Except Fault Y} {y}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ok_eval {env e v}
    (h : Erasure.term (.error .invalidOperand) op env e = .ok v) :
    Tm.Eval (succeeds op) env e () v () := by
  induction e generalizing env v with
  | var => cases h; exact .var
  | unit => cases h; exact .unit
  | op _ _ ih =>
    obtain ⟨_, ha, hb⟩ := bind_ok h
    exact .op (ih ha) hb
  | let₁ _ _ ih ig =>
    obtain ⟨_, ha, hb⟩ := bind_ok h
    exact .let₁ (ih ha) (ig hb)
  | pair _ _ ih ig =>
    obtain ⟨_, ha, hb⟩ := bind_ok h
    obtain ⟨_, hc, hd⟩ := bind_ok hb
    cases hd
    exact .pair (ih ha) (ig hc)
  | let₂ _ _ ih ig =>
    obtain ⟨z, ha, hb⟩ := bind_ok h
    cases z <;> try cases hb
    exact .let₂ (ih ha) (ig hb)
  | inl _ ih =>
    obtain ⟨_, ha, hb⟩ := bind_ok h
    cases hb
    exact .inl (ih ha)
  | inr _ ih =>
    obtain ⟨_, ha, hb⟩ := bind_ok h
    cases hb
    exact .inr (ih ha)
  | case _ _ _ ih il ir =>
    obtain ⟨z, ha, hb⟩ := bind_ok h
    cases z <;> try cases hb
    · exact .case_inl (ih ha) (il hb)
    · exact .case_inr (ih ha) (ir hb)
  | abort =>
    obtain ⟨_, _, hb⟩ := bind_ok h
    cases hb

theorem term_success_iff (env : Env A) (e : LambdaSSA.Tm Φ) (v : Value A) :
    Tm.Eval (succeeds op) env e () v () ↔
      Erasure.term (.error .invalidOperand) op env e = .ok v :=
  ⟨eval_ok, ok_eval⟩

theorem partial_exact (env : Env A) :
    Control.Exact (Effects.graph (Control.handler env (partialOp op))) env (succeeds op) := by
  have eq : (fun p a s b t => partialOp op p a s = some (b, t)) = succeeds op := by
    funext p a s b t
    simp only [partialOp, succeeds]
    cases op p a <;> simp [Except.toOption]
  rw [← eq]
  exact Control.handler_exact _

end Terms

variable {M : Machine A N P} {ws : Code A N P} {i o : Shape T}
  {h : Handler S (Except Fault)} {instr : Erasure.Primitive (Except Fault) (Op S) A}

theorem ssa_eval_iff (f : Finite S M.dict ws i o) (hm : ModelsExcept M h)
    (compat : Compatible M.test h instr) (x : Stack S i) (env : Env A) (he : env 0 = encode x)
    (v : Value A) :
    Tm.Eval (succeeds instr) env (compile f) () v () ↔
      ∃ ys, Eval M ⟨ws, x.val, []⟩ (.ok ys) ∧ v = pack ys := by
  rw [term_success_iff, ToSSA.agreement _ f compat x env he]
  have e := eval_except f hm x
  constructor
  · intro hv
    cases hy : f.denote M.test h x <;> rw [hy] at hv e
    · cases hv
    · exact ⟨_, e, (Except.ok.inj hv).symm⟩
  · rintro ⟨ys, hys, rfl⟩
    rw [← ToSSA.execute_eq (.error .invalidOperand) f compat x]
    exact (ToSSA.eval_except_iff _ f hm compat x _).mp hys

theorem roundTrip_iff (f : Finite S M.dict ws i o) (hm : ModelsExcept M h)
    (compat : Compatible M.test h instr) (x : Stack S i) {env : Env A} {rel}
    (hr : Control.Exact rel env (succeeds instr)) (xs : List (Control.Cell A)) (out : Control.Store A Unit) :
    Effects.Exec Control.rules rel (.start (roundTrip f) (.val (encode x) :: xs) ()) (.ok out) ↔
      ∃ ys, Eval M ⟨ws, x.val, []⟩ (.ok ys) ∧ out = ⟨.jump 0 (pack ys) :: xs, ()⟩ := by
  rw [roundTrip, Control.entry_iff hr]
  constructor
  · rintro ⟨k, v, ⟨⟩, hv, rfl⟩
    cases hv with
    | br ev =>
      obtain ⟨ys, hys, rfl⟩ := (ssa_eval_iff f hm compat x _ rfl v).mp ev
      exact ⟨ys, hys, rfl⟩
  · rintro ⟨ys, hys, rfl⟩
    exact ⟨0, pack ys, (), .br ((ssa_eval_iff f hm compat x _ rfl _).mpr ⟨ys, hys, rfl⟩), rfl⟩

end Silmaril.Calculi.Forth.ToSSA.Proofs
