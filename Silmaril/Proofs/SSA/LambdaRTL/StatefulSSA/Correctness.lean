module

public import Silmaril.SSA.LambdaRTL.StatefulSSA.Defs
import Silmaril.SSA.LambdaRTL.CFG.Thms

public section

namespace Silmaril.SSA.LambdaRTL.StatefulSSA.Proofs

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open Silmaril.Isotope.LambdaSSA.Semantics.Tm (Eval)
open Silmaril.Isotope.LambdaSSA.Semantics.Region (Follow)
open CFG.Cyclic (Transfer)

variable {V K F α : Type} [DecidableEq V] (m : Model F Option α)

private theorem evalValue (a : Val V) (env : Env α) (σ : V → α) :
    Eval (step m) env (value a) σ (.atom (a.eval m σ)) σ := by
  induction a with
  | var => exact .op .unit rfl
  | unit => exact .op .unit rfl
  | pair _ _ l r => exact .op (.pair l r) rfl

private theorem evalOperand (env : Env α) {o : Op V F} {σ : V → α} {v : α}
    (h : o.eval m σ = some v) : Eval (step m) env (operand o) σ (.atom v) σ := by
  cases o with
  | val a => cases h; exact evalValue m a env σ
  | inl a => cases h; exact .op (evalValue m a env σ) rfl
  | inr a => cases h; exact .op (evalValue m a env σ) rfl
  | app f a | abort a =>
      simp only [Op.eval] at h
      exact .op (evalValue m a env σ) (by simp [step, runInstr, h])

variable [DecidableEq K]

abbrev Runs (env : Env α) (c : Code V F) (σ : V → α)
    (exit : K → Nat) (out : Transfer V K α) : Prop :=
  Silmaril.Isotope.LambdaSSA.Semantics.Region.Eval (step m) env c σ
    (exit out.1) (.atom out.2.1) out.2.2

theorem region_eval (env : Env α) (exit : K → Nat) {r : Region V K F} {σ : V → α}
    {out : Transfer V K α} (h : r.evalRTL m σ = some out) :
    Runs m env (region exit r) σ exit out := by
  induction r generalizing env exit σ out with
  | br k a => cases h; exact .br (evalValue m a env σ)
  | let1 x o r ih =>
      obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp h
      exact .let₁ (.op (evalOperand m env ha) rfl) (ih _ _ hr)
  | let2 x y o r ih =>
      obtain ⟨⟨a, b⟩, hab, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, hp⟩ := Option.bind_eq_some_iff.mp hab
      exact .let₂ (va := .atom a) (vb := .atom b) (s₁ := σ)
        (.op (evalOperand m env hv) (by simp [step, runInstr, hp]))
        (.let₁ (.op .var rfl) (.let₁ (.op .var rfl) (ih _ _ hr)))
  | case o x r y s il ir =>
      obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v, hv, hs⟩ := Option.bind_eq_some_iff.mp hd
      cases d with
      | inl a =>
          exact .case_inl (va := .atom a) (s₁ := σ)
            (.op (evalOperand m env hv) (by simp [step, runInstr, hs]))
            (.let₁ (.op .var rfl) (il _ _ ht))
      | inr b =>
          exact .case_inr (va := .atom b) (s₁ := σ)
            (.op (evalOperand m env hv) (by simp [step, runInstr, hs]))
            (.let₁ (.op .var rfl) (ir _ _ ht))
  | join r k x t ir it =>
      obtain ⟨⟨j, a, τ⟩, he, ht⟩ := Option.bind_eq_some_iff.mp h
      refine .cfg (ir env _ he) ?_
      by_cases hit : j = k
      · simp only [hit, ↓reduceIte] at ht ⊢
        refine .step (by decide) (.let₁ (.op .var rfl) (it _ _ ht)) ?_
        exact .exit (Nat.succ_le_succ (Nat.zero_le _))
      · simp only [hit, ↓reduceIte] at ht ⊢
        cases ht
        exact .exit (Nat.succ_le_succ (Nat.zero_le _))

omit [DecidableEq V] in
private theorem resolve_lookup (exit : K → Nat) (k : K) (bs : List (K × CFG.Block V K F)) :
    match bs.lookup k with
    | none => resolve exit k bs = exit k + bs.length
    | some b => ∃ h : resolve exit k bs < bs.length, bs[resolve exit k bs].2 = b := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
      obtain ⟨j, body⟩ := hd
      by_cases h : k = j
      · simp [List.lookup, resolve, h]
      · have neq : (k == j) = false := by simp [h]
        cases hx : tl.lookup k with
        | none =>
            simp [List.lookup, resolve, h, neq, hx] at ih ⊢
            omega
        | some b => simpa [List.lookup, resolve, h, neq, hx] using ih

private theorem follow_eval (env : Env α) (exit : K → Nat) (bs : List (K × CFG.Block V K F))
    {a b : Transfer V K α} {fuel : Nat}
    (h : CFG.Cyclic.runFromFuel m bs fuel a = some b) :
    Follow (step m) env (blocks exit bs)
      (resolve exit a.1 bs) (.atom a.2.1) a.2.2 (exit b.1) (.atom b.2.1) b.2.2 := by
  induction fuel generalizing a with
  | zero => cases h
  | succ n ih =>
      have link := resolve_lookup exit a.1 bs
      simp only [CFG.Cyclic.runFromFuel, CFG.Cyclic.step] at h
      cases hx : bs.lookup a.1 with
      | none =>
          rw [hx] at h link
          cases h
          rw [link]
          simpa using (Follow.exit (instr := step m) (env := env) (blocks := blocks exit bs)
            (value := .atom b.2.1) (s := b.2.2) (Nat.le_add_left bs.length (exit b.1)))
      | some block =>
          simp only [hx, CFG.Body.exec_eq_evalRTL] at h
          rw [hx] at link
          obtain ⟨inside, found⟩ := link
          cases he : block.body.toRegion.evalRTL m (upd a.2.2 block.param a.2.1) with
          | none => simp [he] at h
          | some next =>
              rw [he] at h
              refine .step inside ?_ (ih (a := next) h)
              simp only [blocks, Fin.getElem_fin, found]
              exact .let₁ (.op .var rfl) (region_eval m _ _ he)

theorem graph_eval (env : Env α) (exit : K → Nat) {g : CFG V K F} {σ : V → α}
    {fuel : Nat} {out : Transfer V K α} (h : CFG.Cyclic.runFuel m g fuel σ = some out) :
    Runs m env (graph exit g) σ exit out := by
  rw [CFG.Cyclic.runFuel, CFG.Body.exec_eq_evalRTL] at h
  obtain ⟨a, he, hf⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, eq⟩ := Option.bind_eq_some_iff.mp he
  cases eq
  exact .cfg (region_eval m env _ hb) (follow_eval m env exit g.blocks hf)

end Silmaril.SSA.LambdaRTL.StatefulSSA.Proofs
