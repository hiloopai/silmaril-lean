module

public import Silmaril.Machine.MemInterface.V2.Sail.Defs

/-! # Typing and execution of the V2 memory dialect -/

public section

namespace Silmaril.Proofs.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width readWord)
open Silmaril.Machine.MemInterface
open Silmaril.Machine.MemInterface.V2.Sail

/-- A well-typed source block lowers to a term of the declared result type. -/
theorem MemBlock.toLambdaSSA_hasType
    {cfg : V2.Config} {hAddr : 0 < cfg.addrSize} {Γ : List (Ty Width)} {out : Ty Width}
    {block : MemBlock cfg} (h : block.WellTyped cfg hAddr Γ out) :
    letI := MemOp.signature cfg hAddr
    Tm.HasType Γ (block.toLambdaSSA cfg) out := by
  let _ := MemOp.signature cfg hAddr
  induction block generalizing Γ with
  | yield _ => exact .var h
  | letLoad _ _ _ _ ih => exact .let₁ (.op (.var h.1)) (ih h.2)
  | letStore _ _ _ _ _ ih => exact .let₁ (.op (.pair (.var h.1) (.var h.2.1))) (ih h.2.2)
  | letFence _ _ ih => exact .let₁ (.op .unit) (ih h)

/-! ## Conversion round-trips -/

theorem u8ToBV_bvToU8 (b : BitVec 8) : u8ToBV (bvToU8 b) = b := rfl
theorem bvToU8_u8ToBV (u : UInt8) : bvToU8 (u8ToBV u) = u := rfl

/-! ## `instrMem` ↔ `MemOp.run` -/

/-- The LambdaSSA instruction relation `instrMem step op` is equivalent to the
shallow total run function `MemOp.run step op`.

When `MemOp.run` returns `some (result, s')`, there is a valid LambdaSSA
execution.  When `MemOp.run` returns `none` (bad argument shape or oracle
abort), `instrMem` is `False`. -/
theorem instrMem_iff (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (op : MemOp cfg) (arg : Value Atom) (s : σ)
    (result : Value Atom) (s' : σ) :
    instrMem cfg hAddr step op arg s result s' ↔
    MemOp.run cfg hAddr step op arg s = some (result, s') := by
  cases op with
  | load kind space =>
    simp only [instrMem, MemOp.run]
    constructor
    · rintro ⟨addr, r, hrw, hstep, hrresult⟩
      simp only [hrw, hstep, hrresult]
    · intro h
      rcases haddr : readWord ⟨cfg.addrSize, hAddr⟩ arg with _ | addr
      · simp [haddr] at h
      · simp only [haddr] at h
        rcases hread : step (.read 1 0 ⟨kind, addr, space⟩) s with ⟨reply, ns⟩
        simp only [hread] at h
        cases reply with
        | error e => simp at h
        | ok r    =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨addr, r, rfl, h.2 ▸ hread, h.1.symm⟩
  | store kind space =>
    simp only [instrMem, MemOp.run]
    constructor
    · rintro ⟨hrresult, addrVal, byteVal, addr, data, harg, hrwA, hrwD, hstep⟩
      subst harg hrresult
      simp [hrwA, hrwD, hstep]
    · intro h
      rcases arg with _ | _ | ⟨addrVal, byteVal⟩ | _ | _
      all_goals simp at h
      rcases hA : readWord ⟨cfg.addrSize, hAddr⟩ addrVal with _ | addr
      · simp [hA] at h
      · rcases hD : readWord w8 byteVal with _ | data
        · simp [hA, hD] at h
        · simp only [hA, hD] at h
          rcases hstep : step (.write 1 0 ⟨kind, addr, space⟩
                               (fun _ => bvToU8 data) Fin.elim0) s with ⟨reply, ns⟩
          simp only [hstep] at h
          cases reply with
          | error e => simp at h
          | ok u    =>
            cases u
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            exact ⟨h.1.symm, addrVal, byteVal, addr, data, rfl, hA, hD,
                   h.2 ▸ hstep⟩
  | fence k =>
    simp only [instrMem, MemOp.run]
    constructor
    · rintro ⟨rfl, rfl, hs⟩; simp [hs]
    · intro h
      rcases arg with _ | _ | _ | _ | _
      all_goals simp at h
      exact ⟨rfl, h.1.symm, h.2⟩

/-! ## `Tm.Eval` case lemmas -/

/-- `Tm.Eval` on `var i` reads the environment without advancing the state. -/
private theorem Eval_var_iff
    {α σ Φ} {instr : Φ → Value α → σ → Value α → σ → Prop}
    {env : Env α} {i : Nat} {s : σ} {v : Value α} {s' : σ} :
    Tm.Eval instr env (.var i) s v s' ↔ v = env i ∧ s' = s := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .var

/-- `Tm.Eval` on `unit` returns `Value.unit` without advancing the state. -/
private theorem Eval_unit_iff
    {α σ Φ} {instr : Φ → Value α → σ → Value α → σ → Prop}
    {env : Env α} {s : σ} {v : Value α} {s' : σ} :
    Tm.Eval instr env .unit s v s' ↔ v = .unit ∧ s' = s := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .unit

/-- A store reads both operands from the same environment. -/
private theorem Eval_pair_var_var_iff
    {α σ Φ} {instr : Φ → Value α → σ → Value α → σ → Prop}
    {env : Env α} {ai di : Nat} {s s' : σ} {v : Value α} :
    Tm.Eval instr env (.pair (.var ai) (.var di)) s v s' ↔
      v = .pair (env ai) (env di) ∧ s' = s := by
  constructor
  · intro h
    cases h with
    | pair hl hr => cases hl; cases hr; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .pair .var .var

/-- All three memory bindings have a pure operand and thread the state
through the instruction before extending the environment. -/
private theorem eval_binding_iff
    {cfg : V2.Config} {hAddr : 0 < cfg.addrSize} {σ : Type}
    {step : MemStep cfg σ} {env : Env Atom} {op : MemOp cfg}
    {a : Tm (MemOp cfg)} {arg : Value Atom} {rest : MemBlock cfg}
    {s s' : σ} {result : Value Atom}
    (operand : ∀ v t, Tm.Eval (instrMem cfg hAddr step) env a s v t ↔ v = arg ∧ t = s)
    (ih : ∀ env t, Tm.Eval (instrMem cfg hAddr step) env (rest.toLambdaSSA cfg) t result s' ↔
      rest.denote cfg hAddr step env t = some (result, s')) :
    Tm.Eval (instrMem cfg hAddr step) env (.let₁ (.op op a) (rest.toLambdaSSA cfg))
      s result s' ↔
    (match MemOp.run cfg hAddr step op arg s with
      | none => none
      | some (v, t) => rest.denote cfg hAddr step (extend env v) t) = some (result, s') := by
  constructor
  · intro h
    cases h with
    | let₁ head tail =>
      cases head with
      | op ha hi =>
        obtain ⟨rfl, rfl⟩ := (operand _ _).mp ha
        rw [instrMem_iff] at hi
        rw [hi]
        exact (ih _ _).mp tail
  · intro h
    cases hrun : MemOp.run cfg hAddr step op arg s with
    | none => simp [hrun] at h
    | some p =>
      obtain ⟨v, t⟩ := p
      simp only [hrun] at h
      exact .let₁ (.op ((operand arg s).mpr ⟨rfl, rfl⟩)
        ((instrMem_iff cfg hAddr step op arg s v t).mpr hrun)) ((ih _ _).mpr h)

/-! ## Block embedding correctness -/

/-- Evaluating the LambdaSSA lowering of a `MemBlock` via `Tm.Eval instrMem`
is equivalent to running the block's sequential shallow denotation.

Induction on the block structure uses `instrMem_iff` to exchange
`instrMem` applications for `MemOp.run` calls at each `op` node. -/
theorem MemBlock.toLambdaSSA_eval_iff
    (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (env : Env Atom) (block : MemBlock cfg)
    (s : σ) (result : Value Atom) (s' : σ) :
    Tm.Eval (instrMem cfg hAddr step) env (block.toLambdaSSA cfg) s result s' ↔
    block.denote cfg hAddr step env s = some (result, s') := by
  induction block generalizing env s with
  | yield i =>
    simp only [MemBlock.toLambdaSSA, MemBlock.denote, Eval_var_iff,
      Option.some.injEq, Prod.mk.injEq, eq_comm]
  | letLoad _ _ _ _ ih => exact eval_binding_iff (fun _ _ => Eval_var_iff) ih
  | letStore _ _ _ _ _ ih => exact eval_binding_iff (fun _ _ => Eval_pair_var_var_iff) ih
  | letFence _ _ ih => exact eval_binding_iff (fun _ _ => Eval_unit_iff) ih

/-- Region-level correctness: a `MemBlock` region exits at label 0 with the
block's denotation. -/
theorem MemBlock.toRegion_eval_iff
    (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (env : Env Atom) (block : MemBlock cfg)
    (s : σ) (label : Nat) (result : Value Atom) (s' : σ) :
    Region.Eval (instrMem cfg hAddr step) env (block.toRegion cfg) s label result s' ↔
    label = 0 ∧ block.denote cfg hAddr step env s = some (result, s') := by
  simp only [MemBlock.toRegion]
  constructor
  · intro h; cases h with
    | br ht => exact ⟨rfl,
        (MemBlock.toLambdaSSA_eval_iff cfg hAddr step env block s result s').mp ht⟩
  · rintro ⟨rfl, hd⟩
    exact .br
      ((MemBlock.toLambdaSSA_eval_iff cfg hAddr step env block s result s').mpr hd)

end Silmaril.Proofs.Machine.MemInterface.V2.Sail
