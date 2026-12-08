module

public import Silmaril.Machine.MemInterface.V2.Sail.Defs

/-! Correctness proofs for the V2 memory dialect.

Two main results:
1. **`instrMem_iff`**: the inductive relation `instrMem` and the total function
   `MemOp.run` agree on every input, oracle, and state.
2. **`MemBlock.toLambdaSSA_eval_iff`**: evaluating a `MemBlock`'s LambdaSSA
   lowering via `Tm.Eval instrMem` is equivalent to running `MemBlock.denote`
   sequentially.  This is the central embedding correctness statement.
-/

public section

namespace Silmaril.Proofs.Machine.MemInterface.V2.Sail

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width readWord)
open Silmaril.Machine.MemInterface.V2.Sail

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
      rw [hrw, hstep]; simp [hrresult]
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
          -- h.1 : .atom ⟨w8, ...⟩ = result, h.2 : ns = s'
          -- hread : step ... s = (.ok r, ns); h.2 ▸ hread : step ... s = (.ok r, s')
          exact ⟨addr, r, haddr, h.2 ▸ hread, h.1.symm⟩
  | store kind space =>
    simp only [instrMem, MemOp.run]
    constructor
    · rintro ⟨hrresult, addrVal, byteVal, addr, data, harg, hrwA, hrwD, hstep⟩
      subst harg hrresult
      -- Rewrite MemOp.run directly using hrwA, hrwD, and the step result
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
            -- h.1 : .unit = result,  h.2 : ns = s'
            -- hstep : step ... s = (.ok (), ns)
            exact ⟨h.1.symm, addrVal, byteVal, addr, data, rfl, hA, hD,
                   h.2 ▸ hstep⟩
  | fence k =>
    simp only [instrMem, MemOp.run]
    constructor
    · rintro ⟨rfl, rfl, hs⟩; simp [hs]
    · intro h
      rcases arg with _ | _ | _ | _ | _
      all_goals simp at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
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

/-- `Tm.Eval` on `op f a` decomposes into evaluating `a`, then calling `instr`. -/
private theorem Eval_op_iff
    {α σ Φ} {instr : Φ → Value α → σ → Value α → σ → Prop}
    {env : Env α} {f : Φ} {a : LambdaSSA.Tm Φ} {s : σ} {v : Value α} {s' : σ} :
    Tm.Eval instr env (.op f a) s v s' ↔
    ∃ va s₁, Tm.Eval instr env a s va s₁ ∧ instr f va s₁ v s' := by
  constructor
  · intro h; cases h with | op ha hi => exact ⟨_, _, ha, hi⟩
  · rintro ⟨va, s₁, ha, hi⟩; exact .op ha hi

/-- `Tm.Eval` on `let₁ a b` decomposes into evaluating `a`, extending the
environment, then evaluating `b`. -/
private theorem Eval_let₁_iff
    {α σ Φ} {instr : Φ → Value α → σ → Value α → σ → Prop}
    {env : Env α} {a b : LambdaSSA.Tm Φ} {s : σ} {v : Value α} {s' : σ} :
    Tm.Eval instr env (.let₁ a b) s v s' ↔
    ∃ va s₁, Tm.Eval instr env a s va s₁ ∧ Tm.Eval instr (extend env va) b s₁ v s' := by
  constructor
  · intro h; cases h with | let₁ ha hb => exact ⟨_, _, ha, hb⟩
  · rintro ⟨va, s₁, ha, hb⟩; exact .let₁ ha hb

/-- `Tm.Eval` on `pair (.var ai) (.var di)` returns the two environment lookups
with no state advance.  Used in the store case. -/
private theorem Eval_pair_var_var
    {α σ Φ} {instr : Φ → Value α → σ → Value α → σ → Prop}
    {env : Env α} {ai di : Nat} {s : σ} :
    Tm.Eval instr env (.pair (.var ai) (.var di)) s (.pair (env ai) (env di)) s :=
  .pair .var .var

/-! ## Block embedding correctness -/

/-- Evaluating the LambdaSSA lowering of a `MemBlock` via `Tm.Eval instrMem`
is equivalent to running the block's sequential shallow denotation.

Proof: induction on the block structure, using `instrMem_iff` to exchange
`instrMem` applications for `MemOp.run` calls at each `op` node. -/
theorem MemBlock.toLambdaSSA_eval_iff
    (cfg : V2.Config) (hAddr : 0 < cfg.addrSize) {σ : Type}
    (step : MemStep cfg σ) (env : Env Atom) (block : MemBlock cfg)
    (s : σ) (result : Value Atom) (s' : σ) :
    Tm.Eval (instrMem cfg hAddr step) env (block.toLambdaSSA cfg) s result s' ↔
    block.denote cfg hAddr step env s = some (result, s') := by
  induction block generalizing env s with

  -- Case: yield i — var lookup, state unchanged
  | yield i =>
    simp only [MemBlock.toLambdaSSA, MemBlock.denote, Eval_var_iff,
               Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h
      exact ⟨congrArg Prod.fst (Option.some.inj h),
             congrArg Prod.snd (Option.some.inj h)⟩

  -- Case: letLoad — op(load, var ai), then rest
  | letLoad kind space ai rest ih =>
    simp only [MemBlock.toLambdaSSA, MemBlock.denote,
               Eval_let₁_iff, Eval_op_iff, Eval_var_iff]
    constructor
    · rintro ⟨v, s₁, ⟨va, s₀, ⟨rfl, rfl⟩, hinstr⟩, hrest⟩
      -- var eval gave va = env ai, s₀ = s
      rw [instrMem_iff] at hinstr
      simp only [hinstr]
      exact (ih (extend env v) s₁).mp hrest
    · intro h
      rcases hrun : MemOp.run cfg hAddr step (.load kind space) (env ai) s with _ | ⟨v, s₁⟩
      · simp [hrun] at h
      · simp only [hrun] at h
        refine ⟨v, s₁, ⟨env ai, s, ⟨rfl, rfl⟩,
                (instrMem_iff cfg hAddr step (.load kind space) (env ai) s v s₁).mpr hrun⟩,
               (ih (extend env v) s₁).mpr h⟩

  -- Case: letStore — op(store, pair(var ai)(var di)), then rest
  | letStore kind space ai di rest ih =>
    simp only [MemBlock.toLambdaSSA, MemBlock.denote,
               Eval_let₁_iff, Eval_op_iff]
    constructor
    · rintro ⟨v, s₁, ⟨va, s₀, hpair, hinstr⟩, hrest⟩
      -- pair(.var ai)(.var di) evals to (.pair (env ai) (env di), s)
      -- Decompose the pair eval to get va = .pair (env ai) (env di) and s₀ = s
      have hva_s₀ : va = .pair (env ai) (env di) ∧ s₀ = s := by
        cases hpair with
        | pair hl hr =>
          obtain ⟨rfl, rfl⟩ := Eval_var_iff.mp hl
          obtain ⟨rfl, rfl⟩ := Eval_var_iff.mp hr
          exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hva_s₀
      -- Now: hinstr : instrMem ... (.store ...) (.pair (env ai) (env di)) s v s₁
      rw [instrMem_iff] at hinstr
      simp only [hinstr]
      exact (ih (extend env v) s₁).mp hrest
    · intro h
      rcases hrun : MemOp.run cfg hAddr step (.store kind space)
                      (.pair (env ai) (env di)) s with _ | ⟨v, s₁⟩
      · simp [hrun] at h
      · simp only [hrun] at h
        refine ⟨v, s₁,
                ⟨.pair (env ai) (env di), s, Eval_pair_var_var,
                 (instrMem_iff cfg hAddr step (.store kind space)
                  (.pair (env ai) (env di)) s v s₁).mpr hrun⟩,
                (ih (extend env v) s₁).mpr h⟩

  -- Case: letFence — op(fence k, unit), then rest
  | letFence k rest ih =>
    simp only [MemBlock.toLambdaSSA, MemBlock.denote,
               Eval_let₁_iff, Eval_op_iff, Eval_unit_iff]
    constructor
    · rintro ⟨v, s₁, ⟨va, s₀, ⟨rfl, rfl⟩, hinstr⟩, hrest⟩
      -- unit eval: va = .unit, s₀ = s
      rw [instrMem_iff] at hinstr
      simp only [hinstr]
      exact (ih (extend env v) s₁).mp hrest
    · intro h
      rcases hrun : MemOp.run cfg hAddr step (.fence k) .unit s with _ | ⟨v, s₁⟩
      · simp [hrun] at h
      · simp only [hrun] at h
        refine ⟨v, s₁, ⟨.unit, s, ⟨rfl, rfl⟩,
                (instrMem_iff cfg hAddr step (.fence k) .unit s v s₁).mpr hrun⟩,
                (ih (extend env v) s₁).mpr h⟩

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
