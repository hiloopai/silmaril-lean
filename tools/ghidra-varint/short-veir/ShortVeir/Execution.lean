module

public import ShortVeir.Shape
import Veir.Interpreter.Lemmas
import all Veir.Interpreter.Basic
import all Veir.IR.Basic

/-! Proof rules for finite paths through inspected VeIR blocks. Intermediate
SSA variables remain visible across blocks. Each memory instruction calls
the upstream primitive, and each branch tests its actual condition. -/

@[expose] public section

namespace ShortVeir
open Veir

abbrev Values := Array RuntimeValue
abbrev Env := ValuePtr → Option RuntimeValue
abbrev Action := ControlFlowAction
abbrev Post := Env → MemoryState → Action → Prop

def word (w n : Nat) : RuntimeValue := .int w (.val (BitVec.ofNat w n))

def insertArgs (env : Env) (b : BlockPtr) (args : Values) : Env
  | .blockArgument ⟨p, i⟩ => if p = b then args[i]? else env (.blockArgument ⟨p, i⟩)
  | v => env v

def insertRes (env : Env) (o : OperationPtr) (xs : Values) : Env
  | .opResult ⟨p, i⟩ => if p = o then xs[i]? else env (.opResult ⟨p, i⟩)
  | v => env v

def fits (xs : Values) (tys : Array TypeAttr) : Bool :=
  xs.size == tys.size && (List.range xs.size).all fun i => decide (xs[i]!.Conforms tys[i]!)

def prim (o : OpView) (args : List RuntimeValue) (m : MemoryState) :=
  interpretOp' o.kind.1 o.kind.2 o.types args.toArray o.targets m

def checked (o : OpView) (args : List RuntimeValue) (m : MemoryState)
    (k : Values → MemoryState → Option Action → Prop) : Prop :=
  let resume := fun r : Interp (Values × MemoryState × Option Action) =>
    match r with
    | .ok (vs, t, a) => k vs t a
    | _ => False
  match o.kind.1 with
  | .llvm .load | .llvm .store =>
    ∃ vs t, prim o args m = .ok (vs, t, none) ∧ k vs t none
  | .cf .cond_br => ∃ n : Nat, args.head? = some (word 1 n) ∧
      resume (prim o (word 1 n :: args.tail) m)
  | _ => resume (prim o args m)

def play (env : Env) (m : MemoryState) (k : Post) (p : Option OperationPtr) :
    List OpView → Prop
  | [] => False
  | o :: os =>
    if p = some o.ptr then
      match o.operands.toList.mapM env with
      | none => False
      | some args => checked o args m fun xs t flow =>
        if fits xs o.types then
          let e := insertRes env o.ptr xs
          match flow with
          | none => play e t k o.next os
          | some a => if os.isEmpty && o.next.isNone then k e t a else False
        else False
    else False

def execute (b : Block) (args : Values) (env : Env) (m : MemoryState) (k : Post) : Prop :=
  if fits args b.types then play (insertArgs env b.ptr args) m k b.first b.ops else False

variable {ctx : WfIRContext OpCode}
def Stored (e : Env) (v : VariableState ctx) := ∀ i x, e i = some x → v.getVar? i = some x

private theorem gather {env : Env} {v : VariableState ctx} (st : Stored env v)
    {keys : List ValuePtr} {vs : List RuntimeValue} (ok : keys.mapM env = some vs) :
    keys.mapM v.getVar? = some vs := by
  induction keys generalizing vs with
  | nil => exact ok
  | cons j js ih =>
    cases hj : env j <;> cases ht : js.mapM env <;> simp [hj, ht] at ok
    simp [st j _ hj, ih ht, ← ok]

private theorem conforms (h : fits xs ts) : RuntimeValue.ArrayConforms xs ts := by
  simpa [fits, RuntimeValue.ArrayConforms, List.all_eq_true] using h

private theorem initial {v : VariableState ctx} {b : BlockPtr} (hb : b.InBounds ctx.raw)
    (st : Stored e v) (h : fits args (b.getArgumentTypes! ctx.raw)) :
    ∃ u, v.setArgumentValues? b args hb = some u ∧ Stored (insertArgs e b args) u := by
  obtain ⟨sz, hs⟩ := conforms h
  rw [BlockPtr.getArgumentTypes!.size_eq_getNumArguments!] at sz
  obtain ⟨u, set⟩ := (VariableState.setArgumentValues?_isSome_iff_conforms v
    (blockInBounds := hb) sz).mp (by
      intro j hj
      have hv := hs j (by omega)
      rw [BlockPtr.getArgumentTypes!.getElem!_eq_getArgument hj] at hv
      exact hv)
  refine ⟨u, set, fun i x hx => ?_⟩
  rw [VariableState.getVar?_setArgumentValues? set]
  cases i with
  | opResult _ => exact st _ x hx
  | blockArgument a =>
    obtain ⟨p, j⟩ := a
    by_cases eq : p = b
    · simp only [insertArgs, eq, ↓reduceIte] at hx
      obtain ⟨ok, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
      simp [eq, ← sz, ok]
    · simp only [insertArgs, eq, ↓reduceIte] at hx
      simpa [eq] using st _ _ hx

private theorem install {v u : VariableState ctx} {o : OperationPtr}
    {hp : o.InBounds ctx.raw} (st : Stored e v) (sz : xs.size = o.getNumResults! ctx.raw)
    (set : v.setResultValues? o xs hp = some u) : Stored (insertRes e o xs) u := by
  intro i x hx
  rw [VariableState.getVar?_setResultValues? set]
  cases i with
  | blockArgument _ => exact st _ x hx
  | opResult a =>
    obtain ⟨p, j⟩ := a
    by_cases eq : p = o
    · simp only [insertRes, eq, ↓reduceIte] at hx
      obtain ⟨ok, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
      simp [eq, ← sz, ok]
    · simp only [insertRes, eq, ↓reduceIte] at hx
      simpa [eq] using st _ _ hx

private theorem valid (h : checked o args m k) :
    ∃ vs t a, prim o args m = .ok (vs, t, a) ∧ k vs t a := by
  unfold checked at h
  split at h
  · obtain ⟨vs, t, step, rest⟩ := h
    exact ⟨vs, t, none, step, rest⟩
  · obtain ⟨vs, t, step, rest⟩ := h
    exact ⟨vs, t, none, step, rest⟩
  · obtain ⟨n, first, h⟩ := h
    cases args with
    | nil => cases first
    | cons x xs =>
      cases Option.some.inj first
      dsimp at h
      split at h <;> grind
  · dsimp at h
    split at h <;> grind

private theorem chain {s : InterpreterState ctx} (st : Stored e s.variables)
    (matchOps : ∀ o ∈ ops, readOp ctx.raw o.ptr = some o)
    (ok : play e s.memory k ptr ops) :
    ∃ p, ∃ hp : p.InBounds ctx.raw, ptr = some p ∧
      ∃ t a e', interpretOpChain p s hp = .ok (t, a) ∧ Stored e' t.variables ∧ k e' t.memory a := by
  induction ops generalizing s e ptr with
  | nil => cases ok
  | cons o os ih =>
    have view := matchOps o (by simp)
    unfold readOp at view
    split at view
    next hb =>
      obtain ⟨p, kd, tys, operands, targets, nx, nr, atts⟩ := o
      simp only [Option.some.injEq, OpView.mk.injEq] at view
      obtain ⟨_, kind, types, deps, dest, next, _, _⟩ := view
      simp only [play] at ok
      split at ok <;> try contradiction
      rename_i head
      split at ok <;> try contradiction
      rename_i vs hv
      obtain ⟨xs, mem, flow, primEq, more⟩ := valid ok
      split at more <;> try contradiction
      rename_i fit
      have args : s.variables.getOperandValues p = some vs.toArray := by
        rw [VariableState.getOperandValues, deps, Array.mapM_eq_mapM_toList]
        simp [gather st hv]
      have fits := conforms fit
      rw [← types] at fits
      obtain ⟨v, set⟩ := (VariableState.setResultValues?_isSome_iff_conforms s.variables hb).mp fits
      have step : interpretOp p s hb = .ok (⟨v, mem⟩, flow) := by
        refine interpretOp_some_iff.mpr ⟨_, _, mem, v, args, ?_, set, rfl⟩
        unfold prim at primEq
        rw [← kind, ← types, ← dest] at primEq
        exact primEq
      have st' := install st (fits.1.trans (OperationPtr.getResultTypes!.size_eq_getNumResults! ..)) set
      refine ⟨p, hb, head, ?_⟩
      cases flow with
      | some a =>
        simp only at more
        split at more <;> try contradiction
        exact ⟨⟨v,mem⟩, a, _, by rw [interpretOpChain, step]; rfl, st', more⟩
      | none =>
        obtain ⟨q,hq,hnext,t,a,e',run,store,post⟩ :=
          ih (s := ⟨v, mem⟩) st' (fun o ho => matchOps o (by simp [ho])) more
        refine ⟨t,a,e',?_,store,post⟩
        rw [interpretOpChain, step]
        simp only [bind]
        rw [OperationPtr.getNextOp!_eq_getNextOp hb, hnext] at next
        split <;> grind only
    next => cases view

theorem transfer {s : InterpreterState ctx} (st : Stored e s.variables) (c : Matches ctx.raw b)
    (ok : execute b args e s.memory k) :
    ∃ t a e', interpretBlock b.ptr args s c.1 = .ok (t, a) ∧ Stored e' t.variables ∧ k e' t.memory a := by
  obtain ⟨hb, types, head, _, cs⟩ := c
  unfold execute at ok
  split at ok <;> try contradiction
  rename_i fit
  obtain ⟨v, set, st'⟩ := initial hb st (types ▸ fit)
  obtain ⟨p,hp,hfirst,t,a,e',run,store,post⟩ := chain (s := ⟨v,s.memory⟩) st' cs ok
  refine ⟨t,a,e',?_,store,post⟩
  rw [interpretBlock, set]
  simp only [bind, liftM, monadLift, MonadLift.monadLift]
  rw [BlockPtr.getFirstOp!_eq_getFirstOp hb, hfirst] at head
  split <;> grind only

end ShortVeir
