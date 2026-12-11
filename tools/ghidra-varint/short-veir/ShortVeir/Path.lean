module

public import ShortVeir.Emitted
public import ShortVeir.Execution
import all Veir.Interpreter.Basic
import all Veir.Interfaces.FunctionInterfaces
import all Veir.GlobalOpInfo
import all Veir.Dialects.Func.OpInfo

@[expose] public section
namespace ShortVeir
open Veir
variable {ctx : WfIRContext OpCode} {fn : OperationPtr}

def record (args : Values) (tape : List Values) : List Values :=
  if args.size = 5 then args :: tape else tape

/-- An actual finite derivation, counting every block. Five-argument
continuations are the event tape of the pinned codec. -/
inductive Walk (ctx : WfIRContext OpCode) : BlockPtr → Values → InterpreterState ctx →
    Nat → List Values → MemoryState → Values → Prop where
  | ret (hb : b.InBounds ctx.raw) (step : interpretBlock b args s hb = .ok (u, .return ys)) :
      Walk ctx b args s 1 (record args []) u.memory ys
  | edge (hb : b.InBounds ctx.raw) (step : interpretBlock b args s hb = .ok (u, .branch xs q))
      (rest : Walk ctx q xs u n tape m ys) : Walk ctx b args s (n+1) (record args tape) m ys

theorem Walk.unique (p : Walk ctx b args s n tape m ys) (q : Walk ctx b args s n' tape' m' ys') :
    n = n' ∧ tape = tape' ∧ m = m' ∧ ys = ys' := by
  induction p generalizing n' tape' m' ys' <;> cases q <;> grind

theorem Walk.cfg (h : Walk ctx b args s n tape m ys) :
    ∃ hb : b.InBounds ctx.raw, ∃ t, interpretBlockCFG b args s hb = .ok (t, ys) ∧ t.memory = m := by
  induction h with
  | ret hb step => exact ⟨hb, _, by rw [interpretBlockCFG, step], rfl⟩
  | edge hb step rest ih =>
    obtain ⟨hq,t,run,eq⟩ := ih
    exact ⟨hb,t, by rw [interpretBlockCFG, step]; exact dite_eq_left hq |>.trans run, eq⟩

def Accepted (ctx : WfIRContext OpCode) (fn : OperationPtr) : Prop := Bound ctx.raw fn emitted

theorem header (c : Accepted ctx fn) :
    fn.InBounds ctx.raw ∧ fn.isFunctionLike ctx.raw ∧ fn.getNumRegions! ctx.raw = 1 := by
  have op := c.1
  unfold readOp at op
  split at op
  · rename_i ok
    have kind := congrArg (fun o : OpView => o.kind.1) (Option.some.inj op)
    have reg := congrArg OpView.regions (Option.some.inj op)
    change fn.getOpType! ctx.raw = .func .func at kind
    refine ⟨ok, ?_, reg⟩
    rw [OperationPtr.isFunctionLike, kind]
    rfl
  · cases op

def invoke (c : Accepted ctx fn) (args : Values) (m : MemoryState) :=
  interpretFunction (FunctionOp.of fn ctx.raw (header c).2.1) args m (header c).1

theorem Walk.function (c : Accepted ctx fn)
    (h : Walk ctx emitted.entry args ⟨.empty ctx,m⟩ n tape u ys) :
    invoke c args m = .ok (u,ys) := by
  obtain ⟨ok, likeFn, one⟩ := header c
  let f := FunctionOp.of fn ctx.raw likeFn
  have n : fn.getNumRegions ctx.raw ok = 1 := by
    rw [← OperationPtr.getNumRegions!_eq_getNumRegions ok, one]
  let region := f.getFunctionBody ok (by omega)
  have hb : region.InBounds ctx.raw := by grind
  have body : fn.getRegion! ctx.raw 0 = region := by
    exact OperationPtr.getRegion!_eq_getRegion (hin := ok) (by omega)
  have entry := c.2.2.2.1
  rw [← c.2.1, body, RegionPtr.getFirstBlock!_eq_getFirstBlock hb] at entry
  obtain ⟨_,t,cfg,hm⟩ := h.cfg
  let s : InterpreterState ctx := ⟨.empty ctx,m⟩
  have reg : interpretRegion region args s hb = .ok (t, ys) := by
    rw [interpretRegion]
    split <;> grind
  rw [invoke, interpretFunction, dite_eq_right (by simp [n])]
  change (interpretRegion region args s hb >>= _) = _
  rw [reg]
  change Interp.ok (t.memory, ys) = _
  rw [hm]

abbrev Stash := List (ValuePtr × RuntimeValue)

def seed (xs : Stash) (v : ValuePtr) : Option RuntimeValue :=
  match xs with
  | [] => none
  | (p,x) :: rest => if p = v then some x else seed rest v

def supplies (e : Env) (xs : Stash) :=
  xs.map (fun p => e p.1) = xs.map (fun p => some p.2)

private theorem keep {e : Env} {vars : VariableState ctx} (st : Stored e vars)
    (ok : supplies e xs) : Stored (seed xs) vars := by
  intro v x h
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨k,y⟩ := p
    obtain ⟨eq,rest⟩ := List.cons.inj ok
    simp only [seed] at h
    split at h
    · subst v; cases h; exact st k x eq
    · exact ih rest h

structure Frame where
  index : Nat
  ptr : BlockPtr
  args : Values
  stash : Stash

def atFrame (a : Frame) (m : MemoryState) (k : Post) : Prop :=
  match emitted.blocks[a.index]? with
  | none => False
  | some b => if b.ptr = a.ptr then execute b a.args (seed a.stash) m k else False

def Edge (a b : Frame) (m t : MemoryState) :=
  atFrame a m fun e u flow => flow = .branch b.args b.ptr ∧ u = t ∧ supplies e b.stash

def normal : RuntimeValue → Bool
  | .int _ (.val _) => true
  | _ => false

def Outputs (n : Nat) (ys : Values) :=
  ys.size = 15 ∧ ys[0]? = some (word 64 0) ∧ ys[1]? = some (word 64 n) ∧ ys.toList.all normal

def Stop (a : Frame) (m : MemoryState) (n : Nat) :=
  atFrame a m fun _ t flow => match flow with
    | .return ys => t = m ∧ Outputs n ys
    | _ => False

inductive Plan : Frame → MemoryState → Nat → List Values → MemoryState → Nat → Prop
  | ret (h : Stop a m n) : Plan a m 1 (record a.args []) m n
  | next (h : Edge a b m u) (rest : Plan b u ticks tape t n) :
      Plan a m (ticks+1) (record a.args tape) t n

private theorem advance (c : Accepted ctx fn) {s : InterpreterState ctx}
    (st : Stored (seed a.stash) s.variables) (ok : atFrame a s.memory k) :
    ∃ hb : a.ptr.InBounds ctx.raw, ∃ t flow e,
      interpretBlock a.ptr a.args s hb = .ok (t,flow) ∧ Stored e t.variables ∧ k e t.memory flow := by
  unfold atFrame at ok
  split at ok <;> try contradiction
  rename_i b hi
  split at ok <;> try contradiction
  rename_i eq
  have cm := c.2.2.2.2 b (List.mem_of_getElem? hi)
  rw [← eq]
  exact ⟨cm.1, transfer st cm ok⟩

theorem Plan.walk (c : Accepted ctx fn) (plan : Plan a m ticks tape t n)
    {s : InterpreterState ctx} (st : Stored (seed a.stash) s.variables) (hm : s.memory = m) :
    ∃ ys, Walk ctx a.ptr a.args s ticks tape t ys ∧ Outputs n ys := by
  induction plan generalizing s with
  | ret h =>
    obtain ⟨hb,u,flow,e,step,_,post⟩ := advance c st (hm ▸ h)
    cases flow with
    | branch => cases post
    | «return» ys =>
      have w := Walk.ret hb step
      rw [post.1, hm] at w
      exact ⟨ys,w,post.2⟩
  | next h _ ih =>
    obtain ⟨hb,u,flow,e,step,st',rfl,hu,keep'⟩ := advance c st (hm ▸ h)
    obtain ⟨ys,w,ok⟩ := ih (keep st' keep') hu
    exact ⟨ys,.edge hb step w,ok⟩

end ShortVeir
