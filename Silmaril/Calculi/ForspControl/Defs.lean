module

public import Silmaril.Calculi.Forsp.Thms
public import Silmaril.Calculi.Forsp.Reference
public import Silmaril.SSA.Isotope.LambdaSSA.Defs

/-!
# From non-stack expressions and recursive λSSA regions to Forsp

Programs are lists of objects for the shared Forsp machine. The only
primitive that can change the world is an individual source instruction.
Closures implement selection, scopes and recursive calls.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspControl

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Tm Region)
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α Φ W : Type}

/-- Structural operations and the two interfaces to the source model. -/
inductive Prim where
  | push | pop | cswap | pair | unpair | inl | inr | isLeft | payload | input | invoke | abort
  deriving DecidableEq, Repr

/-- Distinct namespaces protect the library and lexical variables from capture. -/
inductive Slot where
  | tmp | discard | f | t | c | fn | test | self | var (level : Nat)
  deriving DecidableEq, Repr

inductive Name where
  | quote | yes | op (p : Prim) | force | ifWord | endif | slot (x : Slot)
  deriving DecidableEq, Repr

inductive Data (α Φ : Type) where
  | val (v : Value α)
  | opcode (f : Φ)
  | index (i : Nat)
  deriving Repr

abbrev Object (α Φ : Type) := Forsp.Obj Name (Data α Φ) Prim
abbrev Code (α Φ : Type) := List (Object α Φ)
abbrev Bindings (α Φ : Type) := Forsp.Env Name (Data α Φ) Prim
abbrev Store (α Φ W : Type) := Forsp.ListStore Name (Data α Φ) Prim W
abbrev Spec (α Φ W : Type) := Forsp.PrimSpec Name (Data α Φ) Prim W
abbrev Instr (α Φ W : Type) := Φ → Value α → W → Value α → W → Prop
abbrev Op (α Φ W : Type) := Φ → Value α → W → Option (Value α × W)

/-- The structural model allocates with identity zero and does not count allocations. -/
def rules : Forsp.Rules Name W := { quote := .quote }

def box (v : Value α) : Object α Φ := .data (.val v)

def flag (b : Bool) : Object α Φ := if b then .sym .yes else .nil

/-- `push`, `pop` and `cswap` have the article's successful stack effects.
The other operations access data only. No primitive evaluates code. -/
def structural (input : Env α) (p : Prim) (st : Store α Φ W) :
    Forsp.Action Name (Data α Φ) Prim × Store α Φ W :=
  let next xs := (.next, { st with stack := xs })
  match p, st.stack with
  | .push, _ => Forsp.pushName st
  | .pop, _ => Forsp.popName st
  | .cswap, .sym .yes :: a :: b :: xs => next (b :: a :: xs)
  | .cswap, .sym .yes :: _ => (.fail .underflow, st)
  | .cswap, _ :: xs => next xs
  | .input, .data (.index i) :: xs => next (box (input i) :: xs)
  | .pair, .data (.val b) :: .data (.val a) :: xs => next (box (.pair a b) :: xs)
  | .unpair, .data (.val (.pair a b)) :: xs => next (box a :: box b :: xs)
  | .inl, .data (.val v) :: xs => next (box (.inl v) :: xs)
  | .inr, .data (.val v) :: xs => next (box (.inr v) :: xs)
  | .isLeft, .data (.val (.inl _)) :: xs => next (flag true :: xs)
  | .isLeft, .data (.val (.inr _)) :: xs => next (flag false :: xs)
  | .payload, .data (.val (.inl v)) :: xs
  | .payload, .data (.val (.inr v)) :: xs => next (box v :: xs)
  | _, _ => (.fail (.primitive "invalid operand"), st)

/-- Nondeterminism and partiality come from the supplied instruction relation. -/
def spec (input : Env α) (instr : Instr α Φ W) : Spec α Φ W :=
  fun p st reply => match p, st.stack with
    | .invoke, .data (.opcode f) :: .data (.val a) :: xs =>
        ∃ b w, instr f a st.world b w ∧ reply = (.next, ⟨st.env, box b :: xs, w⟩)
    | _, _ => structural input p st = reply

/-- Executable specialization. An undefined instruction signals an error. -/
def handler (input : Env α) (op : Op α Φ W) : Forsp.ListHandler Name (Data α Φ) Prim W :=
  fun p st => match p, st.stack with
    | .invoke, .data (.opcode f) :: .data (.val a) :: xs =>
        match op f a st.world with
        | some (b, w) => (.next, ⟨st.env, box b :: xs, w⟩)
        | none => (.fail (.primitive "undefined instruction"), st)
    | _, _ => structural input p st

/-- The proofs use only these replies of the target primitive relation. -/
def Supports (rel : Spec α Φ W) (input : Env α) (instr : Instr α Φ W) : Prop :=
  ∀ {p st reply}, spec input instr p st reply → rel p st reply

def callOp (p : Prim) : Object α Φ := .sym (.op p)

/-- The reader expands `^x` and `$x` to a quote and a library operation. -/
def push (x : Name) : Code α Φ := [.sym .quote, .sym x, callOp .push]

def pop (x : Slot) : Code α Φ := [.sym .quote, .sym (.slot x), callOp .pop]

def forceBody : Code α Φ := pop .tmp ++ [.sym (.slot .tmp)]

def ifBody : Code α Φ := [.sym .force, callOp .cswap] ++ pop .discard ++ [.sym .force]

def endifBody : Code α Φ :=
  pop .f ++ pop .t ++ pop .c ++ pop .fn ++
  push (.slot .f) ++ push (.slot .t) ++ push (.slot .c) ++ [.sym (.slot .fn)]

def primitives : Bindings α Φ :=
  [Prim.push, .pop, .cswap, .pair, .unpair, .inl, .inr, .isLeft, .payload, .input, .invoke, .abort]
    |>.map fun p => (.op p, .prim p)

def withForce : Bindings α Φ :=
  (.force, .closure (.list forceBody) primitives) :: primitives

def withIf : Bindings α Φ :=
  (.ifWord, .closure (.list ifBody) withForce) :: withForce

/-- The article's three closures, each capturing the definitions preceding it. -/
def library : Bindings α Φ :=
  (.endif, .closure (.list endifBody) withIf) :: withIf

/-- Thunk a body and bind it using the ordinary reader expansion of `$x`. -/
def defineWord (x : Name) (body : Code α Φ) : Code α Φ :=
  [.list body, .sym .quote, .sym x, callOp .pop]

/-- Install the library from an environment containing just the primitives. -/
def prelude : Code α Φ :=
  defineWord .force forceBody ++ defineWord .ifWord ifBody ++ defineWord .endif endifBody

/-- `^if (condition) (true branch) (false branch) endif`. -/
def choose (cond yes no : Code α Φ) : Code α Φ :=
  push .ifWord ++ [.list cond, .list yes, .list no, .sym .endif]

/-- Local changes of bindings are discarded on return. -/
def scope (body : Code α Φ) : Code α Φ := [.list body, .sym .force]

/-- Consume a sum, passing its payload to just the selected branch. -/
def casesOnSum (l r : Code α Φ) : Code α Φ :=
  let get := push (.slot .test)
  scope (pop .test ++ choose (get ++ [callOp .isLeft])
    (get ++ [callOp .payload] ++ l) (get ++ [callOp .payload] ++ r))

/-- De Bruijn indices below the depth become lexical names. Other indices
address the original, read-only environment, independently of the world. -/
def variableCode (d i : Nat) : Code α Φ :=
  if i < d then push (.slot (.var (d - (i + 1))))
  else [.data (.index (i - d)), callOp .input]

def bindOne (d : Nat) (body : Code α Φ) : Code α Φ := scope (pop (.var d) ++ body)

def bindTwo (d : Nat) (body : Code α Φ) : Code α Φ :=
  scope ([callOp .unpair] ++ pop (.var d) ++ pop (.var (d + 1)) ++ body)

/-- A small non-stack language with a Boolean conditional. True and false
are the left and right injections of unit. -/
inductive Expr (α Φ : Type) where
  | lit (v : Value α)
  | var (i : Nat)
  | op (f : Φ) (arg : Expr α Φ)
  | bind (init body : Expr α Φ)
  | ite (cond yes no : Expr α Φ)

def boolean (b : Bool) : Value α := if b then .inl .unit else .inr .unit

/-- Call-by-value lexical evaluation, independent of the Forsp machine. -/
inductive Expr.Eval (instr : Instr α Φ W) : Env α → Expr α Φ → W → Value α → W → Prop
  | lit {env v s} : Eval instr env (.lit v) s v s
  | var {env i s} : Eval instr env (.var i) s (env i) s
  | op {env f a s s' t v w} :
      Eval instr env a s v s' → instr f v s' w t → Eval instr env (.op f a) s w t
  | bind {env a b s s' t v w} :
      Eval instr env a s v s' → Eval instr (Isotope.LambdaSSA.Semantics.extend env v) b s' w t →
      Eval instr env (.bind a b) s w t
  | ite {env cond yes no s s' t v} (q : Bool) :
      Eval instr env cond s (boolean q) s' → Eval instr env (if q then yes else no) s' v t →
      Eval instr env (.ite cond yes no) s v t

/-- The condition computation itself is delayed inside the first thunk. -/
def expr (d : Nat) : Expr α Φ → Code α Φ
  | .lit v => [box v]
  | .var i => variableCode d i
  | .op f a => expr d a ++ [.data (.opcode f), callOp .invoke]
  | .bind a b => expr d a ++ bindOne d (expr (d + 1) b)
  | .ite c y n => choose (expr d c ++ [callOp .isLeft]) (expr d y) (expr d n)

/-- λSSA expressions, evaluated left to right. -/
def term (d : Nat) : Tm Φ → Code α Φ
  | .var i => variableCode d i
  | .unit => [box .unit]
  | .op f a => term d a ++ [.data (.opcode f), callOp .invoke]
  | .pair a b => term d a ++ term d b ++ [callOp .pair]
  | .let₁ a b => term d a ++ bindOne d (term (d + 1) b)
  | .let₂ a b => term d a ++ bindTwo d (term (d + 2) b)
  | .inl a => term d a ++ [callOp .inl]
  | .inr a => term d a ++ [callOp .inr]
  | .case a l r => term d a ++ casesOnSum (bindOne d (term (d + 1) l)) (bindOne d (term (d + 1) r))
  | .abort a => term d a ++ [callOp .abort]

/-- A transfer to label `k` is `k` right injections around one left injection. -/
def transfer : Nat → Value α → Value α
  | 0, v => .inl v
  | k + 1, v => .inr (transfer k v)

/-- Decode an external transfer without inspecting its payload. -/
def decode : Value α → Option (Nat × Value α)
  | .inl v => some (0, v)
  | .inr v => (decode v).map fun (k, a) => (k + 1, a)
  | _ => none

/-- The driver receives a copy of itself as an ordinary argument. -/
def recur : Code α Φ := push (.slot .self) ++ [.sym (.slot .self)]

/-- Each mismatch strips one right injection. Running out of blocks returns
the remaining transfer, already adjusted to the enclosing label space. -/
def dispatch : (n : Nat) → (Fin n → Code α Φ) → Code α Φ
  | 0, _ => []
  | n + 1, bs => casesOnSum (bs 0 ++ recur) (dispatch n (fun i => bs i.succ))

def driver (n : Nat) (bs : Fin n → Code α Φ) : Code α Φ :=
  pop .self ++ dispatch n bs

/-- Duplicate a fresh thunk by name and call it on itself. -/
def loop (n : Nat) (bs : Fin n → Code α Φ) : Code α Φ :=
  scope ([.list (driver n bs)] ++ pop .self ++ recur)

/-- A finite program for a region with possibly nested, mutually recursive
blocks. Neither compilation nor the code depends on execution fuel. -/
def region (d : Nat) : Region Φ → Code α Φ
  | .br k a => term d a ++ [callOp .inl] ++ List.replicate k (callOp .inr)
  | .let₁ a r => term d a ++ bindOne d (region (d + 1) r)
  | .let₂ a r => term d a ++ bindTwo d (region (d + 2) r)
  | .case a l r => term d a ++ casesOnSum (bindOne d (region (d + 1) l)) (bindOne d (region (d + 1) r))
  | .cfg e n bs => region d e ++ loop n (fun i => bindOne d (region (d + 1) (bs i)))

/-- Execute a fragment in front of arbitrary trailing instructions. This
quantifies over actual counted executions of the shared machine. -/
def Fragment (rel : Spec α Φ W) (a : Code α Φ) (e : Bindings α Φ) (xs : Code α Φ) (s : W)
    (e' : Bindings α Φ) (ys : Code α Φ) (t : W) : Prop :=
  ∀ rest, ∃ n, Forsp.Runs rules rel n (.start (.list (a ++ rest)) e xs s)
    (.more (.start (.list rest) e' ys t))

/-- Finite success of the shared small-step machine with an arbitrary
stack suffix. The caller's environment is restored exactly. -/
def Returns (rel : Spec α Φ W) (code : Code α Φ) (s : W) (v : Value α) (s' : W) : Prop :=
  ∀ xs, ∃ n, Forsp.Runs rules rel n (.start (.list code) library xs s)
    (.done ⟨library, box v :: xs, s'⟩)

end Silmaril.Calculi.ForspControl
