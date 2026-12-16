module

public import Init.Data.BitVec

/-! # Typed calls at an SSA function boundary

A Silmaril application of Neel Krishnaswami's separation of operation
signatures from interpretations. This SQLite interface is new. The dialect
of each body is indexed by its own list of permitted declarations.
-/

@[expose] public section

namespace Silmaril.SSA.SQLite.CallsABI

/-- Signless scalar bits. A pointer is an address, distinct from an integer
in signatures. Its provenance and permissions belong in the precondition. -/
inductive Ty where
  | i8 | i16 | i32 | i64 | ptr
  deriving DecidableEq, Repr

def Ty.width : Ty → Nat
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .i64 | .ptr => 64

abbrev Ty.Val (t : Ty) := BitVec t.width

def Vals : List Ty → Type
  | [] => Unit
  | t :: ts => t.Val × Vals ts

def Result : Option Ty → Type
  | none => Unit
  | some t => t.Val

structure Sig where
  params : List Ty
  result : Option Ty
  deriving DecidableEq, Repr

abbrev Sig.Args (s : Sig) := Vals s.params
abbrev Sig.Ret (s : Sig) := Result s.result

inductive ABI where
  | sysv64 | linux64
  deriving DecidableEq, Repr

/-- Indirect dispatch uses the *observed* address. The caller must justify
symbol binding or show how that address was computed. -/
inductive Target where
  | local (name : String)
  | foreign (name : String)
  | syscall (number : Nat)
  | indirect (address : BitVec 64)
  deriving DecidableEq, Repr

structure Decl where
  target : Target
  abi : ABI
  sig : Sig
  deriving DecidableEq, Repr

/-- Register-only fixed prototypes. Linux uses the native number space
below the x32 tag and a raw word result. Kernel dispatch is a further check. -/
def Decl.supported (d : Decl) : Bool :=
  decide (d.sig.params.length ≤ 6) &&
    match d.target, d.abi with
    | .local name, .sysv64 | .foreign name, .sysv64 => !name.isEmpty
    | .indirect addr, .sysv64 => addr != 0#64
    | .syscall nr, .linux64 => decide (nr < 2^30 ∧ d.sig.result = some .i64)
    | _, _ => false

/-- A separate allowlist for each function body. -/
abbrev Env := List Decl

/-- Reject missing, mistyped and ambiguous targets, even duplicate copies. -/
def Admits (env : Env) (d : Decl) : Prop :=
  d.supported = true ∧ env.filter (fun e => decide (e.target = d.target)) = [d]
  deriving Decidable

/-- A primitive symbol in the per-body dialect comes with its typing evidence. -/
structure Site (env : Env) where
  decl : Decl
  allowed : Admits env decl

def check? (env : Env) (d : Decl) : Option (Site env) :=
  if h : Admits env d then some ⟨d, h⟩ else none

/-- A possible finite returning execution, with the complete ordered trace
and final state. Divergence and faults are outside this observation. -/
abbrev Rel (W E R : Type) := W → List E → R → W → Prop

/-- The handler specifies the domain, result, state effects and observable
events together. No call kind implies purity or a successful return. -/
structure Contract (s : Sig) (W E : Type) where
  pre : s.Args → W → Prop
  post : s.Args → Rel W E s.Ret

abbrev Model (W E : Type) := (d : Decl) → Contract d.sig W E

variable {W E : Type} {env : Env}

def Contract.run {s : Sig} (c : Contract s W E) (a : s.Args) : Rel W E s.Ret :=
  fun w tr r w' => c.pre a w ∧ c.post a w tr r w'

def Site.call (site : Site env) (m : Model W E) (a : site.decl.sig.Args) :
    Rel W E site.decl.sig.Ret :=
  (m site.decl).run a

/-- Optional typed observation for clients recording external interactions. -/
structure Event where
  decl : Decl
  args : decl.sig.Args
  reply : decl.sig.Ret

/-- The default non-debug SQLite pthread entry discards this int result. -/
def pthreadMutexLock : Decl :=
  ⟨.foreign "pthread_mutex_lock", .sysv64, ⟨[.ptr], some .i32⟩⟩

def lockSite : Site [pthreadMutexLock] := ⟨pthreadMutexLock, by decide +kernel⟩

end Silmaril.SSA.SQLite.CallsABI
