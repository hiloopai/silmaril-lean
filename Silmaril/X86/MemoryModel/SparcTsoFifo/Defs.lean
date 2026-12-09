module

public import Silmaril.Semantics.SparcTso.Buffered.Defs
public import Silmaril.X86.MemoryModel.Tso.Defs

/-!
# SPARC TSO buffered pomsets and the FIFO store-buffer machine: definitions

A bridge between the buffered pomset semantics of Kavanagh–Brookes
([arXiv:1711.00931v4](https://arxiv.org/abs/1711.00931v4), §3.3,
`Silmaril.Semantics.SparcTso.Buffered`) and the word-granular FIFO TSO machine
`Silmaril.X86.MemoryModel.Tso` (`State`, `Step`, `Flush`, `WeakStep`, `Concurrent`).

The paper's TSO actions are read as machine transitions of one thread `t`:

| paper action | machine transition |
| --- | --- |
| `x̄ := v` (`Act.bufWrite`) | `Step` with event `store t x v` (enqueue) |
| `x := v` (`Act.write`) | `Flush` of `t`'s oldest entry, which must be `(x, v)` |
| `x = v` (`Act.read`) | `Step` with event `load t x v` (forwarding, else memory) |
| `δ` (`Act.skip`) | no transition |

Three levels, each a plain transition relation run by the existing `Execution`:

* `BufStep` is the denotation's own view of one thread: only the buffer, with the
  read clause of `P_B` (`β(L)(x) = v` or `β(L)(x)` undefined). It mentions no memory.
* `ThreadStep` adds a memory `Loc → Val`: a read returns `β(L)(x)` if defined and the
  memory otherwise, and a global write must be the head of the FIFO.
* `ActStep t` is `ThreadStep` on thread `t`'s view of a machine `State`, leaving other
  buffers alone, and `TStep` runs thread-tagged actions. `Thms.lean` proves that these
  are the machine's `Step` and `Flush` (not assumed: `ActStep` is defined without them).

`BufSound S` says that every linearisation (the paper's `Lin(P)`, `IsLinearization`)
of every pomset of a buffered denotation `S` is a `BufStep` run from the start buffer to
the result buffer. `SingleThread` is the fragment without `∥`, for which `Thms.lean`
proves `BufSound` of `Cmd.pt`.

Not covered, by design: fences (the §3.5 extension `FCmd` is not bridged), locked
read-modify-writes and byte/mixed-size accesses (`XState`), and infinite executions
(an infinite pomset has no linearisation and `Execution` is finite).
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoFifo

open Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.X86.MemoryModel.Tso (State Event Execution)

universe u

variable {Tid Loc Val : Type u}

/-! ## Actions -/

/-- The memory after one action: only a global write changes it. -/
def nextMem [DecidableEq Loc] (m : Loc → Val) : Act Loc Val → Loc → Val
  | .write x v => Function.update m x v
  | _ => m

/-- The buffer after one action: a global write drops the head, a buffer write
appends. -/
def nextBuf (L : Buf Loc Val) : Act Loc Val → Buf Loc Val
  | .write _ _ => L.tail
  | .bufWrite x v => L ++ [(x, v)]
  | _ => L

/-- The observable machine event of thread `t` performing an action, if any. -/
def toEvent (t : Tid) : Act Loc Val → Option (Event Tid Loc Val)
  | .read x v => some (.load t x v)
  | .bufWrite x v => some (.store t x v)
  | _ => none

/-- The global write `(x, v)` of an action `x := v`. -/
def globalWrite : Act Loc Val → Option (Loc × Val)
  | .write x v => some (x, v)
  | _ => none

/-- The buffered write `(x, v)` of an action `x̄ := v`. -/
def bufferedWrite : Act Loc Val → Option (Loc × Val)
  | .bufWrite x v => some (x, v)
  | _ => none

/-- A read or `δ`: the actions of an expression evaluated from an empty buffer. -/
def IsReadOrSkip : Act Loc Val → Prop
  | .read _ _ => True
  | .skip => True
  | _ => False

/-- The global writes that flush a buffer prefix, oldest first: the linearisation of
`Buf.pomset L`. -/
abbrev flushActs (L : Buf Loc Val) : List (Act Loc Val) := L.map fun p => .write p.1 p.2

/-- The memory after a list of actions. -/
def applyWrites [DecidableEq Loc] (m : Loc → Val) (Λ : List (Act Loc Val)) : Loc → Val :=
  Λ.foldl nextMem m

/-- The global writes of a trace, in order. -/
def globalWrites (Λ : List (Act Loc Val)) : Buf Loc Val := Λ.filterMap globalWrite

/-- The buffered writes of a trace, in order. -/
def bufferedWrites (Λ : List (Act Loc Val)) : Buf Loc Val := Λ.filterMap bufferedWrite

/-! ## One thread, buffer only: the view of the denotation -/

/-- One action on a buffer, as the `P_B` clauses allow it. -/
inductive BufStep [DecidableEq Loc] : Buf Loc Val → Act Loc Val → Buf Loc Val → Prop
  /-- `x := v` flushes the oldest buffered write, which must be `(x, v)`. -/
  | write (x : Loc) (v : Val) (rest : Buf Loc Val) : BufStep ((x, v) :: rest) (.write x v) rest
  /-- `x = v` returns the newest buffered write to `x`, or anything if there is none. -/
  | read (L : Buf Loc Val) (x : Loc) (v : Val)
      (h : Buf.lookup L x = some v ∨ Buf.lookup L x = none) : BufStep L (.read x v) L
  | skip (L : Buf Loc Val) : BufStep L .skip L
  /-- `x̄ := v` appends to the buffer. -/
  | bufWrite (L : Buf Loc Val) (x : Loc) (v : Val) : BufStep L (.bufWrite x v) (L ++ [(x, v)])

/-- A finite run of one thread's buffer. -/
abbrev BufRun [DecidableEq Loc] : Buf Loc Val → List (Act Loc Val) → Buf Loc Val → Prop :=
  Execution BufStep

/-! ## One thread with memory -/

/-- A read of `x` returning `v` that finds nothing buffered in `L` returns `m x`. -/
def ReadOk [DecidableEq Loc] (m : Loc → Val) (L : Buf Loc Val) (a : Act Loc Val) : Prop :=
  ∀ x v, a = .read x v → Buf.lookup L x = none → v = m x

/-- One action of a single thread with memory `m` and buffer `L`. -/
inductive ThreadStep [DecidableEq Loc] :
    (Loc → Val) × Buf Loc Val → Act Loc Val → (Loc → Val) × Buf Loc Val → Prop
  | write (m : Loc → Val) (x : Loc) (v : Val) (rest : Buf Loc Val) :
      ThreadStep (m, (x, v) :: rest) (.write x v) (Function.update m x v, rest)
  | read (m : Loc → Val) (L : Buf Loc Val) (x : Loc) :
      ThreadStep (m, L) (.read x ((Buf.lookup L x).getD (m x))) (m, L)
  | skip (m : Loc → Val) (L : Buf Loc Val) : ThreadStep (m, L) .skip (m, L)
  | bufWrite (m : Loc → Val) (L : Buf Loc Val) (x : Loc) (v : Val) :
      ThreadStep (m, L) (.bufWrite x v) (m, L ++ [(x, v)])

/-! ## Threads of the FIFO machine -/

section Machine

variable [DecidableEq Tid] [DecidableEq Loc]

/-- Thread `t` performs action `a` on the machine: `ThreadStep` on `t`'s memory view,
with every other buffer unchanged. -/
def ActStep (t : Tid) (s : State Tid Loc Val) (a : Act Loc Val) (s' : State Tid Loc Val) :
    Prop :=
  ThreadStep (s.memory, s.buffer t) a (s'.memory, s'.buffer t) ∧
    ∀ t', t' ≠ t → s'.buffer t' = s.buffer t'

/-- A thread-tagged action on the machine. -/
def TStep (s : State Tid Loc Val) (p : Tid × Act Loc Val) (s' : State Tid Loc Val) : Prop :=
  ActStep p.1 s p.2 s'

/-- The state after a tagged action, when it is enabled. -/
def tnext (s : State Tid Loc Val) (p : Tid × Act Loc Val) : State Tid Loc Val :=
  ⟨nextMem s.memory p.2, Function.update s.buffer p.1 (nextBuf (s.buffer p.1) p.2)⟩

/-- Every read of a tagged trace that finds no buffered write to its location returns
the shared memory at that point. Buffers and memory evolve by `tnext`. -/
def ReadsShared : State Tid Loc Val → List (Tid × Act Loc Val) → Prop
  | _, [] => True
  | s, p :: tr => ReadOk s.memory (s.buffer p.1) p.2 ∧ ReadsShared (tnext s p) tr

end Machine

/-- The observable events of a tagged trace (`δ` and global writes are silent). -/
def observe (tr : List (Tid × Act Loc Val)) : List (Event Tid Loc Val) :=
  tr.filterMap fun p => toEvent p.1 p.2

/-- The actions of thread `t` in a tagged trace. -/
def proj [DecidableEq Tid] (t : Tid) (tr : List (Tid × Act Loc Val)) : List (Act Loc Val) :=
  tr.filterMap fun p => if p.1 = t then some p.2 else none

/-- A single thread's trace, tagged with `t`. -/
def tag (t : Tid) (Λ : List (Act Loc Val)) : List (Tid × Act Loc Val) := Λ.map (t, ·)

/-! ## Denotations whose linearisations are buffer runs -/

section Sound

variable [DecidableEq Loc]

/-- Every linearisation of every pomset of the command denotation `S` is a `BufRun`
from the start buffer to the result buffer. -/
def BufSound (S : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) : Prop :=
  ∀ L P L' Λ, (P, L') ∈ S L → P.IsLinearization Λ → BufRun L Λ L'

/-- `BufSound` for expression denotations, which also return a value. -/
def BufSoundE {A : Type*} (S : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)) : Prop :=
  ∀ L P a L' Λ, (P, a, L') ∈ S L → P.IsLinearization Λ → BufRun L Λ L'

end Sound

/-- The fragment without fork/join `∥`: every pomset of `P_T` is one thread's. -/
def SingleThread : Cmd Loc Val → Prop
  | .skip | .assign _ _ => True
  | .seq c₁ c₂ | .ite _ c₁ c₂ => SingleThread c₁ ∧ SingleThread c₂
  | .par _ _ => False
  | .whileDo _ c => SingleThread c

/-! ## Data of the checked examples

Thread `false`; locations `x = false` and `y = true`. -/

namespace Examples

open Pomset

/-- Thread `false` with locations `x = false`, `y = true`, integer values. -/
abbrev S := State Bool Bool ℤ

/-- Zero memory, empty buffers. -/
def zero : S := ⟨fun _ => 0, fun _ => []⟩

/-- The `P_TSO` pomset `δ → x̄:=1 → x:=1` of `x := 1` (`Example33.store_ptso`). -/
noncomputable abbrev storePomset : TPomset Bool ℤ :=
  seq (seq (Buf.pomset [])
      (seq (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])) (single (.bufWrite false 1))))
    (Buf.pomset [(false, 1)])

/-- Its linearisation. -/
def storeTrace : List (Act Bool ℤ) := [.skip, .bufWrite false 1, .write false 1]

/-- A machine state whose thread `false` has buffered `x := 3; y := 2` over zero memory. -/
def buffered : S := ⟨fun _ => 0, fun t => if t = false then [(false, 3), (true, 2)] else []⟩

/-- Both stores buffered, then both loads read the initial `0`. -/
def sbTrace : List (Bool × Act Bool ℕ) :=
  [(false, .bufWrite false 1), (true, .bufWrite true 1), (false, .read true 0),
    (true, .read false 0)]

/-- The state after `sbTrace`: memory unchanged, one store pending per thread. -/
def sbFinal : State Bool Bool ℕ :=
  ⟨fun _ => 0, fun t => if t then [(true, 1)] else [(false, 1)]⟩

end Examples

end Silmaril.X86.MemoryModel.SparcTsoFifo
