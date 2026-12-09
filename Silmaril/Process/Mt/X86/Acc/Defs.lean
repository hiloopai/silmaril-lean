module

public import Silmaril.Process.Mt.X86.Defs

/-!
# Access lists for the multithreaded x86-64 process

`mtX X` runs a plain `Str9FsXN` instruction with the access list `X.acc c m` (`Mt/X86`). The
default, `none` everywhere, is sound but makes every instruction a barrier under `tso`. This
file gives the **access-list extractor** `accOf`: it follows `Str9FsXN.step`'s fetch chain
branch for branch and returns, for the instruction that branch executes, the access list
`MemEvent` defines for it:

| branch of `Str9FsXN.step`                        | access list (`MemEvent`)                   |
|--------------------------------------------------|--------------------------------------------|
| `Open.step` (`Ext`, `Ext8`)                      | `ext8Accesses`                             |
| `Ext9` new forms                                 | `ext9NewAccesses`                          |
| string forms (`movsb`, `rep movsq`, `rep stosq`) | `strAccesses`                              |
| `Str9Fs` atomic forms (`lock`, `xchg`, fences)   | `str9FsNewAccesses` (`atomic9NewAccesses`, locked tags) |
| `Str9Fs` FS forms                                | `str9FsNewAccesses` (`ext9Accesses` on the FS-relocated core) |
| `Sse9` forms                                     | `sse9Accesses`                             |
| `rep stosd`                                      | `stosdAccesses`                            |
| `Narrow9` forms                                  | `narrowAccesses`                           |

A branch whose fetch fails (not executable) has no step, and gets `none`. So every
instruction `Str9FsXN` executes gets a known access list (`Acc/Thms`: `step_acc`), and no
family falls back to `none`.

`withAcc X` is the executable's environment with these access lists. `Acc/Thms` proves that
its plain steps satisfy `ScOk` (`plainOk_scOk`), which is the hypothesis of
`Refine/Thms.tso_safe_sc`, and instantiates that theorem (`tso_safe_sc_x86`).

**The fetch.** `accOf` lists data accesses only: the instruction fetch is not among its loads,
and which instruction runs (hence the access list itself) depends on the code bytes. So
`accOf` alone cannot be `EvLocal`: two memories that agree on its read set may hold different
code. `accOfF` puts the fetch in front of the list, as a plain load of the 15-byte fetch window
at `rip` (`MemEvent.fetchEv`, the whole byte footprint of every decoder in the chain). It adds
no write and no barrier. `withAccF X` uses it.

**What is claimed of these lists** (`Acc/Thms`). The *write sets* are exact: for every step,
the memory after it changed only bytes of the write set, kept the mapping list, and has every
byte of the write set backed, so replaying the write set (`writesOf`) onto the memory before the
step gives the memory after it (`step_acc`). With the fetch, the lists are *exact access lists*
(`evLocal_accOfF`): a step can be replayed on every memory with the same mapping list and the
same bytes on the read set (code window and data loads), with the same instruction, thread
outcome and access list, patching exactly the write set. That discharges `Drf/Proc`'s
`Task.x86Acc` (`x86Acc`), and `withAccF` meets `ScOk` as well (`plainOk_scOk_fetch`).

The `locked` tags are `Atomic9.tag`'s: the `lock`-prefixed forms, `xchg` with a memory operand
(implicitly locked) and `xadd`/`cmpxchg` under `lock` are locked, and fences are `fence` events,
so all of them are barriers (`Acc/Thms`: `atomic_barrier`).
-/

@[expose] public section

namespace Silmaril.Process.Mt.X86

open Silmaril.X86 (Word State)
open Silmaril.X86.MemEvent (Event Patched ext8Accesses ext9NewAccesses sse9Accesses strAccesses
  stosdAccesses str9FsNewAccesses narrowAccesses openFetch fetchEv)

/-- **The access-list extractor**: the access list of the instruction `Str9FsXN.step` executes
at core `c` on memory `m`, following its fetch chain (`none` where the fetch fails). -/
def accOf (c : Core) (m : Memory) : Option (List Event) :=
  let s := c.core
  let a := s.rip.toNat
  match Silmaril.X86.Ext8.fetch m a with
  | .inl .undecodable =>
    match Silmaril.X86.Ext9.fetchNew m a with
    | some (some (i, n)) => some (ext9NewAccesses i s (s.rip + BitVec.ofNat 64 n))
    | some none => none
    | none =>
      match Silmaril.X86.Str9.fetchStr m a with
      | some (some (i, _)) => some (strAccesses i s)
      | some none => none
      | none =>
        match Silmaril.X86.Str9Fs.fetchNew m a with
        | some (some (i, n)) => some (str9FsNewAccesses i s n)
        | some none => none
        | none =>
          match Silmaril.X86.Sse9.fetchSse m a with
          | some (some (i, n)) => some (sse9Accesses i s (s.rip + BitVec.ofNat 64 n))
          | some none => none
          | none =>
            match Silmaril.X86.Str9FsX.fetchStosd m a with
            | some (some _) => some (stosdAccesses s)
            | some none => none
            | none =>
              match Silmaril.X86.Narrow9.fetchNew m a with
              | some (some (i, n)) => some (narrowAccesses i s (s.rip + BitVec.ofNat 64 n))
              | _ => none
  | _ => (openFetch m a).map fun p => ext8Accesses p.1 s p.2

/-- The executable's environment with the extracted access lists. -/
def Env.withAcc {γ : Type} (X : Env γ) : Env γ := { X with acc := accOf }

/-- **The fetch-aware extractor**: `accOf`'s access list with the instruction fetch in front, a
plain load of the 15-byte fetch window at `rip` (`MemEvent.fetchEv`). The fetch adds no write and
no barrier, so the write sets (and `ScOk`) are `accOf`'s; it adds the code bytes to the read set,
which `EvLocal` needs (`Acc/Thms`: `evLocal_accOfF`). -/
def accOfF (c : Core) (m : Memory) : Option (List Event) :=
  (accOf c m).map (fetchEv c.core.rip.toNat :: ·)

/-- The executable's environment with the fetch-aware access lists. -/
def Env.withAccF {γ : Type} (X : Env γ) : Env γ := { X with acc := accOfF }

/-- Two optional `Str9FsXN` successors from memories `m` and `n`: both fail, or both succeed
with the same core and XMM file, and memories patched on exactly `W` (`MemEvent.Patched`). -/
def StepRel (W : Nat → Prop) (m n : Memory) :
    Option Silmaril.X86.Sse9.XState → Option Silmaril.X86.Sse9.XState → Prop
  | none, none => True
  | some y, some y' => y.m.core = y'.m.core ∧ y.xmm = y'.xmm ∧ Patched W m y.m.memory n y'.m.memory
  | _, _ => False

end Silmaril.Process.Mt.X86
