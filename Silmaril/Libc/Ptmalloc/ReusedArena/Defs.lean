module

/-! # ptmalloc `reused_arena`: the `main_arena.next` scan as a typed interaction tree

glibc 2.39 `malloc/arena.c` (`reused_arena`, lines 756–815 at tag `glibc-2.39`, file sha256
`81b608d7eff41299a50f0b6e265d2bd6860f95f324fde89826ea2841062cf1bb`; Ubuntu's 2.39-0ubuntu8.9
patches were not audited, but the pinned code below has the same shape) looks for an
uncontended arena by walking the circular `main_arena.next` list from the static cursor
`next_to_use`:

```c
result = next_to_use;
do {
    if (!__libc_lock_trylock (result->mutex)) goto out;
    result = result->next;                 /* FIXME: data race, see _int_new_arena */
} while (result != next_to_use);
if (result == avoid_arena) result = result->next;
__libc_lock_lock (result->mutex);
out: ...
```

This module outlines only that scan, from the loaded cursor to the `out:` label. Each shared
access is an explicit request of a finite typed tree (`Tree`), and the program is the control
graph of four blocks (`Pc`) that correspond to the blocks of the pinned Ubuntu
2.39-0ubuntu8.9 code, where `reused_arena` is inlined into `arena_get2`
(`Silmaril.Libc.Ptmalloc.ReusedArena.Pinned`). `head`, `step` and `avoid` are
binary-validated (`Pinned.Thms`, composed per instruction in `Pinned.Scan.Thms`); `wait`
corresponds by inspection of the disassembly only:

* `head` (`0xaa445`): `trylock (cur)`; acquired leaves at `out:`, otherwise `step`.
* `step` (`0xaa56b`): `n ← next (cur)`, then a fresh `c ← cursor`; `n ≠ c` loops to `head`
  with `cur := n`, otherwise `avoid` with `cur := n`. The C condition
  `result != next_to_use` reads `next_to_use` on every test, and so does the pinned code (the
  `lock cmpxchg` before it is a compiler barrier, so the load is not hoisted): the stop point is
  a value read concurrently, not the value the scan started from. The IR does the same.
* `avoid` (`0xaa57f`): if `cur = avoid` then `cur := next (cur)`.
* `wait` (`0xaa588`): blocking `lock (cur)`, then leave at `out:`.

`out:` (free-list bookkeeping, `attached_threads`, `thread_arena`, the cursor update) and the
entry (the first cursor load and its `&main_arena` default) are outside this IR.

**Meaning of answers.** An answer is the value one access returned. `next a` and `cursor` are
plain 8-byte loads that race with `_int_new_arena` and with other scanners; the IR does not
assume C data-race freedom or any snapshot of the list. What an answer may be is a separate
hypothesis on the trace: `Stable` (a fixed ring and a fixed cursor, which yields termination and
a one-pass order) or `LiveEnv` (each answer is a published arena, which yields only footprint
safety). `trylock` and `lock` are named abstract operations on `a->mutex`; their lock protocol
is not modelled here (see the low-level lock developments), only which word they touch.
-/

@[expose] public section

namespace Silmaril.Libc.Ptmalloc.ReusedArena

/-- Arena addresses: the 64-bit values of `mstate` pointers, as naturals. -/
abbrev Addr := Nat

/-- The shared accesses of the scan. -/
inductive Req where
  /-- A plain 8-byte load of the static `next_to_use`. -/
  | cursor
  /-- `__libc_lock_trylock (a->mutex)`: one locked 4-byte compare-exchange at `a`. -/
  | trylock (a : Addr)
  /-- A plain 8-byte load of `a->next` (offset `nextOff`). -/
  | next (a : Addr)
  /-- `__libc_lock_lock (a->mutex)`: blocks until the mutex at `a` is acquired. -/
  | lock (a : Addr)
  deriving DecidableEq, Repr

/-- The answer type of each request: the loaded word, or whether the trylock acquired. -/
def Req.Ans : Req → Type
  | .cursor => Addr
  | .trylock _ => Bool
  | .next _ => Addr
  | .lock _ => Unit

/-- A finite typed interaction tree over `Req`. -/
inductive Tree (α : Type) where
  | ret (a : α)
  | vis (r : Req) (k : r.Ans → Tree α)

/-- An access together with the answer it received. -/
abbrev Ev := Σ r : Req, r.Ans

/-- `Tree.Runs t es a`: `t` makes exactly the accesses `es` (with their answers) and returns
`a`. -/
inductive Tree.Runs {α : Type} : Tree α → List Ev → α → Prop where
  | ret (a : α) : Tree.Runs (.ret a) [] a
  | vis {r : Req} {k : r.Ans → Tree α} {x : r.Ans} {es : List Ev} {a : α} :
      Tree.Runs (k x) es a → Tree.Runs (.vis r k) (⟨r, x⟩ :: es) a

/-- The program points: the four blocks of the scan. -/
inductive Pc where
  | head | step | avoid | wait
  deriving DecidableEq, Repr

/-- A scan state: a program point and the current arena (`result`, `rbx` in the pinned code). -/
abbrev St := Pc × Addr

/-- Leaving the scan at `out:` with the arena whose mutex the thread now holds. -/
inductive Exit where
  /-- `trylock` acquired this arena. -/
  | acquired (a : Addr)
  /-- Every probed `trylock` failed and the blocking `lock` returned on this arena. -/
  | waited (a : Addr)
  deriving DecidableEq, Repr

/-- The arena whose mutex is held on exit. -/
def Exit.arena : Exit → Addr
  | .acquired a | .waited a => a

/-- The four blocks, each a finite tree returning the next state or the exit. -/
def block (avoid : Addr) : St → Tree (St ⊕ Exit)
  | (.head, a) => .vis (.trylock a) fun (ok : Bool) =>
      cond ok (.ret (.inr (.acquired a))) (.ret (.inl (.step, a)))
  | (.step, a) => .vis (.next a) fun (n : Addr) => .vis .cursor fun (c : Addr) =>
      if n = c then .ret (.inl (.avoid, n)) else .ret (.inl (.head, n))
  | (.avoid, a) =>
      if a = avoid then .vis (.next a) fun (n : Addr) => .ret (.inl (.wait, n))
      else .ret (.inl (.wait, a))
  | (.wait, a) => .vis (.lock a) fun (_ : Unit) => .ret (.inr (.waited a))

/-- `Reach avoid k s es t`: `k` whole blocks lead from `s` to `t` with accesses `es`. -/
inductive Reach (avoid : Addr) : Nat → St → List Ev → St → Prop where
  | refl (s : St) : Reach avoid 0 s [] s
  | tail {k : Nat} {s t u : St} {es es' : List Ev} :
      Reach avoid k s es t → (block avoid t).Runs es' (.inl u) → Reach avoid (k + 1) s (es ++ es') u

/-- A complete scan: blocks from `s`, then a block that leaves with `e`. -/
def Runs (avoid : Addr) (s : St) (es : List Ev) (e : Exit) : Prop :=
  ∃ k t es₁ es₂, Reach avoid k s es₁ t ∧ (block avoid t).Runs es₂ (.inr e) ∧ es = es₁ ++ es₂

/-- The arenas probed by `trylock`, in order. -/
def probes : List Ev → List Addr
  | [] => []
  | ⟨.trylock a, _⟩ :: es => a :: probes es
  | _ :: es => probes es

/-! ## Stable rings -/

/-- `link` is a ring through the distinct arenas `ring`: each arena's link is the next one,
the last one's is the first. -/
structure IsRing (link : Addr → Addr) (ring : List Addr) : Prop where
  nodup : ring.Nodup
  ne : ring ≠ []
  succ : ∀ i (h : i < ring.length), link ring[i] = ring[(i + 1) % ring.length]'(Nat.mod_lt _ (by omega))

/-- An access answered by a stable list and cursor: every `next a` returned `link a` and every
cursor load returned `c`; the lock operations are unconstrained. -/
def Stable (link : Addr → Addr) (c : Addr) : Ev → Prop
  | ⟨.next a, n⟩ => n = link a
  | ⟨.cursor, n⟩ => n = c
  | _ => True

/-- Whether every `trylock` in the accesses failed. -/
def AllFailed (es : List Ev) : Prop :=
  ∀ a, (⟨.trylock a, true⟩ : Ev) ∉ es

/-! ## Published arenas and footprints -/

/-- The offset of `next` in `struct malloc_state` (glibc 2.39, x86-64). -/
def nextOff : Nat := 0x870

/-- The size of `struct malloc_state` (glibc 2.39, x86-64). -/
def stateSize : Nat := 0x898

/-- An abstract set of published arenas: every member is 8-aligned. glibc never unlinks or
frees an arena, so the published set only grows. -/
structure Published where
  mem : Addr → Prop
  aligned : ∀ a, mem a → a % 8 = 0

/-- Answers consistent with the published set: a cursor load and a `next` load of a published
arena return published arenas. This says nothing about *which* published arena: concurrent
publication may change links and the cursor between any two loads. -/
def LiveEnv (P : Published) : Ev → Prop
  | ⟨.next a, n⟩ => P.mem a → P.mem n
  | ⟨.cursor, n⟩ => P.mem n
  | _ => True

/-- The arena an access touches (`none` for the cursor). -/
def Req.arena : Req → Option Addr
  | .cursor => none
  | .trylock a | .next a | .lock a => some a

/-- The byte range `[start, start + len)` an access reads or writes, given the cursor's
address `cursorAddr`. -/
def Req.footprint (cursorAddr : Nat) : Req → Nat × Nat
  | .cursor => (cursorAddr, 8)
  | .trylock a | .lock a => (a, 4)
  | .next a => (a + nextOff, 8)

/-! ## Publication (`_int_new_arena`) -/

/-- Update one link. -/
def setLink (link : Addr → Addr) (a v : Addr) : Addr → Addr :=
  fun x => if x = a then v else link x

/-- The two stores of `_int_new_arena` under `list_lock`, in program order:
`a->next = main_arena.next`, then (after `atomic_write_barrier`) `main_arena.next = a`. -/
def publish₁ (link : Addr → Addr) (main a : Addr) : Addr → Addr :=
  setLink link a (link main)

/-- After both stores. -/
def publish₂ (link : Addr → Addr) (main a : Addr) : Addr → Addr :=
  setLink (publish₁ link main a) main a

/-- A list of arenas is closed under links. -/
def Closed (link : Addr → Addr) (pub : List Addr) : Prop :=
  ∀ a ∈ pub, link a ∈ pub

end Silmaril.Libc.Ptmalloc.ReusedArena
