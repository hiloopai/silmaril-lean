module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Defs
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AtomicWord.Word
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AtomicWord.Steps

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord

open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word readWord)

variable {T : Type} {t u : T} {e f : Event T} {c d : Cmd} {old prev : Word}
    {m m' m'' : Mem} {a : Addr}

/-! ## Shared byte representation -/

@[simp] theorem bytes_length (w : Word) : (bytes w).length = 4 := rfl

theorem read_iff (m : Mem) (a : Addr) (w : Word) :
    readWord m a = some w ↔ readMem m a.val 4 = some (bytes w) :=
  Proofs.read_iff m a w

@[simp] theorem read_put (m : Mem) (a : Addr) (w : Word) : readWord (put m a w) a = some w :=
  Proofs.read_put m a w

theorem put_frame (m : Mem) (a : Addr) (w : Word) (x : Nat) (h : x < a.val ∨ a.val + 4 ≤ x) :
    put m a w x = m x :=
  Proofs.put_frame m a w x h

theorem put_back (h : readWord m a = some old) : put m a old = m :=
  Proofs.put_back h

theorem Update.after (h : Update m c old m') : readWord m' c.addr = some (c.next old) := by
  rw [h.2, read_put]

theorem Update.mismatch (h : Update m c old m') (failed : c.succeeds old = false) : m' = m := by
  simp [h.2, Cmd.next, failed, put_back h.1]

/-- Consecutive updates of the same word agree on the intervening value. -/
theorem Update.adjacent (h : Update m c old m') (g : Update m' d prev m'')
    (same : c.addr = d.addr) : prev = c.next old :=
  Option.some.inj (g.1.symm.trans (same ▸ h.after))

/-- Two consecutive fast paths on a free word cannot both succeed. -/
theorem fast_excludes (h : Update m (fast a) 0 m') (g : Update m' (fast a) old m'') :
    old = 1 ∧ m'' = m' := by
  have eq : old = 1 := h.adjacent g rfl
  exact ⟨eq, g.mismatch (by rw [eq]; rfl)⟩

/-- Marking contention before release sets the old value used to decide to wake. -/
theorem unlock_contended (h : Update m (contend a) prev m') (g : Update m' (unlock a) old m'') :
    old = 2 ∧ readWord m'' a = some 0 :=
  ⟨h.adjacent g rfl, g.after⟩

/-! ## Restriction and locked byte-machine steps -/

theorem forget_sc (T : Type) :
    (forget T).obj (scModel T) = ⟨Mem, Control.sc, Control.noEnv⟩ := rfl

theorem sc_iff : sc t c old e m m' ↔ e = ⟨t, c, old⟩ ∧ Update m c old m' :=
  Proofs.sc_iff

variable [DecidableEq T]

theorem forget_tso :
    (forget T).obj (tsoModel T) = ⟨XState T, Control.tso, XFlush⟩ := rfl

theorem forget_ra :
    (forget T).obj (raModel T) = ⟨RA.State T, RA.handler, RA.noEnv⟩ := rfl

/-- No hidden flush and no forwarding at the linearization point. -/
theorem tso_iff {s s' : XState T} :
    tso t c old e s s' ↔ e = ⟨t, c, old⟩ ∧ s.buffer t = [] ∧
      Update s.memory c old s'.memory ∧ s'.buffer = s.buffer :=
  Proofs.tso_iff

theorem tso_visible {s s' : XState T} (h : tso t c old e s s') :
    viewMem s' t = s'.memory :=
  Proofs.tso_visible h

theorem sc_to_tso (h : sc t c old e m m') : tso t c old e (xembed m) (xembed m') :=
  tso_iff.mpr ⟨h.1, rfl, (sc_iff.mp h).2, rfl⟩

open CategoryTheory in
/-- One simulation handles both ordinary requests and atomic updates. -/
@[expose] def scToTso : scModel T ⟶ tsoModel T where
  base := ⟨xembed, fun h => ⟨h.1, V2.X86.Bridge.sc_to_tso_handler _ _ _ _ _ h.2⟩, fun h => h.elim⟩
  extra := fun h => sc_to_tso h

theorem forget_scToTso : ((forget T).map scToTso).fn = xembed := rfl

/-! ## RA coherence and visibility -/

omit [DecidableEq T] in
theorem ready_initial (a : Addr) (m : Mem) : Ready a (RA.initial (T := T) m) := by
  refine ⟨fun _ _ _ => ⟨rfl, le_rfl⟩, fun n => ⟨n + 1, by omega, ?_⟩⟩
  simp [RA.initial]

variable {s s' s'' s''' : RA.State T}

/-- A sequence of one-word operations can continue from a coherent mapped word. -/
theorem ra_possible (t : T) (ready : Ready c.addr s) (data : readWord (RA.finalMem s) c.addr = some old) :
    ∃ s', ra t c old ⟨t, c, old⟩ s s' ∧ Ready c.addr s' :=
  Proofs.ra_possible t ready data

theorem ra_update (h : ra t c old e s s') :
    Update (RA.finalMem s) c old (RA.finalMem s') :=
  Proofs.ra_update h

theorem ra_mismatch (h : ra t c old e s s') (failed : c.succeeds old = false) :
    s'.history = s.history ∧ s'.latest = s.latest ∧
      ∀ x, ¬ RA.InSpan c.addr.val 4 x → s'.view t x = s.view t x :=
  Proofs.ra_mismatch h failed

theorem ra_acquire (h : ra t c old e s s') (acq : c.acquires old = true) (x : Nat) :
    prior s c.addr x ≤ s'.view t x :=
  Proofs.ra_acquire h acq x

theorem ra_release (h : ra t c old e s s') (rel : c.op = .exchangeRelease) (x : Nat) :
    s.view t x ≤ prior s' c.addr x :=
  Proofs.ra_release h rel x

/-- An intervening RMW at this address cannot discard a published view. -/
theorem ra_carries (h : ra t c old e s s') (x : Nat) :
    prior s c.addr x ≤ prior s' c.addr x :=
  Proofs.ra_carries h x

/-- A successful acquire following the unlock inherits the writer's lower bounds. -/
theorem ra_handoff (rel : ra t (unlock c.addr) prev e s s') (take : ra u c old f s' s'')
    (acq : c.acquires old = true) (x : Nat) : s.view t x ≤ s''.view u x :=
  (ra_release rel rfl x).trans (ra_acquire take acq x)

theorem ra_frame (h : ra t c old e s s') {x : Nat} (hx : ¬ RA.InSpan c.addr.val 4 x) :
    s'.latest x = s.latest x ∧ RA.finalMem s' x = RA.finalMem s x :=
  Proofs.ra_frame h hx

/-- If the releasing thread saw the latest disjoint payload, the next ordinary Sail
load by the acquiring thread must return it. -/
theorem ra_load_visible {req : V2.X86.x86Interface.Cmd} {r : V2.X86.x86Interface.Reply req}
    {p : Nat} {bs : List Byte} (rel : ra t (unlock c.addr) prev e s s')
    (take : ra u c old f s' s'') (acq : c.acquires old = true)
    (disjoint : ∀ x, RA.InSpan p bs.length x → ¬ RA.InSpan c.addr.val 4 x)
    (seen : ∀ x, RA.InSpan p bs.length x → s.latest x ≤ s.view t x)
    (read : RA.handler u req r (.load u p bs) s'' s''') :
    readMem (RA.finalMem s) p bs.length = some bs :=
  Proofs.ra_load_visible rel take acq disjoint seen read

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord
