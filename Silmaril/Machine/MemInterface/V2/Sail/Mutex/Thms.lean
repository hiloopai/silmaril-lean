module

public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Mutex.Projection
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Mutex.Protection
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Mutex.ReleaseAcquire
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Mutex.StoreBuffer

/-! # Ownership, synchronization and publication on actual Sail executions -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Mutex

open Silmaril.X86.MemoryModel.Tso
open Control V2.X86

variable {T Q S V : Type}

/-- Local simulation obligations for a future lock implementation. -/
theorem refines_iff {C F : Type} (M : Model T) (P : Program interface T Q)
    (L : Cslib.LTS C (Tick T (WordEvent T ⊕ F)))
    (project : C → Q × M.base.State) (emit : F → List (WordEvent T)) :
    Refines M P L project emit ↔ ∀ a z b, L.Tr a z b →
      Visible.Runs (P.run M.handle M.base.env) (project a)
        (Extension.expand emit (Visible.events [z])) (project b) :=
  (Extension.project_iff L (P.run M.handle M.base.env) project emit).symm

/-- A release and subsequent acquire link the two accesses, even across
arbitrarily many intervening actions. The protocol checks legality separately. -/
theorem handoff_hb (e f : XEvent T) (k : Nat) (xs ys zs : List (RaceUB.Action T)) :
    RaceUB.HB e (xs ++ action (e.thread, .unlock k) ::
      (ys ++ action (f.thread, .lock k) :: zs)) f :=
  Proofs.handoff_hb e f k xs ys zs

variable [DecidableEq T]

/-! ## Restriction and projection -/

theorem forget_extend (H : Handler x86Interface T (XEvent T) S) (env : S → S → Prop)
    (vis : Visibility T S V) :
    (forget T).obj (extend H env vis) = Extension.frame ⟨S, H, env⟩ (Locks T V) := rfl

/-- Exact recovery at any fixed lock state, in particular the empty one. -/
theorem memory_only (H : Handler x86Interface T (XEvent T) S) (env : S → S → Prop)
    (vis : Visibility T S V) (l : Locks T V) (P : Program x86Interface T Q)
    (a b : Q × S) (es : List (XEvent T)) :
    Visible.Runs ((P.map (Extension.inl x86Interface api)).run
      (extend H env vis).handle (extend H env vis).base.env)
        (a.1, a.2, l) (es.map Sum.inl) (b.1, b.2, l) ↔ Visible.Runs (P.run H env) a es b :=
  (Extension.memory_visible (extend H env vis) P _ es _).trans
    (Extension.frame_visible ⟨S, H, env⟩ l P a es b)

variable {P : Program interface T Q} {es : List (WordEvent T)}

/-- An SC mutex execution embeds into TSO with empty endpoint FIFOs. -/
theorem of_sc {a b : Q × (Mem × Locks T Unit)}
    (run : Visible.Runs (P.run sc.handle sc.base.env) a es b) :
    Visible.Runs (P.run tso.handle tso.base.env) (a.1, xembed a.2.1, a.2.2)
      es (b.1, xembed b.2.1, b.2.2) :=
  Extension.Model.Hom.visible (M := ⟨_, sc.handle, sc.base.env⟩)
    (N := ⟨_, tso.handle, tso.base.env⟩)
    ⟨scToTso.base.fn, Extension.Extended.Hom.handles scToTso, scToTso.base.steps⟩ P run

/-- Mixed runs project one way. Hidden control guesses successful mutex replies. -/
theorem sc_erase {a b : Q × (Mem × Locks T Unit)}
    (run : Visible.Runs (P.run sc.handle sc.base.env) a es b) :
    Visible.Runs ((Extension.hide P).run Control.sc noEnv) (a.1, a.2.1)
      (Extension.expand (fun _ => []) es) (b.1, b.2.1) :=
  Proofs.erase (vis := scSync) (fun h => h) run

/-- Pending buffers and independent propagation are retained. -/
theorem tso_erase {a b : Q × (XState T × Locks T Unit)}
    (run : Visible.Runs (P.run tso.handle tso.base.env) a es b) :
    Visible.Runs ((Extension.hide P).run Control.tso XFlush) (a.1, a.2.1)
      (Extension.expand (fun _ => []) es) (b.1, b.2.1) :=
  Proofs.erase (vis := tsoSync) (fun h => h.2) run

/-- RA projects to a synchronized execution retaining the handoff edges. -/
theorem ra_protocol {a b : Q × (RA.State T × Locks T Views)}
    (run : Visible.Runs (P.run ra.handle ra.base.env) a es b) :
    Execution RaceUB.Protocol.RAStep (raState a.2)
      (es.map (Sum.elim RaceUB.Action.mem action)) (raState b.2) :=
  Proofs.ra_protocol run

/-! ## Ownership and happens-before -/

@[simp] theorem lock_iff (w w' : Owners T) (t : T) (k : Nat) :
    Transfer w (t, .lock k) w' ↔ w k = none ∧ w' = Function.update w k (some t) :=
  Proofs.lock_iff w w' t k

@[simp] theorem unlock_iff (w w' : Owners T) (t : T) (k : Nat) :
    Transfer w (t, .unlock k) w' ↔ w k = some t ∧ w' = Function.update w k none :=
  Proofs.unlock_iff w w' t k

/-- Every successful finite run respects the ownership protocol. -/
theorem ownership {H : Handler x86Interface T (XEvent T) S} {env : S → S → Prop}
    {vis : Visibility T S V} {a b : Q × (S × Locks T V)}
    (run : Visible.Runs (P.run (extend H env vis).handle (extend H env vis).base.env) a es b) :
    Execution OwnerStep a.2.2.owner es b.2.2.owner :=
  Proofs.ownership run

variable {w w' : Owners T} {k x : Nat}

/-- Until the owner releases, no thread (including that owner) can acquire. -/
theorem exclusion {t : T} (run : Execution OwnerStep w es w') (held : w k = some t)
    (noRelease : .inr (t, .unlock k) ∉ es) :
    w' k = some t ∧ ∀ u, .inr (u, .lock k) ∉ es :=
  Proofs.exclusion run held noRelease

/-- The protocol alone transports HB between accesses under the same mutex. -/
theorem protected_hb {e f : XEvent T} (run : Execution OwnerStep w es w')
    (src : w k = some e.thread) (dst : w' k = some f.thread) :
    RaceUB.HB e (es.map (Sum.elim RaceUB.Action.mem action)) f :=
  Proofs.protected_hb run src dst

/-- No first race at this plain offer under either policy. No reply or
final-state drainage is required. Each byte can use a different mutex. -/
theorem protected_no_race (p : RaceUB.Policy) (f : XEvent T)
    (run : Execution OwnerStep w es w')
    (guard : ∀ x, RaceUB.Covers f x → ∃ k, Protected k x (w k) es ∧ w' k = some f.thread) :
    RaceUB.detects p ((es.map (Sum.elim RaceUB.Action.mem action)).foldl RaceUB.record [])
      (.mem f) = false :=
  Proofs.protected_no_race p f run guard

/-! ## Protected publication -/

variable {m : Mem} {q q' : Q}

/-- Every load of the protected byte sees the last preceding store in issue order. -/
theorem sc_publication {u : Mem × Locks T Unit}
    (run : Visible.Runs (P.run sc.handle sc.base.env) (q, scInitial m) es (q', u))
    (guard : Protected k x none es) :
    Execution (ByteStep x) (m x) es (u.1 x) :=
  Proofs.sc_publication run guard

/-- While held, the byte may be forwarded. When free, it is in shared memory. -/
theorem tso_publication {u : XState T × Locks T Unit}
    (run : Visible.Runs (P.run tso.handle tso.base.env) (q, tsoInitial m) es (q', u))
    (guard : Protected k x none es) :
    Execution (ByteStep x) (m x) es (tsoByte k x u.1 u.2) :=
  Proofs.tso_publication run guard

omit [DecidableEq T] in
/-- Under the drained observation convention the prefix view is shared memory. -/
theorem tsoFinal_byte {u : XState T × Locks T Unit} (h : tsoFinal u m) :
    tsoByte k x u.1 u.2 = m x := by
  rw [show u.1 = xembed m from h]
  unfold tsoByte
  cases u.2.owner k <;> rfl

/-- The same sequential byte specification, including the modification-order maximum. -/
theorem ra_publication {u : RA.State T × Locks T Views}
    (run : Visible.Runs (P.run ra.handle ra.base.env) (q, raInitial m) es (q', u))
    (guard : Protected k x none es) :
    Execution (ByteStep x) (m x) es (RA.finalMem u.1 x) :=
  Proofs.ra_publication run guard

end Silmaril.Machine.MemInterface.V2.Sail.Mutex
