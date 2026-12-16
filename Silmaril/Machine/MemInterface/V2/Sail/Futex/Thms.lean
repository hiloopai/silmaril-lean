module

public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Models
public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms
public import Silmaril.Machine.MemInterface.V2.X86.Bridge.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Futex.Correspondence
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Futex.Protocol
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.Futex.Schedule

/-!
# Safety of the Sail futex protocol

The two serialization orders have different hypotheses. After publication
the word must still differ **at comparison**. After registration a wake
must reach the waiter, for example because its bound covers the queue.
-/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Futex

open Silmaril.X86.MemoryModel.Tso (Mem)
open Control (Tick Program)

variable {T : Type} [DecidableEq T] {a : Addr} {t u : T}
    {n k : Nat} {r : WaitResult} {x y : Word}

section Protocol

variable {m : Mem} {w v : Slots T}

/-- There is no interval between a matching check and registration. -/
theorem wait_eq (h : Step m w (.wait t a x r) v) (eq : readWord m a = some x) :
    r = .pending ∧ v t = .pending a :=
  Proofs.wait_eq h eq

theorem wait_ne (h : Step m w (.wait t a x r) v) (val : readWord m a = some y) (ne : y ≠ x) :
    r = .mismatch ∧ v = w ∧ v t = .idle :=
  Proofs.wait_ne h val ne

/-- No finite-thread assumption is needed to choose a bounded set. -/
theorem wake_possible (idle : w t = .idle) (m : Mem) (a : Addr) (n : Nat) :
    ∃ k v, Step m w (.wake t a n k) v :=
  Proofs.wake_possible idle m a n

/-- Count exactly the callers newly selected by this wake. -/
theorem wake_count (h : Step m w (.wake t a n k) v) :
    k ≤ n ∧ ∃ us : Finset T, k = us.card ∧
      ∀ u, u ∈ us ↔ w u = .pending a ∧ v u = .selected a :=
  Proofs.wake_count h

/-- In particular, wake leaves no future credit on an idle slot. -/
theorem wake_frame (h : Step m w (.wake t a n k) v) (hu : w u ≠ .pending a) :
    v u = w u :=
  Proofs.wake_frame h hu

theorem wake_cover (h : Step m w (.wake t a n k) v) (hu : w u = .pending a)
    (pool : Finset T) (cover : ∀ i, w i = .pending a → i ∈ pool) (fits : pool.card ≤ n) :
    v u = .selected a :=
  Proofs.wake_cover h hu pool cover fits

/-- A sole waiter is selected by every positive wake on its key. -/
theorem wake_one (h : Step m w (.wake t a n k) v) (hu : w u = .pending a)
    (sole : ∀ i, w i = .pending a → i = u) (positive : 0 < n) : v u = .selected a :=
  wake_cover h hu {u} (fun i hi => Finset.mem_singleton.mpr (sole i hi))
    (by rw [Finset.card_singleton]; exact Nat.succ_le_of_lt positive)

theorem resume_selected (hu : w u = .selected a) :
    Step m w (.resume u a .woken) (Function.update w u .idle) :=
  ⟨hu, rfl⟩

theorem resume_spurious (hu : w u = .pending a) :
    Step m w (.resume u a .spurious) (Function.update w u .idle) :=
  ⟨hu, rfl⟩

end Protocol

variable {I : Interface.{0, 0}} {E Q : Type}
    {M : Extension.Model I T E} {shared : M.State → Mem}
    {P : Program (Extension.sum I interface) T Q}
    {s v w z : Q × (M.State × Slots T)} {zs : List (Tick T (E ⊕ Event T))}

/-- One issued command, its actual reply and one protocol transition. -/
theorem run_extra {e : Event T} :
    (run M shared P).Tr s (.effect t (.inr e)) v ↔
      ∃ c r, P.issue s.1 t (.inr c) r v.1 ∧ handler shared t c r e s.2 v.2 :=
  Proofs.run_extra

/-- Includes FIFOs, RA views and any ownership state of the model. -/
theorem extra_preserves_memory {e : Event T} (h : (run M shared P).Tr s (.effect t (.inr e)) v) :
    v.2.1 = s.2.1 := by
  obtain ⟨_, _, _, _, _, eq⟩ := run_extra.mp h
  exact eq

theorem blocked_silent (blocked : ¬ enabled t s.2) : ¬ (run M shared P).Tr s (.silent t) v :=
  fun h => blocked h.2

theorem blocked_effect {e : E ⊕ Event T} (blocked : ¬ enabled t s.2)
    (h : (run M shared P).Tr s (.effect t e) v) :
    ∃ b why, e = .inr (.resume t b why) :=
  Proofs.blocked_effect blocked h

/-- Wake before wait. Independent of the earlier wake count, comparison
after a still-visible change ends the call without registering. -/
theorem wait_after_change (h : (run M shared P).Tr s (.effect t (.inr (.wait t a x r))) v)
    (val : readWord (shared s.2.1) a = some y) (ne : y ≠ x) :
    r = .mismatch ∧ v.2.2 = s.2.2 ∧ v.2.2 t = .idle := by
  obtain ⟨_, _, _, _, step, _⟩ := run_extra.mp h
  exact wait_ne step val ne

/-- Wait before wake. Arbitrary steps may intervene. Exclude a return
of this call and cover all still-pending waiters at the wake. -/
theorem no_lost_wake
    (wait : (run M shared P).Tr s (.effect t (.inr (.wait t a x .pending))) v)
    (between : (run M shared P).MTr v zs w)
    (no : ∀ b why, .inr (.resume t b why) ∉ Visible.events zs)
    (wake : (run M shared P).Tr w (.effect u (.inr (.wake u a n k))) z)
    (pool : Finset T) (cover : ∀ i, w.2.2 i = .pending a → i ∈ pool) (fits : pool.card ≤ n) :
    z.2.2 t = .selected a :=
  Proofs.no_lost_wake wait between no wake pool cover fits

/-- Once selected, the handler continues to admit a woken resume.
No scheduling or termination guarantee follows. -/
theorem selected_persists (h : (run M shared P).MTr s zs v)
    (no : ∀ b why, .inr (.resume t b why) ∉ Visible.events zs)
    (hs : s.2.2 t = .selected a) : v.2.2 t = .selected a :=
  Proofs.selected_persists h no hs

/-! ## Restriction and mixed executions -/

open CategoryTheory
open Visible (Runs)
open Silmaril.X86.MemoryModel.Tso (xembed)

@[simp] theorem embed_project (M : Extension.Model I T E) (shared : M.State → Mem) :
    embed M shared ≫ project M shared = 𝟙 M := rfl

/-- Restriction followed by projection loses no memory-only execution
starting with idle callers. Includes private ticks and independent propagation. -/
theorem forget_visible (M : Extension.Model I T E) (shared : M.State → Mem)
    (P : Program I T Q) (x y : Q × M.State) (es : List E) :
    let N := (forget I T E).obj (extend M shared)
    Runs (P.run N.handle N.env) (x.1, x.2, empty) es (y.1, y.2, empty) ↔
      Runs (P.run M.handle M.env) x es y :=
  ⟨fun h => Extension.Model.Hom.visible (project M shared) P h,
    fun h => Extension.Model.Hom.visible (embed M shared) P h⟩

/-- All observations of the injected program in the blocking scheduler.
No futex event occurs and no slot can become occupied. -/
theorem memory_image (M : Extension.Model I T E) (shared : M.State → Mem)
    (P : Program I T Q) (x : Q × M.State) (ws : List (E ⊕ Event T))
    (y : Q × (M.State × Slots T)) :
    Runs (run M shared (P.map (Extension.inl I interface))) (x.1, x.2, empty) ws y ↔
      y.2.2 = empty ∧ ∃ es, Runs (P.run M.handle M.env) x es (y.1, y.2.1) ∧
        es.map Sum.inl = ws :=
  Proofs.memory_image M shared P x ws y

theorem memory_visible (M : Extension.Model I T E) (shared : M.State → Mem)
    (P : Program I T Q) (x y : Q × M.State) (es : List E) :
    Runs (run M shared (P.map (Extension.inl I interface))) (x.1, x.2, empty)
      (es.map Sum.inl) (y.1, y.2, empty) ↔ Runs (P.run M.handle M.env) x es y := by
  rw [memory_image]
  exact ⟨fun ⟨_, _, h, eq⟩ => (Sum.inl_injective.list_map eq) ▸ h,
    fun h => ⟨rfl, es, h, rfl⟩⟩

/-- Mixed programs project one way. The target guesses the hidden
replies in silent steps. It need not enforce the word test or blocking. -/
theorem erase_visible {ws : List (E ⊕ Event T)} (h : Runs (run M shared P) s ws v) :
    Runs ((Extension.hide P).run M.handle M.env) (s.1, s.2.1)
      (Extension.expand (fun _ => []) ws) (v.1, v.2.1) :=
  Proofs.erase_visible h

/-- A concrete arrow of the extended category. Immediate propagation
realizes SC accesses and leaves the same shared bytes at each futex call. -/
@[expose] def scToTso (T : Type) [DecidableEq T] : sc T ⟶ tso T where
  base.fn s := (xembed s.1, s.2)
  base.handles h :=
    ⟨h.1, ⟨h.2.1.1, V2.X86.Bridge.sc_to_tso_handler _ _ _ _ _ h.2.1.2⟩, h.2.2⟩
  base.steps h := False.elim h.1
  extra h := ⟨h.1, h.2.1, congrArg xembed h.2.2⟩

end Silmaril.Machine.MemInterface.V2.Sail.Futex
