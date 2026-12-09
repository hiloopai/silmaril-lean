module

public import Silmaril.Process.Mt.Drf.Own.Example.Defs
import Silmaril.Proofs.Process.Mt.Drf.Own

/-!
# A privately buffered process (proofs)

The header is `Silmaril/Process/Mt/Drf/Own/Example/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Own.Example

open Silmaril.Process (Memory)
open Silmaril.Process.Mt
open Silmaril.Process.Mt.Own
open Silmaril.Process.Mt.Own.Example
open Silmaril.Proofs.Process.Mt.Own

theorem others_ne {t a : Nat} (h : Others exOwn t a) : a ≠ t :=
  fun hat => let ⟨_, hu, h⟩ := h; hu (h.symm.trans hat)

theorem stored_frame {B : Nat → Prop} {m n : Memory} {t : Nat} (h : AgreeOff B n m)
    (hB : ∀ a, B a → a ≠ t) : MemFrame B m n (stored t m) (stored t n) := by
  refine ⟨⟨h.1.symm, fun a ha => install_congr (.inl (h.2 a ha).symm)⟩,
    fun a ha => install_out ?_, fun a ha => install_out ?_⟩ <;>
  · have := hB a ha
    simp only [List.length_cons, List.length_nil]
    omega

theorem stored_writes (t : Nat) (m : Memory) : overlay m (writesOf [ev t] (stored t m)) = stored t m := by
  simp [writesOf, ev, stored, overlay, Memory.install, Silmaril.X86.MemEvent.Kind.writes]

theorem exDisc : Disc ex exP (Base.none Unit) exC0 exOwn where
  disj _ _ _ h1 h2 := h1.symm.trans h2
  plainOk := by
    intro t s m g s' es m' hs
    cases hs
    exact ⟨rfl, fun es' he _ => by cases he; exact stored_writes t m⟩
  wr := by
    intro A _ t r s _ _ m _ s' es m' hs _ a ha
    cases hs
    obtain ⟨e, he, -, h1, h2⟩ := ha
    simp only [List.mem_singleton] at he
    subst he
    simp only [ev] at h1 h2
    show a = t
    omega
  step := by
    intro A _ t r s _ _ m hm s' es m' hs
    cases hs
    exact ⟨_, .store, stored_frame hm fun _ => others_ne⟩
  lib := by
    intro A _ t r s _ _ m _ s' m' g' hs
    cases hs
  ctl := by
    intro A _ t r s _ _ m _ o hc hs
    cases hs
    · exact hc.elim
    · exact .gettid
  kern := by
    intro A _ t r s _ _ nr args k ch hs hnr
    cases hs
    simp [nrGettid, nrFutex, nrClone, nrExit] at hnr
  pre := by
    intro A _ t p sp hp
    simp [exP] at hp
  post := by
    intro A _ t p sp hp
    simp [exP] at hp
  base := by
    intro A _ t nr args m _ ret m' g' hb
    exact hb.elim

/-- A store of thread `t`, at pc `0`: buffered. -/
theorem store_step (C : MtCfg ex.St Unit tso.S) (t : Nat) (hl : C.Live ex)
    (ht : C.th t = some { st := .run (0 : Nat) }) :
    MtStep ex tso exP (Base.none Unit) C
      { C with
        th := setTh C.th t { st := .run (1 : Nat) }
        ms := { C.ms with
          buf := upd C.ms.buf t (C.ms.buf t ++ writesOf [ev t] (stored t (tso.view C.ms t))) } } :=
  MtStep.user (C := C) (t := t) (r := { st := .run (0 : Nat) }) (s := (0 : Nat)) (s' := (1 : Nat))
    (es := some [ev t]) (m := stored t (tso.view C.ms t)) hl ht rfl ExStep.store
    ⟨overlay_regions _ _, by simp [barrier, ev]⟩

/-- `gettid` of thread `t`, at pc `1`, with its buffer drained. -/
theorem gettid_step (C : MtCfg ex.St Unit tso.S) (t : Nat) (hl : C.Live ex)
    (ht : C.th t = some { st := .run (1 : Nat) }) (hy : C.ms.buf t = []) :
    MtStep ex tso exP (Base.none Unit) C { C with th := setTh C.th t { st := .run (2 : Nat) } } :=
  MtStep.gettid (C := C) (t := t) (r := { st := .run (1 : Nat) }) (s := (1 : Nat)) (args := [])
    (k := fun _ => (2 : Nat)) (ch := (2 : Nat)) hl ht rfl hy ExStep.gettid

/-- Thread `1` stores: its write is in its store buffer. -/
theorem ex_step1 : ∃ c, MtStep ex tso exP (Base.none Unit) exC0.toTso c ∧ c.ms.buf 1 ≠ [] :=
  ⟨_, store_step exC0.toTso 1 ⟨rfl, rfl⟩ rfl, by simp [upd, writesOf, ev, Silmaril.X86.MemEvent.Kind.writes]⟩

/-- Both threads store; thread `2` drains its own buffer and calls `gettid`; thread `1`'s store
is still buffered. -/
theorem ex_pending : ∃ c, MtReach ex tso exP (Base.none Unit) exC0.toTso c ∧ c.ms.buf 1 ≠ [] ∧
    ∃ r, c.th 2 = some r ∧ r.st = .run (2 : Nat) := by
  refine ⟨_, (((Relation.ReflTransGen.single (store_step exC0.toTso 1 ⟨rfl, rfl⟩ rfl)).tail
    (store_step _ 2 ⟨rfl, rfl⟩ rfl)).tail
    (MtStep.flush ⟨2, _, _, rfl, rfl⟩)).tail (gettid_step _ 2 ⟨rfl, rfl⟩ rfl rfl), ?_, _, rfl, rfl⟩
  simp [upd, writesOf, ev, Silmaril.X86.MemEvent.Kind.writes]

end Silmaril.Proofs.Process.Mt.Own.Example
