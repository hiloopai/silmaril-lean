module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Defs
import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Thms
import Silmaril.Machine.MemInterface.V2.Sail.Futex.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open V2.X86 (x86Interface)
open Futex (empty)
open Extension (inl embedTick)

variable {T Q : Type} [DecidableEq T] (M : Model T) (shared : M.base.State → Mem)

private theorem lift_ticks (P : Control.Program x86Interface T Q) {x y : Q × M.base.State}
    {zs : List (Control.Tick T (XEvent T))} (h : (P.run M.base.handle M.base.env).MTr x zs y) :
    (run M shared (P.map (inl x86Interface ops))).MTr (x.1, x.2, empty)
      (zs.map (embedTick (Extra T))) (y.1, y.2, empty) := by
  induction h with
  | refl => exact .refl
  | @stepL x z y _ _ step _ ih =>
    refine .stepL ?_ ih
    refine ⟨(Extension.memory_step (extend M shared) P _ z _).mpr ?_, ?_⟩
    · exact Extension.Model.Hom.step (Futex.embed M.base shared) P step
    · cases z <;> simp [embedTick, Futex.enabled, empty]

private theorem unguard {P : Control.Program interface T Q}
    {x y : Q × (M.base.State × Futex.Slots T)} {zs : List (Control.Tick T (XEvent T ⊕ Extra T))}
    (h : (run M shared P).MTr x zs y) :
    (P.run (extend M shared).handle (extend M shared).base.env).MTr x zs y := by
  induction h with
  | refl => exact .refl
  | stepL step _ ih => exact .stepL step.1 ih

theorem memory_visible (P : Control.Program x86Interface T Q)
    (x y : Q × M.base.State) (es : List (XEvent T)) :
    Visible.Runs (run M shared (P.map (inl x86Interface ops)))
      (x.1, x.2, empty) (es.map Sum.inl) (y.1, y.2, empty) ↔
      Visible.Runs (P.run M.base.handle M.base.env) x es y := by
  constructor
  · rintro ⟨zs, path, seen⟩
    apply (Futex.forget_visible M.base shared P x y es).mp
    apply (Extension.memory_visible (extend M shared) P _ es _).mp
    exact ⟨zs, unguard M shared path, seen⟩
  · rintro ⟨zs, path, rfl⟩
    exact ⟨_, lift_ticks M shared P path, Extension.events_embed zs⟩

theorem extra_to_tso {t : T} {c : ops.Cmd} {r : ops.Reply c} {e : Extra T}
    {s u : Mem × Futex.Slots T} (h : (scModel T).extra t c r e s u) :
    (tsoModel T).extra t c r e (xembed s.1, s.2) (xembed u.1, u.2) := by
  cases c <;> cases e
  case inl.inl => exact ⟨h.1, sc_to_tso h.2.1, h.2.2⟩
  case inr.inr => exact (Futex.scToTso T).extra h
  case inl.inr | inr.inl => exact h.elim

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Proofs
