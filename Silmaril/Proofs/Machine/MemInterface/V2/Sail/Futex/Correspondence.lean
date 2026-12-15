module

public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Models
import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Futex.Proofs

open Silmaril.X86.MemoryModel.Tso (Mem)
open Control (Tick Program)
open Visible (Runs)
open Cslib (LTS)

variable {I : Interface.{0, 0}} {T E Q : Type} [DecidableEq T]
    {M : Extension.Model I T E} {shared : M.State → Mem}
    {s v : Q × (M.State × Slots T)} {zs : List (Tick T (E ⊕ Event T))}
    {ws : List (E ⊕ Event T)}

private theorem unguard {P : Program (Extension.sum I interface) T Q}
    (h : Runs (run M shared P) s ws v) :
    Runs (P.run (extend M shared).handle (extend M shared).base.env) s ws v := by
  obtain ⟨ticks, path, rfl⟩ := h
  refine ⟨ticks, ?_, rfl⟩
  induction path with
  | refl => exact .refl
  | stepL step _ ih => exact .stepL step.1 ih

private theorem guard_empty {P : Program I T Q}
    (h : ((P.map (Extension.inl I interface)).run
      (extend M shared).handle (extend M shared).base.env).MTr s zs v)
    (initial : s.2.2 = empty) :
    v.2.2 = empty ∧ (run M shared (P.map (Extension.inl I interface))).MTr s zs v := by
  induction zs generalizing s with
  | nil =>
    rw [LTS.MTr.nil_eq _ h] at initial ⊢
    exact ⟨initial, .refl⟩
  | cons z zs ih =>
    obtain ⟨w, hz, rest⟩ := LTS.MTr.cons_iff.mp h
    have hw : s.2.2 = w.2.2 := by
      rw [Extension.memory_run] at hz
      cases z with
      | silent _ => exact congrArg Prod.snd hz.2
      | env => exact hz.2.2
      | effect t e =>
        obtain ⟨_, _, _, step⟩ := hz
        cases e with
        | inl _ => exact step.2.2
        | inr _ => exact False.elim step
    obtain ⟨hv, rest⟩ := ih rest (hw.symm.trans initial)
    refine ⟨hv, .stepL ⟨hz, ?_⟩ rest⟩
    cases z with
    | silent t => exact congrFun initial t
    | env | effect => trivial

theorem memory_image (M : Extension.Model I T E) (shared : M.State → Mem)
    (P : Program I T Q) (x : Q × M.State) (ws : List (E ⊕ Event T))
    (y : Q × (M.State × Slots T)) :
    Runs (run M shared (P.map (Extension.inl I interface))) (x.1, x.2, empty) ws y ↔
      y.2.2 = empty ∧ ∃ es, Runs (P.run M.handle M.env) x es (y.1, y.2.1) ∧
        es.map Sum.inl = ws := by
  constructor
  · intro h
    obtain ⟨es, mem, eq⟩ := (Extension.memory_image (extend M shared) P ..).mp (unguard h)
    obtain ⟨_, path, _⟩ := unguard h
    exact ⟨(guard_empty path rfl).1, es, Extension.Model.Hom.visible (project M shared) P mem, eq⟩
  · rcases y with ⟨q, m, w⟩
    rintro ⟨rfl, es, mem, rfl⟩
    have lift := Extension.Model.Hom.visible (embed M shared) P mem
    obtain ⟨ticks, path, eq⟩ := (Extension.memory_visible (extend M shared) P ..).mpr lift
    exact ⟨ticks, (guard_empty path rfl).2, eq⟩

theorem erase_visible {P : Program (Extension.sum I interface) T Q}
    (h : Runs (run M shared P) s ws v) :
    Runs ((Extension.hide P).run M.handle M.env) (s.1, s.2.1)
      (Extension.expand (fun _ => []) ws) (v.1, v.2.1) := by
  apply Extension.erase_visible (extend M shared) P (project M shared) _ (unguard h)
  intro t a r f x y extra
  change Relation.ReflTransGen M.env x.1 y.1
  rw [extra.2.2]

end Silmaril.Machine.MemInterface.V2.Sail.Futex.Proofs
