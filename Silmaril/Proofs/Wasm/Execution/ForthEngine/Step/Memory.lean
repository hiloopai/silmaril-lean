module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Memory.Thms

/-! Representation through allocation, ordered byte writes and ordinary commands. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step.Proofs

open Core Numerics

variable {P : Profile} {ma : Nat} {mi mid out : MemInst} {im im' : Image}
  {plan : Plan} {st : Status} {need : Option Cell} {ws : List (Loc × Cell)}

theorem reserve_rep (hr : Memory.Rep mi im) (gr : Reserve P ma mi need (some mid)) :
    Memory.Rep mid im := by
  cases need with
  | none => cases gr; exact hr
  | some i =>
    cases gr with
    | enough _ => exact hr
    | grow _ hg _ => exact (hr.grow hg).1

theorem reserve_pages (gr : Reserve P ma mi need (some mid)) :
    mid.pages = max mi.pages ((need.map Room.required).getD 0) := by
  cases need with
  | none => cases gr; simp
  | some _ => exact Room.Grant.pages gr

private theorem reserve_max (gr : Reserve P ma mi need (some mid)) :
    mid.type.limits.max = mi.type.limits.max := by
  cases need with
  | none => cases gr; rfl
  | some i =>
    cases gr with
    | enough _ => rfl
    | grow _ hg _ =>
      dsimp only [MemInst.grow?] at hg
      split at hg <;> cases hg
      rfl

theorem writeMem_rep (hr : Memory.Rep mi im) (he : writeMem mi ws = some out) :
    Memory.Rep out (applyWrites im ws) ∧ out.pages = mi.pages ∧ out.type = mi.type := by
  induction ws generalizing mi im with
  | nil => cases he; exact ⟨hr, rfl, rfl⟩
  | cons w ws ih =>
    obtain ⟨q, v⟩ := w
    simp [writeMem, Option.bind_eq_some_iff] at he
    obtain ⟨bytes, written, rest⟩ := he
    obtain ⟨rep, pages, ty⟩ := ih (hr.stored written) rest
    refine ⟨rep, pages.trans ?_, ty⟩
    simp only [MemInst.pages, Logic.Core.size_store written]

theorem writeMem_exists (hr : Memory.Rep mi im) (fit : ∀ w ∈ ws, w.1.fits mi.pages) :
    ∃ out, writeMem mi ws = some out := by
  induction ws generalizing mi im with
  | nil => exact ⟨mi, rfl⟩
  | cons w ws ih =>
    obtain ⟨q, v⟩ := w
    obtain ⟨bytes, written, rep, size⟩ := hr.store (fit (q, v) (by simp)) v
    obtain ⟨out, rest⟩ := ih rep (fun w mem => by
      simpa only [MemInst.pages, size] using fit w (List.mem_cons_of_mem _ mem))
    exact ⟨out, by simp [writeMem, written, rest]⟩

theorem effect_rep (hr : Memory.Rep mi im) (h : Effect P ma mi im plan out im' st) :
    Memory.Rep out im' := by
  cases h with
  | done _ | fail _ => exact hr
  | commit grant written => exact (writeMem_rep (reserve_rep hr grant) written).1

theorem effect_pages (hr : Memory.Rep mi im) (h : Effect P ma mi im plan out im' st) :
    mi.pages ≤ out.pages := by
  cases h with
  | done _ | fail _ => exact Nat.le_refl _
  | commit grant written =>
    rw [(writeMem_rep (reserve_rep hr grant) written).2.1, reserve_pages grant]
    exact Nat.le_max_left _ _

theorem effect_max (hr : Memory.Rep mi im) (h : Effect P ma mi im plan out im' st) :
    out.type.limits.max = mi.type.limits.max := by
  cases h with
  | done _ | fail _ => rfl
  | commit grant written =>
    rw [(writeMem_rep (reserve_rep hr grant) written).2.2, reserve_max grant]

private theorem reserve_unique {o : GrowKind → Nat → Nat → Nat → Bool}
    {a b : Option MemInst} (h : Reserve (.deterministic o) ma mi need a)
    (k : Reserve (.deterministic o) ma mi need b) : a = b := by
  cases need with
  | none => exact h.trans k.symm
  | some _ => exact Room.Grant.unique h k

theorem effect_unique {o : GrowKind → Nat → Nat → Nat → Bool} {mem : MemInst}
    {next : Image} {status : Status} (h : Effect (.deterministic o) ma mi im plan out im' st)
    (k : Effect (.deterministic o) ma mi im plan mem next status) :
    out = mem ∧ im' = next ∧ st = status := by
  cases h with
  | done _ => cases k; exact ⟨rfl, rfl, rfl⟩
  | fail a =>
    cases k with
    | fail _ => exact ⟨rfl, rfl, rfl⟩
    | commit b _ => cases reserve_unique a b
  | commit a written =>
    cases k with
    | fail b => cases reserve_unique a b
    | commit b written' =>
      cases reserve_unique a b
      exact ⟨Option.some.inj (written.symm.trans written'), rfl, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Step.Proofs
