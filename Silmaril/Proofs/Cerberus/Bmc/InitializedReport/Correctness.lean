module

public import Silmaril.Cerberus.Bmc.InitializedReport.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedReport

open Silmaril.Cerberus Core
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedPointers Bmc.InitializedThreads Bmc.InitializedReport

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

theorem specified_iff (t : TargetInt) (cell : Option Int) (n : Int) :
    specified t cell = some n ↔ cell = some n ∧ t.lo ≤ n ∧ n ≤ t.hi := by
  cases cell <;> simp [specified, Option.filter_eq_some_iff]

private theorem traverse_iff {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons]
    cases hx : f x <;> cases ht : xs.mapM f <;> simp [hx, ← ih, ht, Bind.bind, Option.bind]

private theorem traverse_erase {α β γ : Type} (f : α → Option β) (g : β → γ) (k : α → γ)
    (hf : ∀ x y, f x = some y → g y = k x) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys.map g = xs.map k := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx, Bind.bind, Option.bind] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [hx, ht, Bind.bind, Option.bind] at h
      | some zs =>
        have he : y :: zs = ys := by simpa [hx, ht, Bind.bind, Option.bind, Pure.pure] using h
        rw [← he, List.map_cons, List.map_cons, hf x y hx, ih zs ht]

theorem rows_iff (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool) :
    (rows c flags v loc w values display).isSome = true ↔
      ∀ entry ∈ visible c flags v loc w values display, (detailAt c values entry.2.form entry.1).isSome = true := by
  rw [rows, traverse_iff]
  simp [attach]

theorem erase_rows (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool) (enriched : List Bmc.InitializedReport.Row)
    (h : rows c flags v loc w values display = some enriched) :
    enriched.map Row.erase = GenericExtraction.projectedActions p.metadata.preexec v
      ((p.decodedMetadata v (observations c flags) loc values).candidate w) display := by
  apply traverse_erase (attach c values) Row.erase Prod.snd _ _ enriched h
  intro x y hy
  obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hy
  rfl

theorem init_hidden (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool) (row : GenericExtraction.ActionView) :
    (p.init, row) ∉ visible c flags v loc w values display := by
  intro h
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  split at hi
  · dsimp only at hi
    split at hi
    · contradiction
    · rename_i th
      have he := congrArg Prod.fst (Option.some.inj hi)
      change i = p.init at he
      subst i
      exact ConcreteRC11.Thread.noConfusion (show ConcreteRC11.Thread.initial = .ordinary _ from th)
  · contradiction

end Silmaril.Proofs.Cerberus.Bmc.InitializedReport
