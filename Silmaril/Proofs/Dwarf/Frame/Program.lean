module

public import Silmaril.Dwarf.Frame.Program.Defs
import Silmaril.Dwarf.Frame.Recovery.Thms

public section

namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf.Frame

theorem outside {cie : Cie} {a b pc : Nat} {rs : List Row}
    (h : Partitions cie a b rs) (out : pc < a ∨ b ≤ pc) :
    rs.filter (·.covers pc) = [] := by
  have ordered : ∀ {a b : Nat} {rs : List Row}, Partitions cie a b rs → a ≤ b := by
    intro a b rs p
    induction p <;> omega
  induction h with
  | nil => rfl
  | @cons a b c rs rule lt tail ih =>
    have := ordered tail
    have miss : ¬ (a ≤ pc ∧ pc < b) := by omega
    rw [List.filter_cons]
    simpa [Cie.row, Row.covers, miss] using ih (by omega)

private theorem rows_correct (f : Fde) (init : Rules) (ops : List Instr)
    (pc : Nat) (s : State) (rs : List Row) (bound : pc ≤ f.stop)
    (h : rows f init pc s ops = .ok rs) :
    Partitions f.cie pc f.stop rs ∧
      ∀ q, pc ≤ q → q < f.stop → ∃ row, rs.filter (·.covers q) = [row] ∧
        prefixRules f.cie init q pc s ops = .ok row.rules := by
  induction ops generalizing pc s rs with
  | nil =>
    by_cases hend : pc = f.stop
    · subst pc
      simp [rows] at h
      subst rs
      exact ⟨.nil _, by omega⟩
    · simp [rows, hend] at h
      subst rs
      refine ⟨.cons _ (by omega) (.nil _), ?_⟩
      intro q lo hi
      exact ⟨f.cie.row pc f.stop s.rules, by simp [Row.covers, Cie.row, lo, hi], rfl⟩
  | cons i ops ih =>
    cases he : step f.cie init pc s i with
    | error e => simp [rows, he] at h
    | ok a =>
      cases a with
      | update t =>
        simp only [rows, he] at h
        simpa only [prefixRules, he] using ih pc t rs bound h
      | move next =>
        simp only [rows, he] at h
        split at h
        next bounds =>
          cases ht : rows f init next s ops with
          | error e => simp [ht, Except.map] at h
          | ok tail =>
            simp [ht, Except.map] at h
            subst rs
            obtain ⟨part, hit⟩ := ih next s tail bounds.2 ht
            refine ⟨.cons _ bounds.1 part, ?_⟩
            intro q lo hi
            rw [prefixRules, he]
            by_cases early : q < next
            · refine ⟨f.cie.row pc next s.rules, ?_, by simp [early, Cie.row]⟩
              rw [List.filter_cons, outside part (.inl early)]
              simp [Row.covers, Cie.row, lo, early]
            · obtain ⟨r, hr, hs⟩ := hit q (by omega) hi
              refine ⟨r, ?_, by simpa [early] using hs⟩
              rw [List.filter_cons, hr]
              simp [Row.covers, Cie.row, early]
        next => contradiction

theorem compile_correct (f : Fde) (rs : List Row) (h : f.compile = .ok rs) :
    Partitions f.cie f.start f.stop rs ∧
      ∀ q, f.start ≤ q → q < f.stop → ∃ row, lookup rs q = .ok row ∧
        (f.cie.initialize.bind fun init =>
          prefixRules f.cie init q f.start ⟨init, []⟩ f.program) = .ok row.rules := by
  unfold Fde.compile at h
  split at h
  · contradiction
  · cases hi : f.cie.initialize with
    | error e => simp [hi, Except.bind] at h
    | ok init =>
      simp only [hi, Except.bind] at h
      obtain ⟨part, hit⟩ := rows_correct f init _ _ _ _ (by simp [Fde.stop]) h
      refine ⟨part, ?_⟩
      intro q lo upper
      obtain ⟨r, hr, hs⟩ := hit q lo upper
      exact ⟨r, by simp [lookup, hr], hs⟩

theorem at_ok (rs : List Row) (pc : Nat) (m : Machine) (snap : Snapshot) (eval : Evaluator) :
    validateAt rs pc m snap eval = .ok () ↔ AgreesAt rs pc m snap eval := by
  unfold validateAt lookup AgreesAt
  cases rs.filter (·.covers pc) with
  | nil => simp [Except.bind]
  | cons row rest =>
    cases rest with
    | cons _ _ => simp [Except.bind]
    | nil =>
      by_cases w : row.width = m.width
      · simp [Except.bind, w, ← validate_iff]
        cases validate row.rules row.returnReg m snap eval <;> simp [Except.mapError]
      · simp [Except.bind, w]

theorem samples_ok (rs : List Row) (xs : List Sample) (eval : Evaluator) :
    validateSamples rs xs eval = .ok () ↔
      xs ≠ [] ∧ ∀ x ∈ xs, AgreesAt rs x.pc x.machine x.caller eval := by
  have allOk (ys : List Sample) : validateSamples.go rs eval ys = .ok () ↔
      ∀ x ∈ ys, AgreesAt rs x.pc x.machine x.caller eval := by
    induction ys with
    | nil => simp [validateSamples.go]
    | cons x ys ih =>
      rw [List.forall_mem_cons, ← at_ok, validateSamples.go]
      cases validateAt rs x.pc x.machine x.caller eval <;> simp [ih]
  cases xs <;> simp [validateSamples, allOk]

private theorem metadata {cie : Cie} {a b : Nat} {rs : List Row}
    (h : Partitions cie a b rs) {r : Row} (hm : r ∈ rs) :
    r.width = cie.width ∧ r.returnReg = cie.returnReg := by
  induction h with
  | nil => simp at hm
  | cons _ _ _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨rfl, rfl⟩
    · exact ih hm

theorem correct_at (f : Fde) (rs : List Row) (h : f.compile = .ok rs)
    (pc : Nat) (m : Machine) (snap : Snapshot) (eval : Evaluator) :
    validateAt rs pc m snap eval = .ok () ↔ f.CorrectAt pc m snap eval := by
  obtain ⟨part, hit⟩ := compile_correct f rs h
  rw [at_ok, AgreesAt, Fde.CorrectAt]
  by_cases within : f.start ≤ pc ∧ pc < f.stop
  · obtain ⟨r, hr, hp⟩ := hit pc within.1 within.2
    have unique : rs.filter (·.covers pc) = [r] := by
      unfold lookup at hr
      split at hr <;> simp_all
    have hm : r ∈ rs.filter (·.covers pc) := by simp [unique]
    obtain ⟨w, ret⟩ := metadata part (List.mem_filter.mp hm).1
    simp [within.1, within.2, unique, hp, w, ret]
  · rw [outside part (by omega : pc < f.start ∨ f.stop ≤ pc)]
    simp only [← and_assoc, within, false_and]
    simp

end Silmaril.Proofs.Dwarf.Frame
