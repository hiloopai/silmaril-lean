module

public import Silmaril.Dwarf.Types.Signatures.Stream
import Silmaril.Proofs.Dwarf.Types.Signatures.Links

public section
namespace Silmaril.Proofs.Dwarf.Types.Signatures

open Silmaril.Dwarf Silmaril.Dwarf.Types.Signatures

theorem emitted {c : Context} {k : Nat} {vs : List Info.Target} {work : List Part}
    {bs : List UInt8} (h : emit c k vs work = .ok bs) : Derives c vs work bs := by
  induction k generalizing vs work bs with
  | zero =>
    cases work with
    | nil => cases Except.ok.inj h; exact .done
    | cons => cases h
  | succ k ih =>
    cases work with
    | nil => cases Except.ok.inj h; exact .done
    | cons p rest =>
      cases p with
      | literal bytes =>
        obtain ⟨tail, ht, he⟩ := extract h
        cases Except.ok.inj he
        exact .literal (ih ht)
      | entry t top =>
        obtain ⟨parts, he, ht⟩ := extract h
        exact .entry he (ih ht)
      | reference a t =>
        simp only [emit] at h
        split at h
        next hin =>
          split at h
          · cases h
          next fits =>
            obtain ⟨tail, ht, he⟩ := extract h
            cases Except.ok.inj he
            have hr := List.idxOf_lt_length_of_mem hin
            have hit : vs[vs.idxOf t]? = some t := by
              rw [List.getElem?_eq_getElem hr, List.getElem_idxOf hr]
            exact .repeated hit (by omega) (ih ht)
        next fresh =>
          obtain ⟨tail, ht, he⟩ := extract h
          cases Except.ok.inj he
          exact .fresh fresh (ih ht)

theorem enough {c : Context} {vs : List Info.Target} {work : List Part} {bs : List UInt8}
    (h : Derives c vs work bs) (nodup : vs.Nodup) :
    ∃ k, ∀ fuel ≥ k, emit c fuel vs work = .ok bs := by
  induction h with
  | done => exact ⟨0, fun fuel _ => by cases fuel <;> rfl⟩
  | literal _ ih =>
    obtain ⟨k, hk⟩ := ih nodup
    refine ⟨k + 1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ n => simp [emit, hk n (by omega), bind, Except.bind]; rfl
  | entry he _ ih =>
    obtain ⟨k, hk⟩ := ih nodup
    refine ⟨k + 1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ n => simp [emit, he, hk n (by omega), bind, Except.bind]
  | @repeated vs i t a rest bytes hit fits _ ih =>
    have mem := List.mem_of_getElem? hit
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp hit
    have idx : vs.idxOf t = i := by rw [← hv]; exact nodup.idxOf_getElem i hi
    obtain ⟨k, hk⟩ := ih nodup
    refine ⟨k + 1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ n => simp [emit, mem, idx, Nat.not_le.mpr fits, hk n (by omega), bind, Except.bind]; rfl
  | fresh hn _ ih =>
    obtain ⟨k, hk⟩ := ih (by simp [List.nodup_append, nodup]; grind)
    refine ⟨k + 1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ n => simp [emit, hn, hk n (by omega), bind, Except.bind]; rfl

theorem unique {c : Context} {t : Info.Target} {xs ys : List UInt8}
    (hx : Derives c [t] [.entry t true] xs) (hy : Derives c [t] [.entry t true] ys) :
    xs = ys := by
  obtain ⟨k, hk⟩ := enough hx (by simp)
  obtain ⟨m, hm⟩ := enough hy (by simp)
  exact Except.ok.inj ((hk (k + m) (by omega)).symm.trans (hm (k + m) (by omega)))

end Silmaril.Proofs.Dwarf.Types.Signatures
