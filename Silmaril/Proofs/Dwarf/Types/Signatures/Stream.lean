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

end Silmaril.Proofs.Dwarf.Types.Signatures
