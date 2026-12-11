module

public import Silmaril.Formats.Sqlite.File.Freelist.Chain.Defs
import Silmaril.Formats.Sqlite.File.Freelist.Trunk.Thms
import Silmaril.Formats.Sqlite.File.Header.Count.Thms

public section
open Silmaril.Formats Silmaril.Formats.Sqlite.File Silmaril.Formats.Sqlite.File.Freelist
namespace Silmaril.Proofs.Formats.Sqlite.File.Freelist.Chain

private def finish (ts ls : List Nat) (fl : Freelist) : Freelist :=
  ⟨ts.reverse ++ fl.trunks, ls.reverse ++ fl.leaves⟩

private theorem advance (ts ls : List Nat) (n : Nat) (t : FreelistTrunk) (fl : Freelist) :
    finish ts ls (prepend n t fl) = finish (n :: ts) (t.leaves.toList.reverse ++ ls) fl := by
  simp [finish, prepend, List.append_assoc]

-- The reader tests a permutation of the two accumulated prefixes.
private theorem guard_iff (ts ls new : List Nat) :
    (new ++ ts ++ ls).Nodup ↔ (ts.reverse ++ (new.reverse ++ ls).reverse).Nodup := by
  rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc, List.append_assoc new]
  exact (List.perm_append_comm.trans
    (((List.reverse_perm ts).symm.append (List.reverse_perm ls).symm).append_right new)).nodup_iff

private theorem sound (image : Image) (room : 8 ≤ image.header.usableSize)
    (fuel n : Nat) (ts ls : List Nat) (result : Freelist)
    (past : (ts.reverse ++ ls.reverse).Nodup)
    (e : freelistAux? image fuel n ts ls = some result) :
    result.pages.Nodup ∧ ∃ fl, Chain (FreelistTrunk.At image) n fl ∧ result = finish ts ls fl := by
  induction fuel generalizing n ts ls with
  | zero =>
    cases n with
    | zero =>
      simp [freelistAux?] at e
      subst result
      exact ⟨past, _, .done, by simp [finish]⟩
    | succ n => simp [freelistAux?] at e
  | succ fuel ih =>
    cases n with
    | zero =>
      simp [freelistAux?] at e
      subst result
      exact ⟨past, _, .done, by simp [finish]⟩
    | succ n =>
      rw [freelistAux?] at e <;> try omega
      split at e
      · contradiction
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨t, ht, e⟩ := e
      split at e
      · contradiction
      rename_i unique
      have nodup : (t.leaves.toList ++ (n+1) :: ts ++ ls).Nodup := by simpa using unique
      obtain ⟨nd, fl, chain, eq⟩ := ih _ _ _ ((guard_iff _ _ _).mp nodup) e
      refine ⟨nd, _, .link (by omega) ((parseFreelistTrunk?_iff _ _ _ room).mp ht) chain, ?_⟩
      rw [advance, eq]

private theorem complete (image : Image) (room : 8 ≤ image.header.usableSize)
    {n : Nat} {fl : Freelist} (chain : Chain (FreelistTrunk.At image) n fl)
    (fuel : Nat) (ts ls : List Nat) (enough : fl.trunks.length ≤ fuel)
    (unique : (finish ts ls fl).pages.Nodup) :
    freelistAux? image fuel n ts ls = some (finish ts ls fl) := by
  induction chain generalizing fuel ts ls with
  | done => simp [freelistAux?, finish]
  | @link n t rest pos ht tail ih =>
    cases fuel with
    | zero => simp [prepend] at enough
    | succ k =>
      have ok := (parseFreelistTrunk?_iff _ _ _ room).mpr ht
      rw [advance] at unique ⊢
      have prior := ((List.sublist_append_left _ _).append
        (List.sublist_append_left _ _)).nodup unique
      have nodup := (guard_iff _ _ _).mpr prior
      have fresh : n ∉ ts ++ ls := by
        rw [List.append_assoc, List.cons_append] at nodup
        exact (List.nodup_cons.mp (List.nodup_append.mp nodup).2.1).1
      cases n with
      | zero => contradiction
      | succ n =>
        rw [freelistAux?] <;> try omega
        simp only [List.contains_iff_mem, fresh, ↓reduceIte, ok, Option.bind_eq_bind,
          Option.bind_some, nodup, decide_true, Bool.not_true, Bool.false_eq_true]
        exact ih k _ _ (by simpa [prepend] using enough) unique

theorem freelist?_iff (image : Image) (fl : Freelist)
    (room : 8 ≤ image.header.usableSize) (bound : image.header.freelistCount ≤ image.pageCount) :
    freelist? image = some fl ↔
      Valid (FreelistTrunk.At image) image.header.freelistTrunk image.header.freelistCount fl := by
  unfold freelist? Valid
  constructor
  · intro e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨result, read, e⟩ := e
    split at e
    · rename_i size
      cases Option.some.inj e
      obtain ⟨nd, rest, chain, eq⟩ := sound image room _ _ [] [] _ (by simp) read
      simp [finish] at eq
      change fl = rest at eq
      subst rest
      exact ⟨chain, nd, by simpa [pages] using size⟩
    · contradiction
  · rintro ⟨chain, nd, count⟩
    simp only [pages, List.length_append] at count
    have read := complete image room chain image.pageCount [] [] (by omega) nd
    simp [finish] at read
    simp [read, count]

theorem freelist?_iff_of_parse? (source : Bytes) (image : Image) (fl : Freelist)
    (h : parse? source = some image) :
    freelist? image = some fl ↔
      Valid (FreelistTrunk.At image) image.header.freelistTrunk image.header.freelistCount fl := by
  obtain ⟨_, _, geometry, _, _, _, _, _, bound, _⟩ := (parse?_counts_iff _ _).mp h
  exact freelist?_iff image fl (Nat.le_trans (by decide) geometry.2.2) bound

theorem eligible (image : Image) {n : Nat} {fl : Freelist}
    (chain : Chain (FreelistTrunk.At image) n fl) :
    ∀ p ∈ fl.members, FreelistTrunk.Eligible image.header image.pageCount p := by
  change ∀ p ∈ fl.pages, _
  induction chain with
  | done => simp [pages]
  | @link n t rest _ ht _ ih =>
    obtain ⟨⟨head, _, leaves⟩, _⟩ := ht
    simp [pages, prepend] at ih ⊢
    grind

end Silmaril.Proofs.Formats.Sqlite.File.Freelist.Chain
