module

public import Silmaril.Formats.Sqlite.File.Freelist.Trunk.Defs
import Silmaril.Formats.Sqlite.File.Thms

public section
open Silmaril.Formats.Sqlite.File Silmaril.Formats.Sqlite.File.FreelistTrunk
namespace Silmaril.Proofs.Formats.Sqlite.File.Freelist.Trunk

private theorem reject {α : Type} (p : Prop) [Decidable p] (o : Option α) (a : α) :
    (if p then none else o) = some a ↔ ¬p ∧ o = some a := by
  split <;> simp_all

private theorem usable_domain (image : Image) (number : Nat) (page : View)
    (e : image.usablePage? number = some page) : number ≤ image.pageCount := by
  simp only [Image.usablePage?, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨full, hr, _⟩ := e
  exact (Image.page?_spec image number full hr).2.1

private theorem mapped (f : Nat → Option Nat) (xs ys : List Nat) :
    xs.mapM f = some ys ↔ xs.map f = ys.map some := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons i xs ih =>
    cases ys <;> cases e : f i <;> simp [List.mapM_cons, e, ← ih] <;>
      cases xs.mapM f <;> simp

private theorem entries (page : View) (n : Nat) (xs : List Nat) :
    (List.range n).mapM (fun i => page.be? (8 + 4*i) 4) = some xs ↔
      xs.length = n ∧ ∀ i, i < n → page.be? (8 + 4*i) 4 = xs[i]? := by
  rw [mapped]
  constructor
  · intro e
    have len : xs.length = n := by simpa using congrArg List.length e.symm
    refine ⟨len, fun i hi => ?_⟩
    simpa [len, hi] using congrArg (fun ys : List (Option Nat) => ys[i]?) e
  · rintro ⟨len, e⟩
    apply List.ext_getElem
    · simp [len]
    · intro i hi _
      have lt : i < n := by simpa using hi
      simpa [lt, len] using e i lt

theorem parseFreelistTrunk?_iff (image : Image) (number : Nat) (t : FreelistTrunk)
    (room : 8 ≤ image.header.usableSize) :
    parseFreelistTrunk? image number = some t ↔ FreelistTrunk.At image number t := by
  unfold parseFreelistTrunk? At Local Eligible Fits Wire
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, reject, Option.some.injEq,
    View.readBE?_view]
  constructor
  · rintro ⟨ok, page, hp, next, hn, count, hc, bounds, leaves, hl, valid, rfl⟩
    have len := Image.usablePage?_length image number page hp
    have dom := usable_domain image number page hp
    obtain ⟨n, slots⟩ := (entries _ _ _).mp hl
    simp at ok bounds valid
    simp only [List.size_toArray, List.getElem?_toArray, n]
    grind
  · rintro ⟨⟨ok, hn, valid⟩, fits, page, hp, hnext, hc, hl⟩
    have len := Image.usablePage?_length image number page hp
    have mappedLeaves := (entries page t.leaves.size t.leaves.toList).mpr
      ⟨by simp, by simpa using hl⟩
    refine ⟨?_, page, hp, _, hnext, _, hc, ?_, _, mappedLeaves, ?_, ?_⟩
    · simp; grind
    · simp; omega
    · simp; grind
    · simp

end Silmaril.Proofs.Formats.Sqlite.File.Freelist.Trunk
