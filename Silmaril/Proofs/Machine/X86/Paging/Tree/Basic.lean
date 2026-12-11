module

public import Silmaril.Machine.X86.Paging.Tree.Defs

public section

namespace Silmaril.Proofs.Machine.X86.Paging.Tree

open Silmaril.Machine.X86.Paging

variable {p : Profile} {n : Nat} {w : BitVec 64} {tree : Tree p n} {t : Translation p}

theorem lookup_iff : lookup w tree = some t ↔ Maps w tree t := by
  constructor
  · intro h
    induction n generalizing t with
    | zero =>
      cases hs : tree (digit w 0) with
      | absent => simp [lookup.eq_def, hs] at h
      | page leaf =>
        rw [lookup.eq_def, hs] at h
        cases h
        exact .page hs
    | succ n ih =>
      cases hs : tree (digit w (n + 1)) with
      | absent => simp [lookup.eq_def, hs] at h
      | page leaf =>
        rw [lookup.eq_def, hs] at h
        cases h
        exact .page hs
      | link f child =>
        rw [lookup.eq_def, hs] at h
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .link hs (ih hu)
  · intro h
    induction h with
    | page hs => rw [lookup.eq_def, hs]
    | link hs _ ih => rw [lookup.eq_def, hs]; simp [ih]

theorem geometry (h : Maps w tree t) :
    t.physical = t.frame.translate w ∧ t.links.length + t.size.level = n := by
  induction h with
  | @page n tree leaf _ => exact ⟨rfl, by simp [Page.resolve, leaf.atLevel]⟩
  | link _ _ ih =>
    simp only [Translation.prepend, List.length_cons]
    exact ⟨ih.1, by omega⟩

theorem rights_iff (t : Translation p) (get : Rights → Bool)
    (h : ∀ a b, get (a.meet b) = (get a && get b)) :
    get t.rights = true ↔ get t.flags.rights = true ∧
      ∀ f ∈ t.links, get f.rights = true := by
  unfold Translation.rights
  generalize t.links = links
  induction links with
  | nil => simp
  | cons f fs ih => simp [h, ih, and_left_comm]

private theorem digit_eq {x y : BitVec 64} {i j : Nat} (hij : i ≤ j)
    (h : x.toNat / span i = y.toNat / span i) : digit x j = digit y j := by
  have hs : span j = span i * 2 ^ (9 * (j - i)) := by
    unfold span
    rw [← Nat.pow_add]
    congr 1
    omega
  apply Fin.ext
  simp only [digit, hs, ← Nat.div_div_eq_div_mul, h]

theorem within_page (h : Maps w tree t) (v : BitVec 64)
    (same : v.toNat / t.size.bytes = w.toNat / t.size.bytes) :
    Maps v tree { t with physical := t.frame.translate v } := by
  induction h with
  | @page k tree leaf hs =>
    have hd := digit_eq (Nat.le_of_eq leaf.atLevel) same
    exact .page (hd ▸ hs)
  | @link k tree f child u hs below ih =>
    have hg := (geometry below).2
    have hd := digit_eq (show u.size.level ≤ k + 1 by omega) same
    exact .link (hd ▸ hs) (ih same)

end Silmaril.Proofs.Machine.X86.Paging.Tree
