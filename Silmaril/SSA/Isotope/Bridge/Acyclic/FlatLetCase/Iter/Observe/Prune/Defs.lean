module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Defs

/-! # Restricting a flat graph to retained rows

`keep : Fin n → Bool` chooses the retained rows. `keptRows keep` lists them
in order. Row `k` of the restricted table is `keptEmb keep k`, and a
retained row `t` gets the new index `keptIdx keep t h`.

`Flat.restrict keep f h` renames every jump of `f` to the new indices. It
takes a proof `h` that every target of `f` is retained, so it needs no value
for deleted rows. Payloads are unchanged, and each ordered exit keeps its
ordinal.

`FiniteCFG.prune` restricts the entry and the retained blocks, given those
proofs. `Witness.prune` types the result with the row types
`R (keptEmb keep k)`. Deleted rows receive no meaning or default value: they
are simply absent.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open SSA.FiniteSum (append)

universe u

section Rows

variable {Φ : Type u} {n exits : Nat}

/-- The retained rows, in order. -/
def keptRows (keep : Fin n → Bool) : List (Fin n) := (List.finRange n).filter keep

/-- Row `k` of the restricted table. -/
def keptEmb (keep : Fin n → Bool) (k : Fin (keptRows keep).length) : Fin n := (keptRows keep)[k]

theorem mem_keptRows {keep : Fin n → Bool} {t : Fin n} : t ∈ keptRows keep ↔ keep t = true := by
  simp [keptRows]

theorem keep_keptEmb (keep : Fin n → Bool) (k : Fin (keptRows keep).length) : keep (keptEmb keep k) = true :=
  mem_keptRows.mp (List.getElem_mem _)

/-- **The retained rows of a classified graph**: visible rows, and the
canonical spin when it is needed (when it diverges). -/
def retained (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool) (spin : Fin n) (k : Fin n) : Bool :=
  !silent k || (decide (k = spin) && diverges g silent spin)

/-- The new index of a retained row. -/
def keptIdx (keep : Fin n → Bool) (t : Fin n) (h : keep t = true) : Fin (keptRows keep).length :=
  ⟨(keptRows keep).idxOf t, List.idxOf_lt_length_of_mem (mem_keptRows.mpr h)⟩

theorem mem_targets_br {m : Nat} {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ m}
    (hi : i.val < n) : (⟨i.val, hi⟩ : Fin n) ∈ targets (.br i a : Flat Φ (n + exits) m) := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin n, i = Fin.castAdd exits k := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  simp [targets]

/-- **Restrict flat code to retained rows**, given that every target is
retained. -/
def restrictFlat (keep : Fin n → Bool) : {m : Nat} → (f : Flat Φ (n + exits) m) →
    (∀ t ∈ targets f, keep t = true) → Flat Φ ((keptRows keep).length + exits) m
  | _, .br i a, h =>
    if hi : i.val < n then .br (Fin.castAdd exits (keptIdx keep ⟨i.val, hi⟩ (h _ (mem_targets_br hi)))) a
    else .br (Fin.natAdd _ ⟨i.val - n, by omega⟩) a
  | _, .let₁ a b, h => .let₁ a (restrictFlat keep b h)
  | _, .let₂ a b, h => .let₂ a (restrictFlat keep b h)
  | _, .case e l r, h =>
    .case e (restrictFlat keep l fun t ht => h t (List.mem_append_left _ ht))
      (restrictFlat keep r fun t ht => h t (List.mem_append_right _ ht))

/-- **Prune a graph to its retained rows.** -/
def _root_.Silmaril.Isotope.LambdaSSA.FiniteCFG.prune (g : FiniteCFG Φ n exits 0) (keep : Fin n → Bool)
    (hE : ∀ t ∈ targets g.entry, keep t = true)
    (hB : ∀ k, ∀ t ∈ targets (g.block (keptEmb keep k)), keep t = true) :
    FiniteCFG Φ (keptRows keep).length exits 0 :=
  ⟨restrictFlat keep g.entry hE, fun k => restrictFlat keep (g.block (keptEmb keep k)) (hB k)⟩

end Rows

section Typing

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat} {R : Fin n → Ty α} {D : Fin exits → Ty α}
  (keep : Fin n → Bool)

theorem keptEmb_keptIdx (t : Fin n) (h : keep t = true) : keptEmb keep (keptIdx keep t h) = t := by
  unfold keptEmb keptIdx
  exact List.getElem_idxOf _

omit [HasTy Φ (Ty α)] in
theorem append_val_local {i : Fin (n + exits)} (hi : i.val < n) : append R D i = R ⟨i.val, hi⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin n, i = Fin.castAdd exits k := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  exact SSA.FiniteSum.append_left R D k

omit [HasTy Φ (Ty α)] in
theorem append_val_exit {i : Fin (n + exits)} (hi : ¬ i.val < n) :
    append R D i = D ⟨i.val - n, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin exits, i = Fin.natAdd n k := ⟨⟨i.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
  rw [SSA.FiniteSum.append_right]
  congr 1
  exact Fin.ext (by simp)

omit [HasTy Φ (Ty α)] in
theorem append_restrict_local {i : Fin (n + exits)} (hi : i.val < n) (h : keep ⟨i.val, hi⟩ = true) :
    append (fun k => R (keptEmb keep k)) D (Fin.castAdd exits (keptIdx keep ⟨i.val, hi⟩ h)) = append R D i := by
  rw [SSA.FiniteSum.append_left, keptEmb_keptIdx, append_val_local hi]

omit [HasTy Φ (Ty α)] in
theorem append_restrict_exit {i : Fin (n + exits)} (hi : ¬ i.val < n) :
    append (fun k => R (keptEmb keep k)) D (Fin.natAdd _ ⟨i.val - n, by omega⟩) = append R D i := by
  rw [SSA.FiniteSum.append_right, append_val_exit hi]

/-- **Typing survives restriction.** -/
def Body.restrict : {m : Nat} → {γ : BoundCtx (Ty α) m} → {f : Flat Φ (n + exits) m} →
    Body Φ (append R D) γ f → (h : ∀ t ∈ targets f, keep t = true) →
      Body Φ (append (fun k => R (keptEmb keep k)) D) γ (restrictFlat keep f h)
  | _, γ, _, .br i a, h =>
    if hi : i.val < n then
      (congrArg (Body Φ (append (fun k => R (keptEmb keep k)) D) γ) (by simp [restrictFlat, hi] :
          restrictFlat keep (.br i a.1) h =
            .br (Fin.castAdd exits (keptIdx keep ⟨i.val, hi⟩ (h _ (mem_targets_br hi)))) a.1)).mpr
        (Body.br _ ⟨a.1, castLD (append_restrict_local keep hi _).symm a.2⟩)
    else
      (congrArg (Body Φ (append (fun k => R (keptEmb keep k)) D) γ) (by simp [restrictFlat, hi] :
          restrictFlat keep (.br i a.1) h = .br (Fin.natAdd _ ⟨i.val - n, by omega⟩) a.1)).mpr
        (Body.br _ ⟨a.1, castLD (append_restrict_exit keep hi).symm a.2⟩)
  | _, _, _, .let₁ a tail, h => .let₁ a (Body.restrict tail h)
  | _, _, _, .let₂ a tail, h => .let₂ a (Body.restrict tail h)
  | _, _, _, .case e left right, h =>
    .case e (Body.restrict left fun t ht => h t (List.mem_append_left _ ht))
      (Body.restrict right fun t ht => h t (List.mem_append_right _ ht))

/-- The witness of the pruned graph. -/
def Witness.prune {g : FiniteCFG Φ n exits 0} (w : Witness g BoundCtx.nil R D)
    (hE : ∀ t ∈ targets g.entry, keep t = true)
    (hB : ∀ k, ∀ t ∈ targets (g.block (keptEmb keep k)), keep t = true) :
    Witness (g.prune keep hE hB) BoundCtx.nil (fun k => R (keptEmb keep k)) D where
  entry := Body.restrict keep w.entry hE
  block k := Body.restrict keep (w.block (keptEmb keep k)) (hB k)

end Typing

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
