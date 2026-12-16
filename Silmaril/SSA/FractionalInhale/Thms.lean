module

public import Silmaril.SSA.FractionalInhale.Defs
import Silmaril.Proofs.SSA.FractionalInhale.Cells

/-!
# Compatibility does not suffice for inhale with fractional permissions

These are new proofs of Neel Krishnaswami's example in
`notes/lab-assertions-issues.md` §4. The address and payload
share the same infinite name type. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace Silmaril.SSA.FractionalInhale

open _root_.SSA _root_.SSA.Nom SepAlg

variable {A : Type} [DecidableEq A] [Infinite A]

theorem halves_join (l m : A) : Join (half l m) (half l m) (whole l m) :=
  Proofs.halves_join l m

theorem supp_half (l m : A) : supp (𝔸 := A) (half l m) = {l, m} :=
  Proofs.supp_half l m

theorem supp_request (l : A) : supp (𝔸 := A) (request l) = {l} :=
  Proofs.supp_request l

/-- The second half must agree on the stored name. That name is
already in the state, so it must also occur in the assertion's support. -/
theorem inhale_iff (l m : A) : (inhaleSet (request l) (half l m)).Nonempty ↔ m = l :=
  Proofs.inhale_iff l m

theorem blocked {l m : A} (h : m ≠ l) : inhaleSet (request l) (half l m) = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp fun hu => h ((inhale_iff l m).mp hu)

/-- The original finite-map algebra satisfies W1 (`SSA.FMap.w1`) but violates W2. -/
theorem not_w2 (A : Type) [DecidableEq A] [Infinite A] : ¬ NomSepAlg.W2 A (Heap A) := by
  obtain ⟨m, l, h⟩ := exists_pair_ne A
  exact fun hw => h ((inhale_iff l m).mp
    (inhaleSet_nonempty hw (request l) (a := m) rfl ⟨_, halves_join l m⟩))

end Silmaril.SSA.FractionalInhale
