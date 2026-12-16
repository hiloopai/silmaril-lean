module

public import Silmaril.SSA.MixedSafety.Visibility.Defs
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
import Silmaril.Proofs.SSA.MixedSafety.Visibility

public section
namespace Silmaril.SSA.MixedSafety

open _root_.SSA SSA.Nom SSA.SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 H C Y : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 H] [NomSepAlg 𝔸 C] [Nominal 𝔸 Y]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem reads_frame {P : Fam 𝔸 Y H} {h g m : H} {b : Y} (hb : Reads P h b)
    (hj : Join h g m) : Reads P m b := by
  obtain ⟨r, p, hr, hp⟩ := hb
  obtain ⟨rg, _, hz⟩ := join_assoc (join_comm hr) hj
  exact ⟨rg, p, join_comm hz, hp⟩

omit [Infinite 𝔸] in
theorem heap_noCell {P : Fam 𝔸 Y (H × C)} (hp : HeapOnly P) : NoCell P :=
  fun b h c hx => (show c = emp from hp b (h, c) hx) ▸ hx

omit [Infinite 𝔸] in
theorem noCell_visible {P : Fam 𝔸 Y (H × C)} (hp : NoCell P) : Visible P := by
  rintro h c y ⟨r, p, hj, hw⟩
  exact ⟨(r.1, emp), (p.1, emp), ⟨hj.1, join_emp emp⟩, hp y p.1 p.2 hw⟩

omit [Infinite 𝔸] in
theorem noCell_smul {P : Fam 𝔸 Y (H × C)} (hp : NoCell P) (π : FinPerm 𝔸) :
    NoCell (π • P) :=
  Proofs.SSA.MixedSafety.noCell_smul hp π

omit [Infinite 𝔸] in
theorem heap_visible {P : Fam 𝔸 Y (H × C)} (hp : HeapOnly P) : Visible P :=
  noCell_visible (heap_noCell hp)

omit [Infinite 𝔸] in
theorem reads_iff {P : Fam 𝔸 Y (H × C)} (hv : Visible P) (h : H) (c : C) (b : Y) :
    Reads P (h, c) b ↔ Reads P (h, emp) b :=
  ⟨hv h c b, fun hb => reads_frame (g := (emp, c)) hb ⟨join_emp h, join_comm (join_emp c)⟩⟩

variable {S : ActSig.{0}} {I : Type} {El : I → Type} [∀ i, Nominal 𝔸 (El i)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {M₀ : Machine 𝔸 S H} {i : I}
  {P : Fam 𝔸 (El i) H} {h : H}

/-- The actual thread machine faults on a nonfunctional family or on
the absence of a witness. Neither fault is blocking. -/
theorem observe_enabled :
    (M₀.withGhostTD16 El).step ⟨.inr (.observe i), P⟩ h ≠ none ↔
      P.Functional ∧ ∃ b, Reads P h b :=
  Proofs.SSA.MixedSafety.observe_enabled

end Silmaril.SSA.MixedSafety
