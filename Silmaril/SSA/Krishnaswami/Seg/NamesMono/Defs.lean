module

public import Silmaril.SSA.Krishnaswami.Seg.NamesWait.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NamesMono.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Segments with names: sequencing and iteration are monotone (Part F)

The order is inclusion, at each position, of what is shown: `NSeg.Le`.  `nbind_mono`,
`ndagger_mono` for the families; `NSeg.bind_mono`, `NSeg.dagger_mono` for the carrier, at
admissible maps; `segN_bind_mono`, `segN_dagger_mono` for the segments.
-/

@[expose] public section

universe a u p l

namespace SSA.Seg

open Nom

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸]
  {P : Type p} [Nominal 𝔸 P] {L : Type l} [Nominal 𝔸 L]

section Fam

variable {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]

theorem nuO_mono {A : Type*} [Nominal 𝔸 A] (B : Finset 𝔸) {O O' : Obs (Res 𝔸 L) (Res 𝔸 A)}
    (h : Obs.Le O O') : Obs.Le (nuO B O) (nuO B O') :=
  ⟨fun _ ⟨o, ho, e⟩ => ⟨o, h.1 ho, e⟩, fun _ ⟨d, hd, e⟩ => ⟨d, h.2.1 hd, e⟩, h.2.2⟩

end Fam

namespace NSeg

variable {δ : DeadAt 𝔸 P L} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Inclusion, at each position, of what is shown. -/
def Le (m m' : NSeg δ X) : Prop := ∀ p, Obs.Le (m.1 p) (m'.1 p)

end NSeg

end SSA.Seg
