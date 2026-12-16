module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Inv.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Inv.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

/-! ## The part of a memory over a part of the state -/

namespace Over

variable (R : Over M Mem)

/-- A part of a memory over a part of the frame is a part of another memory with the same
frame. -/
theorem sub_frame {p p' g q m m' : Mem} (hq : Sub q m) (hj : Join p g m)
    (hs : Sub (R.erase q) (R.erase g)) (hj' : Join p' g m') : Sub q m' := by
  obtain ⟨p₁, hp₁, e⟩ := R.sub_of_erase hs
  obtain rfl := R.part_unique hq (hp₁.trans (Sub.of_join_right hj)) e.symm
  exact hp₁.trans (Sub.of_join_right hj')

end Over

end RAV

end SSA
