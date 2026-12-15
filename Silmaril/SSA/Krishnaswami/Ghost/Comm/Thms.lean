module

public import Silmaril.SSA.Krishnaswami.Ghost.Comm.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ghost.Comm

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Comm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Sets

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

theorem newSet_mk {w w' : W} {B : Finset 𝔸} {x : 𝔸} (h : Res.mk B (x, w') ∈ newSet w)
    (hB : B ⊆ supp (x, w')) (hBw : Disjoint B (supp w)) : w' = w ∧ B = {x} ∧ x ∉ supp w :=
  proof_newSet_mk h hB hBw

theorem inhaleSet_mk (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} {w w' : W} {B : Finset 𝔸}
    {x : A} (h : Res.mk B (x, w') ∈ inhaleSet 𝓟 w) (hB : B ⊆ supp (x, w'))
    (hBd : Disjoint B (supp w ∪ supp 𝓟)) :
    ∃ p, p ∈ 𝓟.sat x ∧ Join w p w' ∧ B = supp (𝔸 := 𝔸) (x, p) \ supp 𝓟 :=
  proof_inhaleSet_mk hW1 h hB hBd

theorem exhaleSet_mk (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W} (hd : 𝓟.Determinate) {w w' : W}
    {B : Finset 𝔸} {x : A} (h : Res.mk B (x, w') ∈ exhaleSet 𝓟 w) (hB : B ⊆ supp (x, w')) :
    ∃ p, p ∈ 𝓟.sat x ∧ Join w' p w ∧ B = ∅ :=
  proof_exhaleSet_mk hW1 hd h hB

/-- Two inhales, in either order: an outcome of the second after the first is an outcome of
the first after the second. -/
theorem inhaleSet_comm {A' : Type*} [Nominal 𝔸 A'] (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W}
    {𝓠 : Fam 𝔸 A' W} {w w' w₂ : W} {B B' : Finset 𝔸} {x : A} {y : A'}
    (hx : Res.mk B (x, w') ∈ inhaleSet 𝓟 w) (hsub : B ⊆ supp (x, w'))
    (hBw : Disjoint B (supp w)) (hBP : Disjoint B (supp 𝓟)) (hBQ : Disjoint B (supp 𝓠))
    (hy : Res.mk B' (y, w₂) ∈ inhaleSet 𝓠 w') (hsub' : B' ⊆ supp (y, w₂))
    (hB'w' : Disjoint B' (supp w')) (hB'Q : Disjoint B' (supp 𝓠)) (hB'B : Disjoint B' B)
    (hB'w : Disjoint B' (supp w)) :
    ∃ wq, Res.mk B' (y, wq) ∈ inhaleSet 𝓠 w ∧ Res.mk B (x, w₂) ∈ inhaleSet 𝓟 wq ∧
      Disjoint B (supp y) ∧ B ⊆ supp (x, w₂) ∧ B' ⊆ supp (y, wq) :=
  proof_inhaleSet_comm hW1 hx hsub hBw hBP hBQ hy hsub' hB'w' hB'Q hB'B hB'w

/-- Two exhales of determinate families, in either order: each has one outcome, and makes no
name. -/
theorem exhaleSet_comm {A' : Type*} [Nominal 𝔸 A'] (hW1 : NomSepAlg.W1 𝔸 W) {𝓟 : Fam 𝔸 A W}
    {𝓠 : Fam 𝔸 A' W} (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate) {w w' w₂ : W}
    {B B' : Finset 𝔸} {x : A} {y : A'} (hx : Res.mk B (x, w') ∈ exhaleSet 𝓟 w)
    (hsub : B ⊆ supp (x, w')) (hy : Res.mk B' (y, w₂) ∈ exhaleSet 𝓠 w')
    (hsub' : B' ⊆ supp (y, w₂)) :
    ∃ v, exhaleSet 𝓠 w = {Res.mk ∅ (y, v)} ∧ exhaleSet 𝓟 v = {Res.mk ∅ (x, w₂)} ∧ B = ∅ ∧
      B' = ∅ :=
  proof_exhaleSet_comm hW1 hdP hdQ hx hsub hy hsub'

end Sets

section Machine

open Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {Z : Type u} [Nominal 𝔸 Z]

theorem supp_newA : supp (𝔸 := 𝔸) (newA 𝔸 S₀ El W) = ∅ :=
  proof_supp_newA

/-- `new` and any step, in either order. -/
theorem exitsTo_new_comm (hM : (M₀.withGhost El).Equivariant) (hN : (M₀.withGhost El).NoInvent)
    (b : (ghostSig 𝔸 S₀ El W).Act) {f : 𝔸 → (ghostSig 𝔸 S₀ El W).R b → Z}
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) (w : W) (o : Res 𝔸 (Z × W)) :
    (M₀.withGhost El).ExitsTo (two (newA 𝔸 S₀ El W) b f) w o ↔
      (M₀.withGhost El).ExitsTo (two b (newA 𝔸 S₀ El W) fun y x => f x y) w o :=
  proof_exitsTo_new_comm hM hN b hf w o

/-- Two inhales, in either order. -/
theorem exitsTo_inhale_comm (hW1 : NomSepAlg.W1 𝔸 W) (hM : (M₀.withGhost El).Equivariant)
    (hN : (M₀.withGhost El).NoInvent) {s t : Srt} (𝓟 : Fam 𝔸 (El s) W) (𝓠 : Fam 𝔸 (El t) W)
    {f : El s → El t → Z} (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w : W}
    {o : Res 𝔸 (Z × W)}
    (h : (M₀.withGhost El).ExitsTo (two (inhA S₀ s 𝓟) (inhA S₀ t 𝓠) f) w o) :
    (M₀.withGhost El).ExitsTo (two (inhA S₀ t 𝓠) (inhA S₀ s 𝓟) fun y x => f x y) w o :=
  proof_exitsTo_inhale_comm hW1 hM hN 𝓟 𝓠 hf h

/-- Two exhales of determinate families, in either order. -/
theorem exitsTo_exhale_comm (hW1 : NomSepAlg.W1 𝔸 W) (hM : (M₀.withGhost El).Equivariant)
    (hN : (M₀.withGhost El).NoInvent) {s t : Srt} {𝓟 : Fam 𝔸 (El s) W} {𝓠 : Fam 𝔸 (El t) W}
    (hdP : 𝓟.Determinate) (hdQ : 𝓠.Determinate)
    {f : El s → El t → Z} (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {w : W}
    {o : Res 𝔸 (Z × W)}
    (h : (M₀.withGhost El).ExitsTo (two (exhA S₀ s 𝓟) (exhA S₀ t 𝓠) f) w o) :
    (M₀.withGhost El).ExitsTo (two (exhA S₀ t 𝓠) (exhA S₀ s 𝓟) fun y x => f x y) w o :=
  proof_exitsTo_exhale_comm hW1 hM hN hdP hdQ hf h

end Machine

end SSA
