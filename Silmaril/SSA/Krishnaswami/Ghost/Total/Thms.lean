module

public import Silmaril.SSA.Krishnaswami.Ghost.Total.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Ghost.Total

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ghost/Total.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

universe u

section Exchange

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A finite set `C` is exchanged with a set `C'` of names outside `D`, by a permutation that
is the identity elsewhere. -/
theorem Nom.exists_exchange (C D : Finset 𝔸) :
    ∃ (π : FinPerm 𝔸) (C' : Finset 𝔸), Disjoint C' (D ∪ C) ∧ (∀ a ∈ C, π a ∈ C') ∧
      (∀ a ∈ C', π a ∈ C) ∧ ∀ a, a ∉ C → a ∉ C' → π a = a :=
  Nom.proof_exists_exchange C D

end Exchange

section Inhale

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {A W : Type*} [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- 5.2 (c): the step of an inhale is not empty when a member of the family is compatible
with the state. -/
theorem inhaleSet_nonempty (hW2 : NomSepAlg.W2 𝔸 W) (𝓟 : Fam 𝔸 A W) {w p : W} {a : A}
    (hp : p ∈ 𝓟.sat a) (hc : ∃ wp, Join w p wp) : (inhaleSet 𝓟 w).Nonempty :=
  proof_inhaleSet_nonempty hW2 𝓟 hp hc

end Inhale

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

/-- 5.2 (c): an inhale does not block when a member of the family is compatible with the
state. -/
theorem not_blocked_inhale (hW2 : NomSepAlg.W2 𝔸 W) {s : Srt} (𝓟 : Fam 𝔸 (El s) W) {w p : W}
    {a : El s} (hp : p ∈ 𝓟.sat a) (hc : ∃ wp, Join w p wp) :
    ¬ (M₀.withGhost El).Blocked (inhaleT S₀ s 𝓟) w :=
  proof_not_blocked_inhale hW2 𝓟 hp hc

/-- The exit of an exhale under `determinate`. -/
theorem exits_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s : Srt} {𝓟 : Fam 𝔸 (El s) W}
    (hd : 𝓟.Determinate) {w w₀ p : W} {e : El s} (hj : Join w₀ p w) (hp : p ∈ 𝓟.sat e)
    {B : Finset 𝔸} {z : El s} {w' : W}
    (hex : (M₀.withGhost El).Exits (exhaleT S₀ s 𝓟) w B z w') : z = e ∧ w' = w₀ :=
  proof_exits_exhale hW1 hd hj hp hex

/-- The exit of `new`: the state is unchanged and the name is among those bound. -/
theorem exits_new {w w' : W} {B : Finset 𝔸} {l : 𝔸}
    (hex : (M₀.withGhost El).Exits (newT 𝔸 S₀ El W) w B l w') :
    w' = w ∧ l ∈ B ∧ Disjoint B (supp w) :=
  proof_exits_new hex

end Ghost

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- Runs that neither diverge nor block compose, at one state.  The continuation is asked
about the states that the first part exits to, with names off any chosen finite set. -/
theorem total_bind_at (hE : M.Equivariant) {c : Tree S.R X}
    {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {s sQ : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q) (hc : M.Triple c P Q)
    {h g w : W} (hh : h ∈ P) (hj : SepAlg.Join h g w)
    (hct : ¬ M.Diverges c w ∧ ¬ M.Blocked c w) (D : Finset 𝔸)
    (hd : ∀ B x w' h₁, M.Exits c w B x w' → Disjoint B D → SepAlg.Join h₁ g w' → (x, h₁) ∈ Q →
      ¬ M.Diverges (d x) w' ∧ ¬ M.Blocked (d x) w') :
    ¬ M.Diverges (Tree.bind c d) w ∧ ¬ M.Blocked (Tree.bind c d) w :=
  proof_total_bind_at hE hs hQ hc hh hj hct D hd

end Machine

end SSA
