module

public import Silmaril.SSA.Krishnaswami.Par.Lock.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.Lock.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Lock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {ι : Type u}

variable {M}

variable [DecidableEq ι]

section Family

omit [DecidableEq ι] in
/-- The locks of a family have no names, if its actions and what they guard have none. -/
theorem Locks.ofFamily_closed {acq rel : ι → S.Act} {okA : ∀ i, S.R (acq i) → Prop}
    {okR : ∀ i, S.R (rel i) → Prop} {R : ι → Set W} {hi : Function.Injective acq}
    {hr : Function.Injective rel} {hne : ∀ i j, acq i ≠ rel j}
    {hacq : ∀ i b, okA i b → ∀ h r h', r ∈ R i → Join h r h' →
      ∃ O, M.step (acq i) h = some O ∧ Res.mk ∅ (b, h') ∈ O}
    {hrel : ∀ i h, M.step (rel i) h ≠ none → ∃ r h'', r ∈ R i ∧ Join h'' r h ∧
      ∀ b, okR i b → ∃ O, M.step (rel i) h = some O ∧ Res.mk ∅ (b, h'') ∈ O}
    (facq : ∀ (π : FinPerm 𝔸) i, π • acq i = acq i) (frel : ∀ (π : FinPerm 𝔸) i, π • rel i = rel i)
    (fokA : ∀ (π : FinPerm 𝔸) i (b : S.R (acq i)), okA i b → okA i (π • b))
    (fokR : ∀ (π : FinPerm 𝔸) i (b : S.R (rel i)), okR i b → okR i (π • b))
    (fR : ∀ (π : FinPerm 𝔸) i r, r ∈ R i → π • r ∈ R i) :
    (Locks.ofFamily M acq rel okA okR R hi hr hne hacq hrel).Closed :=
  Locks.proof_ofFamily_closed facq frel fokA fokR fR

end Family

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {ι : Type u}

/-- The locks of the machine with ghost steps have no names, if their families have none. -/
theorem ghostLocks_closed (hW1 : NomSepAlg.W1 𝔸 W) {s : ι → Srt}
    (𝓟 : ∀ i, Fam 𝔸 (El (s i)) W) (e : ∀ i, El (s i)) (hdet : ∀ i, (𝓟 i).Determinate)
    (hone : ∀ i a p, p ∈ (𝓟 i).sat a → a = e i)
    (he : ∀ i, supp (𝔸 := 𝔸) (e i) ⊆ supp (𝓟 i))
    (hnames : ∀ i, ∀ p ∈ (𝓟 i).sat (e i), supp (𝔸 := 𝔸) p ⊆ supp (𝓟 i))
    (hinj : Function.Injective fun i => (⟨s i, 𝓟 i⟩ : Σ s, Fam 𝔸 (El s) W))
    (hfix : ∀ (π : FinPerm 𝔸) i, π • 𝓟 i = 𝓟 i) (hfe : ∀ (π : FinPerm 𝔸) i, π • e i = e i) :
    (ghostLocks M₀ hW1 𝓟 e hdet hone he hnames hinj).Closed :=
  proof_ghostLocks_closed hW1 𝓟 e hdet hone he hnames hinj hfix hfe

end Ghost

end Machine

end SSA
