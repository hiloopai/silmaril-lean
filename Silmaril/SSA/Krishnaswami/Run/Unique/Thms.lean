module

public import Silmaril.SSA.Krishnaswami.Run.IterAgree.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Run.Unique

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Unique.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Unique fixed points (lab-assertions-theory.md 3.10, (M6′))

`Agree.dagger_unique`: if `c x : 𝓘ⁿ_x ⟶ 𝒬 + ⋃ { 𝓘ᵐ | m ≺ n }` and `u x ≈ c x ; [s, u]` on `𝓘ⁿ_x` for every `x`
and `n`, with `≺` well founded, then `u x ≈ c† x ; s` on `𝓘ⁿ_x`.

As the proof file says, the hypotheses `u x : 𝓘ⁿ_x ⟶ 𝒬'` and `s y : 𝒬_y ⟶ 𝒬'` of the theory are not used,
and they are not asked for here.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Supports

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y Z : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) Z]

theorem FunSupports.mono {α β : Type*} [MulAction (FinPerm 𝔸) α] [MulAction (FinPerm 𝔸) β]
    {s t : Set 𝔸} {f : α → β} (h : FunSupports s f) (hst : s ⊆ t) : FunSupports t f :=
  fun π hπ x => h π (fun a ha => hπ a (hst ha)) x

theorem FunSupports.sumElim {α β γ : Type*} [MulAction (FinPerm 𝔸) α]
    [MulAction (FinPerm 𝔸) β] [MulAction (FinPerm 𝔸) γ] {s t : Set 𝔸} {f : α → γ} {k : β → γ}
    (hf : FunSupports s f) (hk : FunSupports t k) : FunSupports (s ∪ t) (Sum.elim f k) :=
  FunSupports.proof_sumElim hf hk

/-- `x ↦ f x ; k` is supported by the supports of `f` and `k`. -/
theorem FunSupports.bind {s t : Set 𝔸} {f : X → Tree S.R Y} {k : Y → Tree S.R Z}
    (hf : FunSupports s f) (hk : FunSupports t k) :
    FunSupports (s ∪ t) (fun x => Tree.bind (f x) k) :=
  FunSupports.proof_bind hf hk

end Supports

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem Agree.refl (e : Tree S.R Z) (P : Set W) : M.Agree e e P :=
  Agree.proof_refl e P

theorem Agree.trans {e e' e'' : Tree S.R Z} {P : Set W} (h : M.Agree e e' P)
    (h' : M.Agree e' e'' P) : M.Agree e e'' P :=
  Agree.proof_trans h h'

theorem Agree.mono {e e' : Tree S.R Z} {P P' : Set W} (h : M.Agree e e' P) (hP : P' ⊆ P) :
    M.Agree e e' P' :=
  fun h₀ hh g w hj => h h₀ (hP hh) g w hj

/-- 3.10: unique fixed points. -/
theorem Agree.dagger_unique (hE : M.Equivariant) (hI : M.NoInvent)
    {c : X → Tree S.R (Y ⊕ X)} {s : Y → Tree S.R Z} {u : X → Tree S.R Z}
    {sc ss su sQ : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hss : FunSupports (↑ss : Set 𝔸) s) (hus : FunSupports (↑su : Set 𝔸) u)
    {ι : Type*} {r : ι → ι → Prop} (hwf : WellFounded r) {I : ι → Set (X × W)}
    {Q : Set (Y × W)} {sL : ι → Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hL : ∀ n, Supports (↑(sL n) : Set 𝔸) {p | ∃ m, r m n ∧ p ∈ I m})
    (hc : ∀ x n, M.Triple (c x) {h | (x, h) ∈ I n} (sumPost Q {p | ∃ m, r m n ∧ p ∈ I m}))
    (hu : ∀ x n, M.Agree (u x) (Tree.bind (c x) (Sum.elim s u)) {h | (x, h) ∈ I n})
    (x : X) (n : ι) :
    M.Agree (u x) (Tree.bind (Tree.dagger c x) s) {h | (x, h) ∈ I n} :=
  Agree.proof_dagger_unique hE hI hcs hss hus hwf hQ hL hc hu x n

end Machine

end SSA
