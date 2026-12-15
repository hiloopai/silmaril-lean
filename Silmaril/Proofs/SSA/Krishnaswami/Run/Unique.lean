module

public import Silmaril.SSA.Krishnaswami.Run.IterAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Unique.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Supports

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X Y Z : Type u} [MulAction (FinPerm 𝔸) X]
  [MulAction (FinPerm 𝔸) Y] [MulAction (FinPerm 𝔸) Z]

theorem FunSupports.proof_sumElim {α β γ : Type*} [MulAction (FinPerm 𝔸) α]
    [MulAction (FinPerm 𝔸) β] [MulAction (FinPerm 𝔸) γ] {s t : Set 𝔸} {f : α → γ} {k : β → γ}
    (hf : FunSupports s f) (hk : FunSupports t k) : FunSupports (s ∪ t) (Sum.elim f k) :=
  fun π hπ z => by
    cases z with
    | inl a => exact hf π (fun a ha => hπ a (Or.inl ha)) a
    | inr b => exact hk π (fun a ha => hπ a (Or.inr ha)) b

theorem FunSupports.proof_bind {s t : Set 𝔸} {f : X → Tree S.R Y} {k : Y → Tree S.R Z}
    (hf : FunSupports s f) (hk : FunSupports t k) :
    FunSupports (s ∪ t) (fun x => Tree.bind (f x) k) := fun π hπ x => by
  show π • Tree.bind (f x) k = Tree.bind (f (π • x)) k
  rw [Tree.smul_bind, hf π (fun a ha => hπ a (Or.inl ha))]
  congr 1
  funext y
  rw [hk π (fun a ha => hπ a (Or.inr ha)), smul_inv_smul]

end Supports

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem Agree.proof_refl (e : Tree S.R Z) (P : Set W) : M.Agree e e P := fun _ _ _ _ _ => rfl

theorem Agree.proof_trans {e e' e'' : Tree S.R Z} {P : Set W} (h : M.Agree e e' P)
    (h' : M.Agree e' e'' P) : M.Agree e e'' P :=
  fun h₀ hh g w hj => (h h₀ hh g w hj).trans (h' h₀ hh g w hj)

theorem Agree.proof_dagger_unique (hE : M.Equivariant) (hI : M.NoInvent)
    {c : X → Tree S.R (Y ⊕ X)} {s : Y → Tree S.R Z} {u : X → Tree S.R Z}
    {sc ss su sQ : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hss : FunSupports (↑ss : Set 𝔸) s) (hus : FunSupports (↑su : Set 𝔸) u)
    {ι : Type*} {r : ι → ι → Prop} (hwf : WellFounded r) {I : ι → Set (X × W)}
    {Q : Set (Y × W)} {sL : ι → Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hL : ∀ n, Supports (↑(sL n) : Set 𝔸) {p | ∃ m, r m n ∧ p ∈ I m})
    (hc : ∀ x n, M.Triple (c x) {h | (x, h) ∈ I n} (sumPost Q {p | ∃ m, r m n ∧ p ∈ I m}))
    (hu : ∀ x n, M.Agree (u x) (Tree.bind (c x) (Sum.elim s u)) {h | (x, h) ∈ I n})
    (x : X) (n : ι) :
    M.Agree (u x) (Tree.bind (Tree.dagger c x) s) {h | (x, h) ∈ I n} := by
  have hv : ∀ x, Tree.bind (Tree.dagger c x) s =
      Tree.bind (c x) (Sum.elim s fun x => Tree.bind (Tree.dagger c x) s) := by
    intro x
    rw [Tree.dagger_fix c x, Tree.bind_assoc]
    congr 1
    funext z
    cases z with
    | inl y => exact Tree.ret_bind _ _
    | inr x' => rfl
  have hvs : FunSupports (↑(sc ∪ ss) : Set 𝔸) fun x => Tree.bind (Tree.dagger c x) s := by
    rw [Finset.coe_union]
    exact hcs.dagger.proof_bind hss
  have hd : FunSupports (↑(ss ∪ su) : Set 𝔸) (Sum.elim s u) := by
    rw [Finset.coe_union]
    exact hss.proof_sumElim hus
  have hd' : FunSupports (↑(ss ∪ (sc ∪ ss)) : Set 𝔸)
      (Sum.elim s fun x => Tree.bind (Tree.dagger c x) s) := by
    rw [Finset.coe_union]
    exact hss.proof_sumElim hvs
  induction n using hwf.induction generalizing x with
  | _ n ih =>
    refine (hu x n).proof_trans ?_
    rw [hv x]
    refine Agree.bind hE hI (hcs.apply x) (hcs.apply x) hd hd' (supports_sumPost hQ (hL n))
      (hc x n) (Agree.proof_refl _ _) fun z => ?_
    cases z with
    | inl y => exact Agree.proof_refl _ _
    | inr x' =>
      rintro h ⟨m, hm, hmem⟩ g w hj
      exact ih m hm x' h hmem g w hj

end Machine

end SSA
