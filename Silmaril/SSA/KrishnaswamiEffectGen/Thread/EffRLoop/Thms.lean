module

public import Silmaril.SSA.KrishnaswamiEffectGen.Thread.EffRLoop.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEffectGen.Thread.EffRLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRLoop.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Read-only iteration by a body that either returns a value or diverges. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W}
  {A Y : Type u} [Nominal 𝔸 A] [Nominal 𝔸 Y]

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem dagger_ret_or_bot {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (h : ∀ x, c x = ⊥ ∨ ∃ z, c x = Tree.ret z) (x : A) :
    Tree.dagger c x = ⊥ ∨ ∃ y, Tree.dagger c x = Tree.ret y :=
  proof_eg_dagger_ret_or_bot h x

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸} {Inv : A → Prop}
  {p : Part 𝔸 W Fml}

theorem roBody_cases (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (Inv : A → Prop) (p : Part 𝔸 W Fml) (a : A) :
    (roBody M sem D c Inv p a = ⊥ ∧
        ¬ ((supp a ⊆ D ∧ Inv a) ∧ ∃ z, LeRet M sem D (c a) (Tree.ret z) p)) ∨
      ∃ z, roBody M sem D c Inv p a = Tree.ret z ∧
        LeRet M sem D (c a) (Tree.ret z) p ∧ supp a ⊆ D ∧ Inv a :=
  proof_eg_roBody_cases M sem D c Inv p a

theorem roBody_funSupports :
    FunSupports (↑D : Set 𝔸) (roBody M sem D c Inv p) :=
  proof_eg_roBody_funSupports

/-- Read-only refinement is preserved by feedback when every possible right return stays in the invariant. -/
theorem RoR.dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hcs : FunSupports (↑sd : Set 𝔸) c) (hsd : sd ⊆ D)
    (hro : ∀ a, supp a ⊆ D → Inv a → RoR M sem D (c a) p)
    (hinv : HasStart S (Y ⊕ A) sem D p → ∀ a, supp a ⊆ D → Inv a → ∀ a',
      LeRet M sem D (c a) (Tree.ret (Sum.inr a')) p → Inv a')
    {a : A} (ha : supp a ⊆ D) (hm : Inv a) : RoR M sem D (Tree.dagger c a) p :=
  RoR.proof_eg_dagger hW hM hE hI hsem hcs hsd hro hinv ha hm

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (dagger_ret_or_bot roBody roBody_cases roBody_funSupports)
end SSA.SC.Pool

namespace SSA.SC.Pool.RoR
export _root_.SSA.Pool.RoR (dagger)
end SSA.SC.Pool.RoR
