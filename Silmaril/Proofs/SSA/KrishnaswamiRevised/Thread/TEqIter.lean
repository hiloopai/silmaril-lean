module

public import Silmaril.SSA.Krishnaswami.Thread.TEqIter.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.TEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqIter.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sc : Finset 𝔸}
  {c c' : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)}

theorem TEqRev.proof_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hJ : Monotone J) (hSp : Monotone Sp)
    (hc : FunSupports (↑sc : Set 𝔸) c) (hc' : FunSupports (↑sc : Set 𝔸) c')
    (h : ∀ D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J D →
      M.TEqRev sem (fun D => sumPost (Q D) (J D)) Sp D (c x) (c' x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.TEqRev sem Q Sp D (Tree.dagger c x) (Tree.dagger c' x) p := by
  refine TEqRev.unif (τ := id) (J' := J) hE hI hW hQ hJ hJ hSp hc hc' (fun _ _ _ => rfl)
    (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).unfold.safe)
    (fun D x p h1 h2 h3 => (h D x p h1 h2 h3).unfold.safe') (fun D x p h1 h2 h3 => ?_) hsc hx hm
  have e : (Sum.elim (fun y => Tree.ret (Sum.inl y)) fun x' => Tree.ret (Sum.inr (id x'))) =
      (Tree.ret : Y ⊕ X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) :=
    funext fun w => by cases w <;> rfl
  rw [e, Tree.bind_ret]
  exact h D x p h1 h2 h3

end Machine

end SSA
