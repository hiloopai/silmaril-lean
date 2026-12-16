module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawForkFirst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawForkPast.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

/-!
# Moving a fork past a local computation

The parent can finish its local prefix on the retained resource. In the reverse
direction the child identifier is chosen after the prefix. Swapping fresh names
aligns the two pools. See `SSA.Pool.EquivSRev.fork_past` for both inclusions.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-! ## A `fork` that comes late -/

section Late

variable [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {P Q : Fml}
  {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X} {G : Finset 𝔸}

/-- A pool whose one thread is at a `fork`, and the pool after the `fork` with the id `a`.  The first
knows `a`, which is not among the names `D₀` of the pool and of the state of the environment. -/
inductive LkRel (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (t : 𝔸) (P Q : Fml)
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D D' D₀ : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {q : E.Q} {a : 𝔸}
      {pp pp' pc ps : Part 𝔸 W Fml} : D' ⊆ D → a ∈ D' → G ⊆ D₀ → D₀ ⊆ D → a ∉ D₀ →
      Known E D₀ σ q → (∀ s ∈ σ.pool.dom, s = t) → pc ∈ sem P →
      FJThr a t Q (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) (κ (Sum.inl a)) (κ (Sum.inr PUnit.unit))
        pp pp' pc ps σ τ →
      Fits sem τ (E.part q) → LkRel M sem E G t P Q κ (D, σ, q) (D', τ, q)

end Late

/-! ## The law -/

/-- The continuation of the `fork` on the left: the parent runs `d` and goes on with `r a`, and the
child runs `cc`. -/
noncomputable abbrev fpK {P Q : Fml} (cc : Tree (thrSigF 𝔸 Fml S).R X) {Zd : Type u}
    (d : Tree (thrSigF 𝔸 Fml S).R Zd) (r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X) :
    (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X :=
  Sum.elim (fun a => Tree.bind d (r a)) fun _ => cc

/-- The continuation of the `fork` on the right, after `d` has returned `x`. -/
noncomputable abbrev fpR {P Q : Fml} (cc : Tree (thrSigF 𝔸 Fml S).R X) {Zd : Type u}
    (r : 𝔸 → Zd → Tree (thrSigF 𝔸 Fml S).R X) (x : Zd) :
    (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X :=
  Sum.elim (fun a => r a x) fun _ => cc

end Pool

end SSA
