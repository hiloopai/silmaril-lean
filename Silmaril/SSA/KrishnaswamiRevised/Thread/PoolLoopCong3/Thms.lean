module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLoopCong3

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong3.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

namespace KeptRev

variable {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}

/-- A step of a thread. -/
theorem step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : KeptRev M sem t Q D σ g) {s : 𝔸}
    {B N : Finset 𝔸} (hs : Step M sem σ g s B N σ') (hd : Disjoint B D) :
    KeptRev M sem t Q (D ∪ N) σ' g :=
  proof_step hQ h hs hd

/-- A move of the environment. -/
theorem move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : KeptRev M sem t Q D σ g)
    {l : MvLbl 𝔸 W Fml X} (hm : Move sem σ g l σ' g') (hfit : Fits sem σ' g') :
    KeptRev M sem t Q D σ' g' :=
  proof_move hQ h hm hfit

/-- A step beside an environment. -/
theorem sys_step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : KeptRev M sem t Q u.1 u.2.1 (E.part u.2.2))
    (hs : (sys M sem E).step u u') : KeptRev M sem t Q u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_sys_step hQ h hs

/-- A move beside an environment. -/
theorem sys_move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X} {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : KeptRev M sem t Q u.1 u.2.1 (E.part u.2.2))
    (hm : (sys M sem E).move u acc u') : KeptRev M sem t Q u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_sys_move hQ h hm

/-- A run beside an environment. -/
theorem reach (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (h : KeptRev M sem t Q u.1 u.2.1 (E.part u.2.2)) :
    KeptRev M sem t Q u'.1 u'.2.1 (E.part u'.2.2) :=
  proof_reach hQ hr h

/-- **The pool before `t` returned.**  The result of `t` in the outbox is a thread at `ret` again. -/
theorem unret (h : KeptRev M sem t Q D σ g) {z : X} {r : Part 𝔸 W Fml}
    (ho : σ.out.val t = some (z, r))
    (hz : Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R X)) :
    Unret σ.out.dom σ ((σ.dropOut t).setThr t (Tree.ret z) r) ∧
      GoodQRev M sem (only t Q) D ((σ.dropOut t).setThr t (Tree.ret z) r) g :=
  proof_unret h ho hz

end KeptRev

/-- **Another tree for the thread `t`**, safe with the same part for the results in `Q'`, and which does not
stop: the pool is good for `t` that only returns in `Q'`. -/
theorem GoodQRev.only_setThr {t : 𝔸} {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hG : GoodQRev M sem (only t Q) D σ g) (ht : σ.pool.val t = some (c, p))
    (hc' : M.SafeDRev sem Q' (fun _ => ∅) D c' p) :
    GoodQRev M sem (only t Q') D (σ.setThr t c' p) g :=
  GoodQRev.proof_only_setThr hG ht hc'

/-! ## The two readings, for another first pool -/

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 Z] in
/-- The reading of a pool that goes on, for another first pool that goes on to the same pool. -/
theorem FRelRev.setPool {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelRev M sem E d u (D₁, σ₁, x))
    (hP : ∀ ρ, PRel (Cont d) NoRes σ₁ ρ → PRel (Cont d) NoRes σ₁' ρ)
    (hids : σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ D₁) : FRelRev M sem E d u (D₁, σ₁', x) := by
  obtain ⟨ρ₁, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨ρ₁, hP ρ₁ h1, h2, h3, h4, h5, hids⟩

omit [Nominal 𝔸 Z] in
/-- **Another tree for a thread of the first pool.**  The pool that goes on has the tree followed
by `d`, for that thread. -/
theorem FRelRev.hybrid {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {t : 𝔸}
    {w₀ : Tree (thrSigF 𝔸 Fml S).R Z} {r : Part 𝔸 W Fml}
    (h : FRelRev M sem E d u (D₁, σ₁, x)) (ht : σ₁.pool.val t = some (w₀, r))
    (w : Tree (thrSigF 𝔸 Fml S).R Z) :
    BRel sem E d (D₁, σ₁.setThr t w r, x) (u.1, u.2.1.setThr t (Tree.bind w d) r, u.2.2) :=
  FRelRev.proof_hybrid h ht w

end Readings

end Pool

end SSA
