module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms
public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolSyncRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRBind.lean
   Revision 94785256fc1e5de0db30162f6e0627b0279c56d8. See docs/ssa/ssa-v2/krishnaswami-run-effects.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

section Inv

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {D₀ : Finset 𝔸}

/-- Joint deadlock is excluded while a thread is live. -/
def Free {X : Type u} (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  v.2.1.pool.dom ≠ ∅ → ¬ (sys M sem E).Dead v

/-- Decompose the bound pool into the prefix and its observer. -/
structure NbC (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (D₀ D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml Y) (q : E.Q) (σ₁ : Cfg 𝔸 S W Fml Z)
    (ρ₁ σ₂ : Cfg 𝔸 S W Fml Y) (g₁ : Part 𝔸 W Fml) : Prop where
  sub : D₀ ⊆ D
  left : PRel (Cont d) NoRes σ₁ ρ₁
  jl : JRel sem E (D, σ, q) (D, ρ₁, (σ₂, g₁, q))
  valid : Valid M sem (E.resume M sem d fun _ => False) Mid Sp t (D, σ₁, (σ₂, g₁, q))
  free : (sys M sem (E.resume M sem d fun _ => False)).Always
    (Free M sem (E.resume M sem d fun _ => False)) (D, σ₁, (σ₂, g₁, q))
  sound : Sound M sem E (D, σ, q)
  known : Known E D σ q
  id : t ∈ D
  stop : t ∈ σ.pool.dom → StopOk sem Sp (σ.tok.val t)

namespace NbC

variable {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q q' : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem thr_ok (hG : Sound M sem E (D, σ, q)) {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} (h : σ.pool.val s = some (c, p)) :
    (∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y),
      c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑D : Set 𝔸) c :=
  ⟨fun k v κ e => by
    subst e
    exact not_thrFault_step (hG.thread h).1, (hG.thread h).2⟩

end NbC

/-- Track the prefix before a return and the continuation after it. -/
inductive NbI (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (D₀ : Finset 𝔸) : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop
  | before {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
      {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml} :
      NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁ →
      (∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p)) → σ₂.pool.dom ∪ σ₂.out.dom = ∅ →
      NbI M sem E d Mid Sp t D₀ (D, σ, q)
  | after {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
      {ρ₁ σ₂ τ₁ τ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₂ : Part 𝔸 W Fml} :
      NbC M sem E d Mid Sp t D₀ D σ q σ₁ ρ₁ σ₂ g₁ → t ∉ σ₁.pool.dom →
      JRel sem E (D, σ, q) (D, τ₁, (τ₂, g₂, q)) →
      (sys M sem (E.beside M sem fun _ => False)).Always
        (Free M sem (E.beside M sem fun _ => False)) (D, τ₁, (τ₂, g₂, q)) →
      Disjoint (σ₂.pool.dom ∪ σ₂.out.dom) (τ₂.pool.dom ∪ τ₂.out.dom) →
      NbI M sem E d Mid Sp t D₀ (D, σ, q)

end Inv

section ThrF

variable {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W Fml X}

def AllThrF (σ : Cfg 𝔸 S W Fml X) : Prop :=
  ∀ s c p, σ.pool.val s = some (c, p) → ∃ c₀ : Tree S.R X, c = Tree.thrF c₀

end ThrF

end Pool

end SSA
