module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetThruAll.Thread.DetThruLoop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruLoop.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

section Ret

variable {E : SSA.Pool.Env 𝔸 W Fml X} {D Dw : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {y : X}
  {r : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A fitting return reaches its completed singleton autonomously. -/
theorem sreach_ret_done
    (hF : Fits sem (Cfg.one T t (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R X) r o) (E.part q)) :
    ∃ D' : Finset 𝔸, (sys M sem E).SReach (D, Cfg.one T t (Tree.ret y) r o, q)
      (D', Cfg.done T t y r o, q) :=
  Proofs.SC.Pool.sreach_ret_done hF

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A completed autonomous run from a return preserves its result and part. -/
theorem sreach_ret_inv {z' : X} {r' : Part 𝔸 W Fml}
    (h : (sys M sem E).SReach (D, Cfg.one T t (Tree.ret y) r o, q)
      (Dw, Cfg.done T t z' r' o, q)) : z' = y ∧ r' = r :=
  Proofs.SC.Pool.sreach_ret_inv h

end Ret

section Loop

variable {A : Type u} [Nominal 𝔸 A] {sd : Finset 𝔸}
  {b : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

/-- Use a finite unfolding to reason about completion and replay of an invariant loop. -/
theorem DetThru.dagger_cut (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hb : FunSupports (↑sd : Set 𝔸) b)
    (hc : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → (a', r) ∈ J D' →
      ValidRuns M sem (fun D => sumPost (Set.univ : Set (X × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D'
        (b a') r)
    (hd : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → supp r ⊆ D' →
      (a', r) ∈ J D' → DetThru M sem D' (b a') r)
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml}
    {o : Option Fml} (n : ℕ) {D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D₁)
    (ha : Supports (↑D₁ : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D₁)
    (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger b a) p o) (E.part q)) :
    ((∃ σ' q', Ends M sem E D₁
        (Cfg.one T t (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n a) p o) q σ' q') →
      ∃ (D₂ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml),
        (sys M sem E).SReach (D₁, Cfg.one T t (Tree.dagger b a) p o, q)
          (D₂, Cfg.done T t y r o, q)) ∧
    ∀ (D₂ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml),
      (sys M sem E).SReach
        (D₁, Cfg.one T t (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n a) p o, q)
        (D₂, Cfg.done T t y r o, q) →
      ShLeB387 M sem E D₁ (D₁, Cfg.one T t (Tree.dagger b a) p o, q) (D₂, Cfg.done T t y r o, q) :=
  Proofs.SC.Pool.DetThru.dagger_cut hW hM hE hI hsem hb hc hd n hsd ha hm hK hF

end Loop

/-- (T5) A valid invariant loop with a supported body and entry inherits revised replay. -/
theorem DetThru.dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {A : Type u} [Nominal 𝔸 A] {D sd : Finset 𝔸} {b : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {a : A} {p : Part 𝔸 W Fml}
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hb : FunSupports (↑sd : Set 𝔸) b) (hsd : sd ⊆ D)
    (hc : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → (a', r) ∈ J D' →
      ValidRuns M sem (fun D => sumPost (Set.univ : Set (X × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D'
        (b a') r)
    (hd : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → supp r ⊆ D' →
      (a', r) ∈ J D' → DetThru M sem D' (b a') r)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (_hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger b a) p) :
    DetThru M sem D (Tree.dagger b a) p :=
  Proofs.SC.Pool.DetThru.dagger hW hM hE hI hsem hJ hb hsd hc hd ha hm _hv

end SC.Pool

end SSA.Vb0560279
