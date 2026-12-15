module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeUnfold.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolBridgeUnfold

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeUnfold.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

section RunLe

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem RunLe.trans (h : RunLe M sem E G u v) (h' : RunLe M sem E G v w) : RunLe M sem E G u w :=
  RunLe.proof_trans h h'

/-- A state shows what a state that it comes to shows. -/
theorem RunLe.of_reach (h : (sys M sem E).Reach v u) : RunLe M sem E G u v :=
  RunLe.proof_of_reach h

/-- A state whose names are known, renamed and with other names known, shows what the state
shows. -/
theorem RunLe.catch (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hG : G ⊆ u.1)
    (hK : Known E u.1 u.2.1 u.2.2) (hπ : ∀ a ∈ G, π a = a) :
    RunLe M sem E G u (Dp, π • u.2.1, π • u.2.2) :=
  RunLe.proof_catch hW hE hsem hN hG hK hπ

/-- The order of pools, as an order of states. -/
theorem PoolLe.runLe {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : PoolLe M sem E D σ σ' q) : RunLe M sem E G (D, σ, q) (D, σ', q) :=
  PoolLe.proof_runLe h

variable {D : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem RunLe.ends (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : RunLe M sem E D u (D, σ', q)) (hK' : Known E D σ' q) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q₂ : E.Q} (hr : (sys M sem E).Reach u (D₂, σ₂, q₂))
    (hemp : σ₂.pool.dom = ∅) : Ends M sem E D σ' q σ₂ q₂ :=
  RunLe.proof_ends hE hsem h hK' hr hemp

theorem RunLe.covers (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : RunLe M sem E D u (D, σ', q)) (hK' : Known E D σ' q) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q₂ : E.Q} (hr : (sys M sem E).Reach u (D₂, σ₂, q₂)) :
    Covers M sem E D σ' q q₂ :=
  RunLe.proof_covers hE hsem h hK' hr

theorem RunLe.divAt (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : RunLe M sem E D u (D, σ', q)) (hK' : Known E D σ' q) {D₂ : Finset 𝔸}
    {σ₂ : Cfg 𝔸 S W Fml X} {q₂ : E.Q} (hr : (sys M sem E).Reach u (D₂, σ₂, q₂))
    (hd : (sys M sem E).Div (D₂, σ₂, q₂)) : DivAt M sem E D σ' q q₂ :=
  RunLe.proof_divAt hE hsem h hK' hr hd

end RunLe

/-! ## Along the first segment -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Along the first segment of the thread `t` its token stays, and `t` may stop as before: a step
of the model changes the state of its part only, and a move of the environment keeps the run
token of a thread of the pool. -/
theorem seg_keeps {E : Env 𝔸 W Fml X} {t : 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {k : Tok 𝔸 Fml} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (segSys M sem E t).Reach u u')
    (ht : ∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W), u.2.1.pool.val t = some (c, (h, k)))
    (hSp : StopOk sem Sp (u.2.1.tok.val t)) :
    (∃ (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W), u'.2.1.pool.val t = some (c, (h, k))) ∧
      StopOk sem Sp (u'.2.1.tok.val t) :=
  proof_seg_keeps h ht hSp

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : TEqRel 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Pool.Tbl 𝔸 W Fml}
  {o : Option Fml}

open Pool in
/-- **From the end of the first segment.**  Let `c` and `c'` be in one unfolding of `≈_T` over a
relation `R` that is inside `≤`.  Where the thread of the pool of `c` is at an end of its first
segment, the pool of `c'` shows, from its start, what the pool of `c` shows from there, renamed by a
permutation that fixes the names known at the start. -/
theorem TEqF.at_end (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p → LeS M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqF sem R Q Sp D₀ c c' p) (hD : D₀ ⊆ D)
    (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) u₁) (he : u₁.2.1.AtEnd t) :
    RunLe M sem E D u₁ (D, Cfg.one T t c' p o, q) :=
  TEqF.proof_at_end hW hM hE hI hsem hR hSpm hF hD hS hSp hfit hr he

open Pool in
/-- **`≤` is closed under one unfolding of `≈_T`.**  Let `c` and `c'` be in one unfolding of `≈_T`
over a relation `R`, and let trees in `R` be in `≤`.  Then `c ≤ c'`. -/
theorem TEqF.le (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : ∀ Q Sp D c c' p, Monotone Sp → R Q Sp D c c' p → LeS M sem Sp D c c' p)
    (hSpm : Monotone Sp) (hF : M.TEqF sem R Q Sp D₀ c c' p) : LeS M sem Sp D₀ c c' p :=
  TEqF.proof_le hW hM hE hI hsem hR hSpm hF

end Machine

end SSA
