module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyBeside

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyBeside.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

section Tree

variable {sem : Fml → Set (Part 𝔸 W Fml)} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p g z : Part 𝔸 W Fml}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Cfg.slots_setThr_tree (ht : σ.pool.val t = some (c, p)) :
    (σ.setThr t c' p).slots = σ.slots :=
  Cfg.proof_slots_setThr_tree ht

theorem Cfg.part_setThr_tree (ht : σ.pool.val t = some (c, p)) (g : Part 𝔸 W Fml) :
    (σ.setThr t c' p).part g = σ.part g :=
  Cfg.proof_part_setThr_tree ht g

/-- The product of the parts of a pool, with another tree for a thread. -/
theorem prod_setThr_tree (ht : σ.pool.val t = some (c, p)) :
    BigJoin ((σ.setThr t c' p).part g) (σ.setThr t c' p).slots z ↔
      BigJoin (σ.part g) σ.slots z :=
  proof_prod_setThr_tree ht

/-- Whether a pool fits does not depend on the tree of a thread. -/
theorem fitsAt_setThr_tree (ht : σ.pool.val t = some (c, p)) :
    FitsAt sem (σ.setThr t c' p) g z ↔ FitsAt sem σ g z :=
  proof_fitsAt_setThr_tree ht

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The postcondition at `stop` is that of the run token. -/
theorem Cfg.stopPost_congr {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (h : σ'.tok.val t = σ.tok.val t) : σ'.stopPost sem t = σ.stopPost sem t :=
  Cfg.proof_stopPost_congr h

end Tree

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## Exchanges -/

section Exchange

variable {K K' : KMap 𝔸} {t : 𝔸} {σ σ₀ τ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}

/-- An exchange keeps the fit. -/
theorem Exch.fitsAt (hx : Exch M sem K t σ σ₀) : FitsAt sem σ₀ g z ↔ FitsAt sem σ g z := by
  cases hx with
  | same => exact Iff.rfl
  | swap ht _ _ _ => exact fitsAt_setThr_tree ht

/-- An exchange keeps the product of the parts. -/
theorem Exch.side (hx : Exch M sem K t σ σ₀) :
    BigJoin (σ₀.part g) σ₀.slots z ↔ BigJoin (σ.part g) σ.slots z := by
  cases hx with
  | same => exact Iff.rfl
  | swap ht _ _ _ => exact prod_setThr_tree ht

/-- **An exchange, in another pool.**  It is no exchange; or it is the exchange of the tree of
the thread, in any pool with the same thread and the same run token, for more names of the
thread. -/
theorem Exch.transfer (hx : Exch M sem K t σ σ₀) (hp : τ.pool.val t = σ.pool.val t)
    (hk : τ.tok.val t = σ.tok.val t) (hK : K.get t ⊆ K'.get t) :
    σ₀ = σ ∨ ∃ (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t = some (c, p) ∧ σ₀ = σ.setThr t c' p ∧
        Exch M sem K' t τ (τ.setThr t c' p) :=
  Exch.proof_transfer hx hp hk hK

/-- An exchange keeps the ids of the threads. -/
theorem Exch.pool_dom (hx : Exch M sem K t σ σ₀) : σ₀.pool.dom = σ.pool.dom := by
  cases hx with
  | same => rfl
  | swap ht _ _ _ => exact Cfg.dom_setThr_tree ht

/-- **An exchange for a thread of the second of two pools side by side** is an exchange in the
second, for more names of the thread. -/
theorem Exch.split_right {σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml}
    (hx : Exch M sem K t σ σ₀) (hsp : Split σ σ₁ σ₂) (ht₂ : t ∈ σ₂.pool.dom)
    (hK : K.get t ⊆ K'.get t) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) :
    ∃ σ₀₂, Exch M sem K' t σ₂ σ₀₂ ∧ Split σ₀ σ₁ σ₀₂ ∧ BigJoin (σ₀₂.part g) σ₀₂.slots g₁ ∧
      σ₀₂.pool.dom = σ₂.pool.dom ∧ σ₀₂.out = σ₂.out :=
  Exch.proof_split_right hx hsp ht₂ hK hside

/-- **An exchange in the second of two pools side by side** is an exchange in the pool, for more
names of the thread. -/
theorem Exch.merge_right {σ₁ σ₂ σ₀₂ : Cfg 𝔸 S W Fml X} (hx : Exch M sem K t σ₂ σ₀₂)
    (hsp : Split σ σ₁ σ₂) (ht₂ : t ∈ σ₂.pool.dom) (hK : K.get t ⊆ K'.get t) :
    ∃ σ₀, Exch M sem K' t σ σ₀ ∧ Split σ₀ σ₁ σ₀₂ :=
  Exch.proof_merge_right hx hsp ht₂ hK

/-- An exchange keeps a support of the pool that has the names of the thread. -/
theorem Exch.supports {s : Finset 𝔸} (hx : Exch M sem K t σ σ₀)
    (hσ : Supports (↑s : Set 𝔸) σ) (hK : K.get t ⊆ s) : Supports (↑s : Set 𝔸) σ₀ :=
  Exch.proof_supports hx hσ hK

omit [Infinite 𝔸] in
theorem IsThr.smul (π : FinPerm 𝔸) {c : Tree (thrSigF 𝔸 Fml S).R X} (h : IsThr c) :
    IsThr (π • c) :=
  IsThr.proof_smul π h

omit [Infinite 𝔸] in
theorem AtThr.smul (π : FinPerm 𝔸) (h : AtThr σ t) : AtThr (π • σ) (π t) :=
  AtThr.proof_smul π h

omit [Infinite 𝔸] in
theorem atThr_smul_iff (π : FinPerm 𝔸) : AtThr (π • σ) (π t) ↔ AtThr σ t :=
  proof_atThr_smul_iff π

omit [Infinite 𝔸] in
/-- The postcondition at `stop` of a thread, permuted. -/
theorem stopPost_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (D₁ : Finset 𝔸) (y : Part 𝔸 W Fml)
    (hy : y ∈ σ.stopPost sem t D₁) :
    π • y ∈ (π • σ).stopPost sem (π t) (D₁.map π.toEmbedding) :=
  proof_stopPost_smul hsem π σ t D₁ y hy

/-- A chain, permuted. -/
theorem Chain.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) {Ks : Finset 𝔸}
    {p : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X} (h : Chain M sem Sp Ks p c c') :
    Chain M sem Sp' (Ks.map π.toEmbedding) (π • p) (π • c) (π • c') :=
  Chain.proof_smul hE hsem π hSp h

/-- **An exchange, permuted.** -/
theorem Exch.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (hx : Exch M sem K t σ σ₀) :
    Exch M sem (π • K) (π t) (π • σ) (π • σ₀) :=
  Exch.proof_smul hE hsem π hx

end Exchange

omit [Nominal 𝔸 X] in
theorem BStep.mem_pool {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ t B N l σ₂') : t ∈ σ₂.pool.dom :=
  BStep.proof_mem_pool h

section Named

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

theorem sloppy_smul (π : FinPerm 𝔸) (x : (E.sloppy M sem F).Q) :
    π • x = (x.1, π • x.2.1, π • x.2.2.1, π • x.2.2.2.1, π • x.2.2.2.2) := rfl

theorem sloppy_supports_iff {s : Set 𝔸} {x : (E.sloppy M sem F).Q} :
    Supports s x ↔ Supports s x.2.1 ∧
      Supports s (x.2.2 : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q) :=
  proof_sloppy_supports_iff

/-- **The environment with a pool with exchanges beside it has names**, if `E` has, and the
permutations that fix them keep `F`. -/
theorem Env.Named.sloppy (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {G : Finset 𝔸} (hN : E.Named G)
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (E.sloppy M sem F).Named G :=
  Env.Named.proof_sloppy hW hM hE hI hsem hN hF

end Named

end Pool

end SSA
