module

public import Silmaril.SSA.KrishnaswamiPoolLiberal.Thread.PoolLiberal.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLiberal.Thread.PoolLiberal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberal.lean
   Revision c93ed2c83d55637022dc372f55ffaeef75a74928. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

/-- A support of a state supports its pool, its product and the state of `E`, and has its stand-ins and
the names of its entries. -/
theorem LibSt.supports_iff {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LibSt 𝔸 S W Fml X Q} :
    Supports (↑s : Set 𝔸) x ↔ Supports (↑s : Set 𝔸) x.pool ∧ Supports (↑s : Set 𝔸) x.prod ∧
      Supports (↑s : Set 𝔸) x.env ∧ x.free ⊆ s ∧ x.priv ⊆ s :=
  LibSt.proof_supports_iff

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A finite map without the names of `P`, permuted. -/
theorem FMap.smul_without {β : Type*} [SMul (FinPerm 𝔸) β] (π : FinPerm 𝔸) (m : FMap 𝔸 β)
    (P : Finset 𝔸) : π • (m.without P) = (π • m).without (P.map π.toEmbedding) :=
  FMap.proof_smul_without π m P

omit [Infinite 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A finite map without no name. -/
theorem FMap.without_empty {β : Type*} (m : FMap 𝔸 β) : m.without ∅ = m :=
  FMap.proof_without_empty m

omit [Infinite 𝔸] in
/-- The tokens of a part without the names of `P`, permuted. -/
theorem stripTok_smul (π : FinPerm 𝔸) (P : Finset 𝔸) (g : Part 𝔸 W Fml) :
    π • stripTok P g = stripTok (P.map π.toEmbedding) (π • g) :=
  proof_stripTok_smul π P g

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- With no name left out it is the part. -/
theorem stripTok_empty (g : Part 𝔸 W Fml) : stripTok ∅ g = g :=
  proof_stripTok_empty g

variable {M : Machine 𝔸 S W}

section Liberal

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {x x' : LibSt 𝔸 S W Fml X E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}

omit [Infinite 𝔸] in
/-- A stand-in that is new to the pool and to `E`, permuted. -/
theorem new_smul (π : FinPerm 𝔸) {σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} {B V : Finset 𝔸}
    (h : ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) σ₂ ∧ Supports (↑s₀ : Set 𝔸) q ∧
      Disjoint (B ∩ V) s₀) :
    ∃ s₀ : Finset 𝔸, Supports (↑s₀ : Set 𝔸) (π • σ₂) ∧ Supports (↑s₀ : Set 𝔸) (π • q) ∧
      Disjoint (B.map π.toEmbedding ∩ V.map π.toEmbedding) s₀ :=
  proof_new_smul π h

/-- A step of a thread of the pool of the liberal environment, permuted. -/
theorem LbThr.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) (h : LbThr M sem E x B N l x') :
    LbThr M sem E (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • x') :=
  LbThr.proof_smul hE hsem hN hπ h

/-- The names that the step names as made are among those that are known after it. -/
theorem LbThr.known (hW : NomSepAlg.W1 𝔸 W) (h : LbThr M sem E x B N l x') : B ⊆ N :=
  LbThr.proof_known hW h

/-- The label of the step makes no entry. -/
theorem LbThr.made_eq (h : LbThr M sem E x B N l x') : l.made = ∅ :=
  LbThr.proof_made_eq h

/-- **A step of a thread of the pool of the liberal environment invents no name**: the state after it,
and its label, have the names of the state before, those named as made, and those that the pool
gives.  A stand-in that the step makes is a name of the state before. -/
theorem LbThr.made (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s) (hx : Supports (↑s : Set 𝔸) x)
    (h : LbThr M sem E x B N l x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l :=
  LbThr.proof_made hW hM hI hN hGs hx h

end Liberal

/-- **The liberal environment has names**, if `E` has, and the permutations that fix them keep `F`. -/
theorem Env.Named.liberal (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (Env.liberal M sem E F).Named G :=
  Env.Named.proof_liberal hW hM hE hI hsem hN hF

/-! ## With no thread beside it -/

section Start

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-- The part that the liberal environment shows with no thread beside it is the part of `E`. -/
theorem liberal_part_start (q : E.Q) :
    (Env.liberal M sem E F).part (LibSt.start S X (E.part q) q) = E.part q :=
  proof_liberal_part_start q

/-- **With no thread beside it and no stand-in the liberal environment is `E`**: a step of a pool beside
`E` is its step beside the liberal environment, and a move of `E` is its move, with the same mark. -/
theorem liberal_start :
    Sys.Sim (sys M sem E) (sys M sem (Env.liberal M sem E F))
      fun u v => v = (u.1, u.2.1, LibSt.start S X (E.part u.2.2) u.2.2) :=
  proof_liberal_start

/-- The names of a pool beside `E` are known beside the liberal environment with no thread beside it. -/
theorem Start.liberal (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (h : Start E D T t p o q) :
    Start (Env.liberal M sem E F) D T t p o (LibSt.start S X (E.part q) q) :=
  Start.proof_liberal hW hM hE hI hsem hF h

end Start

end SC.Pool

end SSA
