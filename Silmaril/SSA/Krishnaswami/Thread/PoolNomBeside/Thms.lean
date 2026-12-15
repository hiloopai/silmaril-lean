module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolNomBeside

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolNomBeside.lean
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

/-! ## Two pools side by side -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Mix.smul {β : Type*} [MulAction (FinPerm 𝔸) β] (π : FinPerm 𝔸) {m m₁ m₂ : FMap 𝔸 β}
    (h : Mix m m₁ m₂) : Mix (π • m) (π • m₁) (π • m₂) :=
  Mix.proof_smul π h

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

omit [DecidableEq 𝔸] [Infinite 𝔸] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem Tbl.smul_nil (π : FinPerm 𝔸) : π • (Tbl.nil : Tbl 𝔸 W Fml) = Tbl.nil :=
  Tbl.proof_smul_nil π

omit [DecidableEq 𝔸] [Infinite 𝔸] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
theorem Tbl.supports_nil {s : Set 𝔸} : Supports s (Tbl.nil : Tbl 𝔸 W Fml) :=
  fun π _ => Tbl.smul_nil π

/-- Two pools side by side, permuted. -/
theorem Split.smul (π : FinPerm 𝔸) {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} (h : Split σ σ₁ σ₂) :
    Split (π • σ) (π • σ₁) (π • σ₂) :=
  Split.proof_smul π h

/-- A support of a pool and of the part of the environment supports the product of the parts. -/
theorem Cfg.supports_prod {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {s : Set 𝔸}
    (hσ : Supports s σ) (hg : Supports s g) (h : BigJoin (σ.part g) σ.slots z) : Supports s z :=
  Cfg.proof_supports_prod hσ hg h

/-! ## The nodes of the table -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem NodeOf.cast {c₀ c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml}
    {B N B' N' : Finset 𝔸} (h : NodeOf c l B N c') (hc₀ : c = c₀) (hB : B = B') (hN : N = N')
    (hc : c' = c'') : NodeOf c₀ l B' N' c'' :=
  NodeOf.proof_cast h hc₀ hB hN hc

/-- A node of the table, permuted. -/
theorem NodeOf.smul (π : FinPerm 𝔸) {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') :
    NodeOf (π • c) (π • l) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') :=
  NodeOf.proof_smul π h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The names that a node of the table makes are among those that the thread learns. -/
theorem NodeOf.made_subset {c c' : Tree (thrSigF 𝔸 Fml S).R X} {l : Lbl 𝔸 W Fml}
    {B N : Finset 𝔸} (h : NodeOf c l B N c') : B ⊆ N :=
  NodeOf.proof_made_subset h

variable {M : Machine 𝔸 S W}

omit [Nominal 𝔸 X] in
theorem BStep.cast {σ₂ σ₂' σ₂'' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N B' N' : Finset 𝔸}
    {l l' : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂') (hB : B = B') (hN : N = N')
    (hl : l = l') (hσ : σ₂' = σ₂'') : BStep M sem σ₂ s B' N' l' σ₂'' :=
  BStep.proof_cast h hB hN hl hσ

/-- A step of a thread, as a move, is equivariant. -/
theorem BStep.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ s B N l σ₂') :
    BStep M sem (π • σ₂) (π s) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • σ₂') :=
  BStep.proof_smul hE hsem π h

omit [Nominal 𝔸 X] in
/-- The names that a step makes are among those that the thread learns. -/
theorem BStep.made_subset (hW : NomSepAlg.W1 𝔸 W) {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂') : B ⊆ N :=
  BStep.proof_made_subset hW h

omit [Nominal 𝔸 X] in
/-- The id of a thread, or the lock, that a step makes is among the names that it makes. -/
theorem BStep.fresh {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} (h : BStep M sem σ₂ s B N l σ₂') : l.made ⊆ B :=
  BStep.proof_fresh h

/-- **A step of a thread, as a move, invents no name.**  A support of the pool, with the names
that the step makes and those that the table gives, supports the pool after and the label. -/
theorem BStep.supports (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ t B N l σ₂') (hσ : Supports (↑s : Set 𝔸) σ₂) :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) σ₂' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l :=
  BStep.proof_supports hW hM hI h hσ

/-! ## The environment with a pool beside it -/

section Beside

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}

/-- A step of a thread of the pool beside `E`, permuted. -/
theorem BsThr.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) (h : BsThr M sem E x B N l x') :
    BsThr M sem E (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) (π • x') :=
  BsThr.proof_smul hE hsem hN hπ h

/-- A move of `E` with a pool beside it, permuted. -/
theorem BsEnv.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) {acc : Bool}
    (h : BsEnv sem E x B N l acc x') :
    BsEnv sem E (π • x) (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc (π • x') :=
  BsEnv.proof_smul hsem hN hπ h

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem BsThr.known (hW : NomSepAlg.W1 𝔸 W) (h : BsThr M sem E x B N l x') : B ⊆ N :=
  BsThr.proof_known hW h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem BsEnv.known (hN : E.Named G) {acc : Bool} (h : BsEnv sem E x B N l acc x') : B ⊆ N :=
  BsEnv.proof_known hN h

omit [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 X] in
theorem BsThr.fresh (h : BsThr M sem E x B N l x') : l.made ⊆ B :=
  BsThr.proof_fresh h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem BsEnv.fresh (hN : E.Named G) {acc : Bool} (h : BsEnv sem E x B N l acc x') :
    l.made ⊆ B :=
  BsEnv.proof_fresh hN h

/-- A step of a thread of the pool beside `E` invents no name. -/
theorem BsThr.made (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s) (hx : Supports (↑s : Set 𝔸) x)
    (h : BsThr M sem E x B N l x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l :=
  BsThr.proof_made hW hM hI hN hGs hx h

/-- A move of `E` with a pool beside it invents no name. -/
theorem BsEnv.made (hN : E.Named G) {s : Finset 𝔸} (hGs : G ⊆ s)
    (hx : Supports (↑s : Set 𝔸) x) {acc : Bool} (h : BsEnv sem E x B N l acc x') :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) x' ∧ Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) l :=
  BsEnv.proof_made hN hGs hx h

end Beside

/-- **The environment with a pool beside it has names**, if `E` has, and the permutations that fix
them keep `F`. -/
theorem Env.Named.beside (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} {F : E.Q → Prop}
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (E.beside M sem F).Named G :=
  Env.Named.proof_beside hW hM hE hI hsem hN hF

end Pool

end SSA
