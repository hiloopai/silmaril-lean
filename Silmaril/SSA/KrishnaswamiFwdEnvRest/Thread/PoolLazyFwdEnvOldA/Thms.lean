module

public import Silmaril.SSA.KrishnaswamiForwardHeap.Product.PoolLazyFwdEnv.Thms
public import Silmaril.SSA.KrishnaswamiForwardHeap.Thread.PoolLazyFwdTok.Thms
public import Silmaril.SSA.KrishnaswamiPoolScript.Thread.PoolSidesOne.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOldA

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdEnvOldA.lean
   Revision f0941925ff744392f35ff862be1fee22e9cd6ad8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vf0941925.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
/-- Two permutations that agree on a set map it to the same set. -/
theorem feo_map_congr {A : Finset 𝔸} {π ρ : FinPerm 𝔸} (h : ∀ a ∈ A, π a = ρ a) :
    A.map π.toEmbedding = A.map ρ.toEmbedding :=
  proof_feo_map_congr h

/-- **A step of a thread, as a move, with the least names learnt**: a set of names of the pool, of
the names made and of the label. -/
theorem feo_bstep_least (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ t B N l σ₂') (hσ : Supports (↑s : Set 𝔸) σ₂) :
    ∃ N₀ : Finset 𝔸, N₀ ⊆ s ∪ B ∪ l.names ∧ BStep M sem σ₂ t B N₀ l σ₂' :=
  proof_feo_bstep_least hW hM hI h hσ

/-- The names that a step of a thread in a table of its own learns, at a node that is no action of
the model: names of the pool and names made. -/
theorem feo_step_N {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N s : Finset 𝔸}
    (h : Step M sem σ g t B N σ') (hσ : Supports (↑s : Set 𝔸) σ)
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      σ.pool.val t ≠ some (Tree.node ⟨.inl k, v⟩ κ, p)) :
    N ⊆ s ∪ B :=
  proof_feo_step_N h hσ hna

variable {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- A step that makes no stand-in: the names made are apart from the stand-ins. -/
theorem feo_lbThr_apart {o o' : LibSt 𝔸 S W Fml X E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : SSA.SC.Pool.LbThr M sem E o B N l o') (hfr : o'.free = o.free) :
    o'.free = o.free ∧ Disjoint B o.free :=
  proof_feo_lbThr_apart h hfr

/-- **A step of an old thread, with the least names learnt**, if it makes no stand-in: names of the
old threads, of the names made and of the label. -/
theorem feo_lbThr_least (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {o o' : LibSt 𝔸 S W Fml X E.Q} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : SSA.SC.Pool.LbThr M sem E o B N l o') (hfr : o'.free = o.free)
    (hs : Supports (↑s : Set 𝔸) o.pool) :
    ∃ N₀ : Finset 𝔸, N₀ ⊆ s ∪ B ∪ l.names ∧ SSA.SC.Pool.LbThr M sem E o B N₀ l o' :=
  proof_feo_lbThr_least hW hM hI h hfr hs

/-- **A step of an old thread that makes no stand-in is a step of the state with no stand-in that
is not made.** -/
theorem feo_lbThr_noFree {o o' : LibSt 𝔸 S W Fml X E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : SSA.SC.Pool.LbThr M sem E o B N l o') (hfr : o'.free = o.free) :
    SSA.SC.Pool.LbThr M sem E (LibSt.noFree o) B N l (LibSt.noFree o') :=
  proof_feo_lbThr_noFree h hfr

/-- **The old threads after a step**: a support of those before, with the names made and those that
the pool gives, supports them; the state of `E` stays. -/
theorem feo_lbThr_pool (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {o o' : LibSt 𝔸 S W Fml X E.Q} {B N s : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : SSA.SC.Pool.LbThr M sem E o B N l o') (hfr : o'.free = o.free)
    (hs : Supports (↑s : Set 𝔸) o.pool) :
    Supports (↑(s ∪ B ∪ l.given) : Set 𝔸) o'.pool ∧ o'.env = o.env :=
  proof_feo_lbThr_pool hW hM hI h hfr hs

/-- The tokens of a part after a node that makes no entry: those before, and the names of the part
that the node takes from the table. -/
theorem feo_tkn_tact {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T g l T' g') (hm : l.made = ∅) : tkn g' ⊆ tkn g ∪ l.given :=
  proof_feo_tkn_tact h hm

/-- The same, for a node done by the environment. -/
theorem feo_tkn_eact {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') (hm : l.made = ∅) : tkn g' ⊆ tkn g ∪ l.given :=
  proof_feo_tkn_eact h hm

/-- The same, for a label of a move that makes no entry and takes no result. -/
theorem feo_tkn_mvOk {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : MvOk sem g l g') (hm : l.made = ∅) (hc : ∀ t x p o, l ≠ .cont t x p o) :
    tkn g' ⊆ tkn g ∪ l.given :=
  proof_feo_tkn_mvOk h hm hc

/-- **A move of the real pool of the round is a move of the lazy pool**, renamed by `π`, with the
same label at the type of the lazy side, if the real pool renamed is the lazy one (`RoundPool` and
the same table).  The label takes no result. -/
theorem feo_round_move
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {τz : Zr → Z} {π : FinPerm 𝔸} {σr σr' : Cfg 𝔸 S W Fml Zr}
    {σ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml} {lb : MvLbl 𝔸 W Fml Zr} {l₀ : MvLbl 𝔸 W Fml Y}
    (hR : RoundPool τz (π • σr) σ) (htbl : (π • σr).toTbl = σ.toTbl)
    (hl : LRel NoRes lb l₀) (hmv : Move sem σr g lb σr' g') :
    ∃ (lz : MvLbl 𝔸 W Fml Z) (σ' : Cfg 𝔸 S W Fml Z), LRel NoRes lz (π • l₀) ∧
      Move sem σ (π • g) lz σ' (π • g') ∧ RoundPool τz (π • σr') σ' ∧
      (π • σr').toTbl = σ'.toTbl :=
  proof_feo_round_move hsem hR htbl hl hmv

end SSA.Vf0941925.SC.Pool
