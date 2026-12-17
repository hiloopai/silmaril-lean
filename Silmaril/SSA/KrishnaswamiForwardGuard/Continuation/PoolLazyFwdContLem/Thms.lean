module

public import Silmaril.SSA.KrishnaswamiForwardChain.Phase.PoolLazyFwd.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardGuard.Continuation.PoolLazyFwdContLem

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdContLem.lean
   Revision 4e6bef02fc7818ad1ba39a0316a1411f8fb6bed8. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V4e6bef02.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.Vc44d1a9d.SC.Pool (FwdAt FwdMoveTo FwdStepOk FwdMoveThrOk FwdMoveContOk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-- **The product of the pool of the rest just after it has gone on from a result, from no thread**:
the part `L` of the environment, joined with the part of the result and its run token. -/
theorem resume_start_prod {L w p r : Part 𝔸 W Fml} {s : 𝔸}
    {u : Tree (thrSigF 𝔸 Fml S).R Y} {o : Option Fml}
    (h : BigJoin ((((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
        Cfg 𝔸 S W Fml Y).setThr s u r).putTok s o).part L)
      (((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ :
        Cfg 𝔸 S W Fml Y).setThr s u r).putTok s o).slots w)
    (hp : Join r (optTok W s o) p) : Join L p w :=
  proof_resume_start_prod h hp

/-- **A lazy `cont` from a state with no thread of the rest forces the part shown to be the part of
the environment under the rest layer.**  The move of the rest layer (`LzThr`) builds the product of the
new pool of the rest over `E.part q`; the move of the pool joins the part of the result to the part
`g` shown before; by cancellation `g = E.part q`.  So at a state of `FwdAt` at the first disjunct of
`phase` whose part shown is not the part of the liberal environment, the real `cont` has no lazy
counterpart. -/
theorem cont_start_part {E₁ : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E₁.Q] {G : Finset 𝔸}
    {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {g : Part 𝔸 W Fml} {q : E₁.Q} {sn B N : Finset 𝔸} {s : 𝔸} {z : Z} {r : Part 𝔸 W Fml}
    {tk : Option Fml} {x₁ : LzSt 𝔸 S W Fml Y E₁.Q} {σ σ' : Cfg 𝔸 S W Fml Z}
    (hm : LzThr M sem E₁ G Rs (LzSt.start S Y g q sn) B N (.cont s z r tk) x₁)
    (hmv : Move sem σ g (.cont s z r tk) σ' x₁.shown) : g = E₁.part q :=
  proof_cont_start_part hm hmv

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The permutation of a list of bindings with one more binding first. -/
theorem bdPerm_cons (b : 𝔸 × 𝔸) (L : List (𝔸 × 𝔸)) :
    bdPerm (b :: L) = FinPerm.swap b.1 b.2 * bdPerm L :=
  proof_bdPerm_cons b L

omit [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **Fresh stand-ins for a finite set of names**: a list of pairs `(w, a)`, one for each name `a` of
`A`, with `w` new for `X` and for `A`, all distinct; its permutation sends each `a` to its `w`, and is
an involution. -/
theorem exists_fresh_pairs (A X : Finset 𝔸) :
    ∃ L : List (𝔸 × 𝔸), (L.map Prod.snd).toFinset = A ∧ (L.map Prod.snd).Nodup ∧
      Disjoint (L.map Prod.fst).toFinset (X ∪ A) ∧ (L.map Prod.fst).Nodup ∧
      (∀ b ∈ L, bdPerm L b.2 = b.1) ∧ bdPerm L * bdPerm L = 1 :=
  proof_exists_fresh_pairs A X

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {Zr : Type u} [Nominal 𝔸 Zr]

/-- The part at a slot of a pool with a thread set and a run token put does not depend on the tree. -/
theorem part_setThr_putTok {X : Type u} (σ : Cfg 𝔸 S W Fml X) (t : 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p g : Part 𝔸 W Fml) (o : Option Fml) :
    ((σ.setThr t c p).putTok t o).part g = ((σ.setThr t c' p).putTok t o).part g :=
  proof_part_setThr_putTok σ t c c' p g o

/-- Nor do its slots. -/
theorem slots_setThr_putTok {X : Type u} (σ : Cfg 𝔸 S W Fml X) (t : 𝔸)
    (c c' : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml) :
    ((σ.setThr t c p).putTok t o).slots = ((σ.setThr t c' p).putTok t o).slots :=
  proof_slots_setThr_putTok σ t c c' p o

/-- A result taken from both pools of the round keeps `RoundPool`. -/
theorem RoundPool.drop {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σr σ) (t : 𝔸) :
    RoundPool τz ((σr.dropOut t).dropTok t) ((σ.dropOut t).dropTok t) :=
  RoundPool.proof_drop h t

/-- The two pools of the round have the same part at a slot of no table and no environment. -/
theorem RoundPool.part_eq {τz : Zr → Z} {σr : Cfg 𝔸 S W Fml Zr} {σ : Cfg 𝔸 S W Fml Z}
    (h : RoundPool τz σr σ) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : slotTblEnv i = false) :
    σr.part g i = σ.part g' i :=
  RoundPool.proof_part_eq h g g' hi

/-- Taking a result keeps the slots of the table and of the environment. -/
theorem filter_slots_drop {X : Type u} (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    ((σ.dropOut t).dropTok t).slots.filter (fun i => slotTblEnv i) =
      σ.slots.filter (fun i => slotTblEnv i) :=
  proof_filter_slots_drop σ t

/-- And the parts there, at the same part of the environment. -/
theorem part_drop_tbl {X : Type u} (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) (g : Part 𝔸 W Fml) {i : Slot 𝔸}
    (hi : slotTblEnv i = true) : ((σ.dropOut t).dropTok t).part g i = σ.part g i :=
  proof_part_drop_tbl σ t g hi

/-- The part shown with no entry of the own table and no entry made is the product. -/
theorem LzSt.shown_of_empty {Q : Type u} {x : LzSt 𝔸 S W Fml Y Q} (hl : x.pool.lk = FMap.empty)
    (hp : x.priv = ∅) : x.shown = x.prod :=
  LzSt.proof_shown_of_empty hl hp

/-- A support of a state supports the state with no stand-in of the liberal environment. -/
theorem LzSt.supports_noFree {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y Q)} (h : Supports (↑s : Set 𝔸) x) :
    Supports (↑s : Set 𝔸) (LzSt.noFree x) :=
  LzSt.proof_supports_noFree h

/-- A join of two elements with a support has it. -/
theorem supports_of_join {s : Set 𝔸} {a b c : Part 𝔸 W Fml} (h : Join a b c) (ha : Supports s a)
    (hb : Supports s b) : Supports s c :=
  proof_supports_of_join h ha hb

/-- An option with a support. -/
theorem supports_opt_of_val {β : Type u} [MulAction (FinPerm 𝔸) β] {s : Finset 𝔸} {m : FMap 𝔸 β}
    {a : 𝔸} (h : Supports (↑s : Set 𝔸) m) : Supports (↑s : Set 𝔸) (m.val a) :=
  proof_supports_opt_of_val h

end

end SSA.V4e6bef02.SC.Pool
