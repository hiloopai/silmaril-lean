module

public import Silmaril.SSA.LazyProphecy.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyProph.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBackRun.Thms
import Silmaril.Proofs.SSA.LazyProphecy.Sequence

/- Independent Silmaril proofs (2026-12-17) for Neel Krishnaswami's
   ssa-v2 §4.15 at 2a3fbcd13e38ad185ed8acbcb285670799c42afa and
   35c1ddb8d54016a819c931eaf954b576c48e3f1d, using his backward move lemmas.
   See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} {S : ActSig.{u}} {W Fml Y Z Q : Type u}

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {G : Finset 𝔸}
  {hid : E.Q → Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

variable {q : ℕ → (Env.lazy M sem E G hid Rs F).Q}

/-- For any sequence of lazy states that stutters or moves without resuming,
the waiting count plus the number of recorded pairs stays constant. The eventual
recorded list predicts the entire sequence. No pool or ghost is needed. -/
theorem PrAt.of_moves
    (moves : ∀ i, q (i + 1) = q i ∨ ∃ B N l acc, (Env.lazy M sem E G hid Rs F).move
      (q i) B N l acc (q (i + 1)) ∧ ∀ t z r o, l ≠ .cont t z r o)
    (h0 : (lzOf (q 0)).boundApart) :
    (∀ i, (lzOf (q i)).wait.card + (lzOf (q i)).bound.length =
      (lzOf (q 0)).wait.card + (lzOf (q 0)).bound.length) ∧
    ∃ bs : List (𝔸 × 𝔸), (∃ n, ∀ j, n ≤ j → (lzOf (q j)).bound = bs) ∧
      bs.length ≤ (lzOf (q 0)).wait.card + (lzOf (q 0)).bound.length ∧
      ∀ i, PrAt bs (lzOf (q i)) :=
  PrAt.proof_of_moves moves h0

/-- For the strengthened prophecy, separation at entry is necessary and sufficient. -/
theorem PrAt.exists_iff
    (moves : ∀ i, q (i + 1) = q i ∨ ∃ B N l acc, (Env.lazy M sem E G hid Rs F).move
      (q i) B N l acc (q (i + 1)) ∧ ∀ t z r o, l ≠ .cont t z r o) :
    (∃ bs, ∀ i, PrAt bs (lzOf (q i))) ↔ (lzOf (q 0)).boundApart :=
  PrAt.proof_exists_iff moves

end SSA.V35c1ddb8.SC.Pool

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} {S : ActSig.{u}} {W Fml Y Z Q : Type u}

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {G : Finset 𝔸}
  {hid : E.Q → Finset 𝔸} {F : E.Q → Prop}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

variable {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazy M sem E G hid Rs F).Q) × BkGh 𝔸}

/-- With no pending stand-ins a move cannot bind, even if it takes
a result and creates new stand-ins. In particular an empty list stays empty. -/
theorem Env.bound_eq_of_wait_empty {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    {a b : (Env.lazy M sem E G hid Rs F).Q}
    (h : (Env.lazy M sem E G hid Rs F).move a B N l acc b) (hw : (lzOf a).wait = ∅) :
    (lzOf b).bound = (lzOf a).bound :=
  Env.proof_bound_eq_of_wait_empty h hw

/-- Every transition sequence with empty pool outboxes and initially separate
waiting and recorded names has a final binding list. It predicts all future
bindings at every index, including middle states. No machine laws or marks
are required. -/
theorem PrAt.of_sequence
    (htr : ∀ i, (bkSys M sem (Env.lazy M sem E G hid Rs F)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (h0 : (lzOf (f 0).1.2.2).boundApart) :
    ∃ bs : List (𝔸 × 𝔸), (∃ n, ∀ j, n ≤ j → (lzOf (f j).1.2.2).bound = bs) ∧
      bs.length ≤ (lzOf (f 0).1.2.2).wait.card + (lzOf (f 0).1.2.2).bound.length ∧
      ∀ i, PrAt bs (lzOf (f i).1.2.2) :=
  PrAt.proof_of_sequence htr hout h0

variable {own : W → Finset 𝔸} {fz : Z → Y} {bs : List (𝔸 × 𝔸)}

open _root_.SSA.SC.Pool (LibSt)

/-- Use the stabilized list in Krishnaswami's backward transfer. The two
transition obligations and the related initial target must use this list.
There is no per-state prophecy premise. -/
theorem back_inf_of_stable (hS : BackStepOk M sem E fz own G Rs bs)
    (hM : BackMoveOk M sem E fz own G Rs bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (ha : (lzOf (f 0).1.2.2).boundApart)
    (hbs : ∃ n, ∀ i, n ≤ i → (lzOf (f i).1.2.2).bound = bs)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBack M sem E fz own G bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  proof_back_inf_of_stable hS hM htr hmk hout hsafe ha hbs h0

end SSA.V2a3fbcd1.SC.Pool
