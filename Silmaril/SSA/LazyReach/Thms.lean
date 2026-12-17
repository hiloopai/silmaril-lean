module

public import Silmaril.SSA.LazyReach.Defs
import Silmaril.Proofs.SSA.LazyReach.Finite

/-! Finite backward simulation for Neel Krishnaswami’s SC lazy observer.
An independent proof for finite paths with endpoint token agreement. See the `back_reach` proposal in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 at 710257e12e8dac0ef061768bb347ce4983dafd56.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/lazy-reach.md`. -/

public section

universe u

namespace SSA.Pool.LazyReach

open Nom
open SSA.SC.Pool (LibSt)
open SSA.V710257e1.SC.Pool
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y} {F : E.Q → Prop}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {bs : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
variable {u v : State S (Env.lazyOf M sem E G Rs F)} {t : State S (SC.Pool.Env.liberal M sem E F)}

section

variable {O : SSA.Pool.Env 𝔸 W Fml Z} {a b : State S O}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- Forget the safety and outbox conditions on the chosen finite path. -/
theorem Path.reach (p : Path M sem O a b) : (sys M sem O).Reach a b :=
  Proofs.Path.reach p

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- Even a path of length zero ends with an empty source outbox. -/
theorem Path.out (p : Path M sem O a b) : b.2.1.out = FMap.empty :=
  Proofs.Path.out p

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
/-- Restrict reachable-state hypotheses to a finite path witnessing `hr`. -/
theorem Path.of_reach (hr : (sys M sem O).Reach a b)
    (out : ∀ w, (sys M sem O).Reach a w → w.2.1.out = FMap.empty)
    (safe : ∀ w, (sys M sem O).Reach a w → SafeActs M w.2.1) :
    Path M sem O a b :=
  Proofs.Path.of_reach hr out safe

end

/-- Matching displayed tokens at the end imply a match at every predecessor.
This uses no safety, outbox or simulation hypothesis. -/
theorem shown_of_reach (hr : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v)
    (shown : ShownAt M sem E G Rs F v.2.2) :
    ShownAt M sem E G Rs F u.2.2 :=
  Proofs.shown_of_reach hr shown

/-- One final ghost works for every list admissible at the endpoint. Each such
list is admissible initially, and every related target can reach a related endpoint. -/
theorem simulate (H : BackHyp M sem E fz own G) (path : Path M sem (Env.lazyOf M sem E G Rs F) u v)
    (kn : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2) (inv : BackInvAt M sem E own G Rs F (u, gh))
    (shown : ShownAt M sem E G Rs F v.2.2) :
    ∃ gh', BackInvAt M sem E own G Rs F (v, gh') ∧
      ∀ bs, PrAt bs (lzOf v.2.2) → PrAt bs (lzOf u.2.2) ∧
        ∀ t, Related M sem E G Rs F fz bs gh u t →
          ∃ t', (sys M sem (SC.Pool.Env.liberal M sem E F)).Reach t t' ∧
            Related M sem E G Rs F fz bs gh' v t' :=
  Proofs.simulate H path kn inv shown

/-- The liberal observer’s inner pool retains the very same bottom thread ID and part. -/
theorem bot_slot {a : 𝔸} {p : Part 𝔸 W Fml} (inv : BackInvAt M sem E own G Rs F (v, gh))
    (rel : Related M sem E G Rs F fz bs gh v t)
    (hp : v.2.1.pool.val a = some (⊥, p)) :
    t.2.2.pool.pool.val a = some (⊥, p) :=
  Proofs.bot_slot inv rel hp

/-- Transfer bottom to the liberal observer’s inner pool. -/
theorem inner_bot (inv : BackInvAt M sem E own G Rs F (v, gh))
    (rel : Related M sem E G Rs F fz bs gh v t) (bot : v.2.1.AtBot) :
    t.2.2.pool.AtBot :=
  Proofs.inner_bot inv rel bot

/-- Use the bindings already made at the endpoint as the prediction. From
every related initial target, reach bottom in the inner liberal pool. -/
theorem back_reach (H : BackHyp M sem E fz own G) (path : Path M sem (Env.lazyOf M sem E G Rs F) u v)
    (kn : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2) (inv : BackInvAt M sem E own G Rs F (u, gh))
    (shown : ShownAt M sem E G Rs F v.2.2) (bot : v.2.1.AtBot) :
    let bs := (lzOf v.2.2).bound
    PrAt bs (lzOf u.2.2) ∧ ∀ t, Related M sem E G Rs F fz bs gh u t →
      ∃ gh' t', (sys M sem (SC.Pool.Env.liberal M sem E F)).Reach t t' ∧
        Related M sem E G Rs F fz bs gh' v t' ∧ t'.2.2.pool.AtBot :=
  Proofs.back_reach H path kn inv shown bot

/-- Construct a known initial target at the endpoint list, with the exact free set,
and reach a related state with a bottom thread in its liberal observer.
The marking must respect permutations fixing `G` but need never hold. -/
theorem back_reach_start (H : BackHyp M sem E fz own G)
    (eqv : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (start : BackStart M sem E own G Rs F D σ x)
    (path : Path M sem (Env.lazyOf M sem E G Rs F) (D, σ, Sum.inl x) v)
    (shown : ShownAt M sem E G Rs F v.2.2) (bot : v.2.1.AtBot) :
    let bs := (lzOf v.2.2).bound
    let d := D ∪ (bs.map Prod.snd).toFinset
    PrAt bs x ∧ ∃ τ o,
      LzBackT M sem E F fz bs ⟨∅⟩ D σ x.shown x d τ o ∧
      Known (SC.Pool.Env.liberal M sem E F) d τ o ∧
      o.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧
      ∃ gh' t', (sys M sem (SC.Pool.Env.liberal M sem E F)).Reach (d, τ, o) t' ∧
        Related M sem E G Rs F fz bs gh' v t' ∧ t'.2.2.pool.AtBot :=
  Proofs.back_reach_start H eqv start path shown bot

end SSA.Pool.LazyReach
