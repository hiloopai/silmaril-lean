module

public import Silmaril.SSA.LazyReach.Defs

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

namespace Proofs

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y} {F : E.Q → Prop}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {bs : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
variable {u v : State S (Env.lazyOf M sem E G Rs F)} {t : State S (SC.Pool.Env.liberal M sem E F)}

section

variable {O : SSA.Pool.Env 𝔸 W Fml Z} {a b : State S O}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem Path.reach (p : Path M sem O a b) : (sys M sem O).Reach a b := by
  obtain ⟨_, steps⟩ := p
  induction steps with
  | refl => exact .refl _
  | tail _ tr ih => exact .tail ih tr.1

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem Path.out (p : Path M sem O a b) : b.2.1.out = FMap.empty := by
  obtain ⟨out, steps⟩ := p
  cases steps with
  | refl => exact out
  | tail _ tr => exact tr.2.2

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem Path.of_reach (hr : (sys M sem O).Reach a b)
    (out : ∀ w, (sys M sem O).Reach a w → w.2.1.out = FMap.empty)
    (safe : ∀ w, (sys M sem O).Reach a w → SafeActs M w.2.1) :
    Path M sem O a b := by
  refine ⟨out a (.refl _), ?_⟩
  induction hr with
  | refl => exact .refl
  | tail h tr ih => exact .tail ih ⟨tr, safe _ h, out _ (.tail h tr)⟩

end

private theorem shown_prev (tr : (sys M sem (Env.lazyOf M sem E G Rs F)).tr u v)
    (shown : ShownAt M sem E G Rs F v.2.2) :
    ShownAt M sem E G Rs F u.2.2 := by
  rcases tr with step | ⟨_, mv⟩
  · cases step
    exact shown
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨d, τ, q'⟩ := v
  rcases q with z | ⟨z, g⟩
  · rfl
  cases mv with
  | mk _ obs pool _ _ =>
    rcases q' with z' | pair
    · obtain ⟨rfl, _, _, rfl, _⟩ := obs
      cases pool with
      | quiet tokens => exact tokens.symm
    · exact obs.elim

theorem shown_of_reach (hr : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v)
    (shown : ShownAt M sem E G Rs F v.2.2) :
    ShownAt M sem E G Rs F u.2.2 := by
  induction hr with
  | refl => exact shown
  | tail _ tr ih => exact ih (shown_prev tr shown)

private theorem lift_tr (tr : (sys M sem (Env.lazyOf M sem E G Rs F)).tr u v) (gh : BkGh 𝔸) :
    ∃ gh', (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (u, gh) (v, gh') := by
  rcases tr with step | ⟨b, mv⟩
  · cases step with
    | mk fit st fresh => exact ⟨_, .inl (.mk fit st fresh)⟩
  · exact ⟨gh, .inr ⟨b, mv, rfl⟩⟩

private theorem match_tr (H : BackHyp M sem E fz own G) {gh' : BkGh 𝔸}
    (tr : (bkSys M sem (Env.lazyOf M sem E G Rs F)).tr (u, gh) (v, gh'))
    (kn : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2) (safe : SafeActs M u.2.1)
    (out : u.2.1.out = FMap.empty) (out' : v.2.1.out = FMap.empty)
    (sh : ShownAt M sem E G Rs F u.2.2) (sh' : ShownAt M sem E G Rs F v.2.2)
    (inv : BackInvAt M sem E own G Rs F (u, gh)) (inv' : BackInvAt M sem E own G Rs F (v, gh'))
    (pr : PrAt bs (lzOf v.2.2)) (rel : Related M sem E G Rs F fz bs gh u t) :
    ∃ t', (sys M sem (SC.Pool.Env.liberal M sem E F)).Reach t t' ∧
      Related M sem E G Rs F fz bs gh' v t' := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨d, τ, y⟩ := t
  rcases tr with st | ⟨b, mv, eq⟩
  · obtain ⟨d', τ', y', h, move⟩ :=
      backStepOk H D σ q gh (v, gh') d τ y rel inv kn sh st safe out out' pr inv'
    exact ⟨(d', τ', y'), Sys.Reach.move (move false fun h => (Bool.false_ne_true h).elim), h⟩
  · change gh' = gh at eq
    subst gh'
    obtain ⟨d', τ', y', h, next⟩ :=
      backMoveOk H D σ q gh b v d τ y rel inv kn mv out out' pr inv' sh'
    refine ⟨(d', τ', y'), ?_, h⟩
    rcases next with ⟨_, eq⟩ | ⟨step, _⟩ | move
    · cases eq
      exact .refl _
    · exact Sys.Reach.step step
    · exact Sys.Reach.move move

theorem simulate (H : BackHyp M sem E fz own G) (path : Path M sem (Env.lazyOf M sem E G Rs F) u v)
    (kn : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2) (inv : BackInvAt M sem E own G Rs F (u, gh))
    (shown : ShownAt M sem E G Rs F v.2.2) :
    ∃ gh', BackInvAt M sem E own G Rs F (v, gh') ∧
      ∀ bs, PrAt bs (lzOf v.2.2) → PrAt bs (lzOf u.2.2) ∧
        ∀ t, Related M sem E G Rs F fz bs gh u t →
          ∃ t', (sys M sem (SC.Pool.Env.liberal M sem E F)).Reach t t' ∧
            Related M sem E G Rs F fz bs gh' v t' := by
  obtain ⟨out, path⟩ := path
  induction path with
  | refl => exact ⟨gh, inv, fun _ p => ⟨p, fun t r => ⟨t, .refl _, r⟩⟩⟩
  | @tail a b prev last ih =>
    obtain ⟨tr, safe, outB⟩ := last
    -- Recover the earlier display before propagating the source invariant.
    have sh := shown_prev tr shown
    obtain ⟨ga, ia, earlier⟩ := ih sh
    have prefixPath : Path M sem (Env.lazyOf M sem E G Rs F) u a := ⟨out, prev⟩
    have outA := Path.out prefixPath
    have ka := Known.reach H.w1 (Path.reach prefixPath) kn
    obtain ⟨gb, lifted⟩ := lift_tr tr ga
    have ib := backInvOk H (a, ga) (b, gb) lifted ka sh shown safe outA outB ia
    refine ⟨gb, ib, fun bs pb => ?_⟩
    -- Transport the same prediction back, then replay the prefix for this list.
    have pa : PrAt bs (lzOf a.2.2) := by
      rcases bk_tr_cases lifted outA with eq | ⟨_, _, _, _, mv, noCont⟩
      · exact eq ▸ pb
      · exact PrAt.of_move mv noCont ia.bdWait pb
    obtain ⟨pu, sim⟩ := earlier bs pa
    refine ⟨pu, fun t ht => ?_⟩
    obtain ⟨mid, r, hm⟩ := sim t ht
    obtain ⟨fin, r', hf⟩ := match_tr H lifted ka safe outA outB sh shown ia ib pb hm
    exact ⟨fin, r.trans r', hf⟩

theorem bot_slot {a : 𝔸} {p : Part 𝔸 W Fml} (inv : BackInvAt M sem E own G Rs F (v, gh))
    (rel : Related M sem E G Rs F fz bs gh v t)
    (hp : v.2.1.pool.val a = some (⊥, p)) :
    t.2.2.pool.pool.val a = some (⊥, p) := by
  obtain ⟨_, _, _, _, _, lib, _⟩ := rel
  have absent := FMap.val_eq_none (Finset.disjoint_right.mp inv.libThr (FMap.mem_dom_of_eq_some hp))
  rw [lib.pool, absent, hp]
  simp [Tree.bot_bind]

theorem inner_bot (inv : BackInvAt M sem E own G Rs F (v, gh))
    (rel : Related M sem E G Rs F fz bs gh v t) (bot : v.2.1.AtBot) :
    t.2.2.pool.AtBot := by
  obtain ⟨a, p, hp⟩ := bot
  exact ⟨a, p, bot_slot inv rel hp⟩

theorem back_reach (H : BackHyp M sem E fz own G) (path : Path M sem (Env.lazyOf M sem E G Rs F) u v)
    (kn : Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2) (inv : BackInvAt M sem E own G Rs F (u, gh))
    (shown : ShownAt M sem E G Rs F v.2.2) (bot : v.2.1.AtBot) :
    let bs := (lzOf v.2.2).bound
    PrAt bs (lzOf u.2.2) ∧ ∀ t, Related M sem E G Rs F fz bs gh u t →
      ∃ gh' t', (sys M sem (SC.Pool.Env.liberal M sem E F)).Reach t t' ∧
        Related M sem E G Rs F fz bs gh' v t' ∧ t'.2.2.pool.AtBot := by
  obtain ⟨g, iv, sim⟩ := simulate H path kn inv shown
  have pr : PrAt (lzOf v.2.2).bound (lzOf v.2.2) := by
    refine ⟨[], rfl, ?_, ?_, ?_, ?_, iv.bdWait⟩ <;> simp
  obtain ⟨p, target⟩ := sim _ pr
  refine ⟨p, fun t h => ?_⟩
  obtain ⟨w, run, rel⟩ := target t h
  exact ⟨g, w, run, rel, inner_bot iv rel bot⟩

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
        Related M sem E G Rs F fz bs gh' v t' ∧ t'.2.2.pool.AtBot := by
  obtain ⟨pr, run⟩ := back_reach H path start.known (BackStart.inv H start) shown bot
  obtain ⟨τ, o, rel, kn, free⟩ := start.target H eqv path.1 pr
  exact ⟨pr, τ, o, rel, kn, free, run (_, τ, o) rel⟩

end Proofs

end SSA.Pool.LazyReach
