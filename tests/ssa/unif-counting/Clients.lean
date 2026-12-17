module

import Silmaril.SSA.KrishnaswamiLiberalJoin.Thms
import Silmaril.SSA.KrishnaswamiUnifCounting.Thms

/-! Independent clients of Neel Krishnaswami's SC marking and counting
theorems. See NOTICES/KrishnaswamiSSA. -/

namespace SSA.V710257e1.SC.Pool.Clients

universe u

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {bs : List (𝔸 × 𝔸)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- Recover both earlier obligations without reproving the thread cases. -/
theorem earlierObligations (H : BackHyp M sem E fz own G) :
    V6807f849.SC.Pool.BackStepOk M sem E fz own G Rs bs ∧
      V6807f849.SC.Pool.BackMoveOk M sem E fz own G Rs bs :=
  ⟨Comparison.step_at_false (backStepOk H), Comparison.move_at_false (backMoveOk H)⟩

/-- One matching state works for *both* markings of the liberal move. -/
theorem bothMarks (H : BackHyp M sem E fz own G) {q : (Env.lazyOf M sem E G Rs F).Q}
    {gh : BkGh 𝔸} {v : (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q) × BkGh 𝔸}
    {d : Finset 𝔸} {τ : Cfg 𝔸 S W Fml Y} {o : LibSt 𝔸 S W Fml Y E.Q}
    (rel : LzBackT M sem E F fz bs gh D σ ((Env.lazyOf M sem E G Rs F).part q) (lzOf q) d τ o)
    (hF : F (lzOf q).env.env)
    (inv : BackInvAt M sem E own G Rs F ((D, σ, q), gh))
    (known : Known (Env.lazyOf M sem E G Rs F) D σ q) (shown : ShownAt M sem E G Rs F q)
    (step : BkStep M sem (Env.lazyOf M sem E G Rs F) ((D, σ, q), gh) v)
    (safe : SafeActs M σ) (out : σ.out = FMap.empty) (out' : v.1.2.1.out = FMap.empty)
    (pr : PrAt bs (lzOf v.1.2.2)) (inv' : BackInvAt M sem E own G Rs F v) :
    ∃ d' τ' o',
      LzBackT M sem E F fz bs v.2 v.1.1 v.1.2.1 ((Env.lazyOf M sem E G Rs F).part v.1.2.2)
        (lzOf v.1.2.2) d' τ' o' ∧
      ∀ acc, (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).move (d, τ, o) acc (d', τ', o') := by
  obtain ⟨d', τ', o', rel', mv⟩ :=
    backStepOk H D σ q gh v d τ o rel inv known shown step safe out out' pr inv'
  exact ⟨d', τ', o', rel', fun acc => mv acc (fun _ => rel.env_eq.symm ▸ hF)⟩

/-- Combine the common list for a live run with the stronger target
construction. The observer part, free set and run belong to that same target. -/
theorem liveAtRenamedRest (H : BackHyp M sem E fz own G)
    (eqv : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (h : BackStart M sem E own G Rs F D σ x) (apart : Disjoint σ.pool.dom x.env.pool.out.dom)
    (marked : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      F (lzOf v.2.2).env.env)
    (inf : (V6807f849.Sys.live (sys M sem (Env.lazyOf M sem E G Rs F))).Inf (D, σ, Sum.inl x))
    (out : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      v.2.1.out = FMap.empty)
    (safe : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      SafeActs M v.2.1)
    (shown : ∀ v, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v →
      ShownAt M sem E G Rs F v.2.2) :
    ∃ bs o, PrAt bs x ∧ LibOk E G o ∧
      let d := D ∪ (bs.map Prod.snd).toFinset
      let τ := (bdPerm bs • x.pool).withTbl σ.toTbl
      LzBackT M sem E F fz bs ⟨∅⟩ D σ x.shown x d τ o ∧
        Known (SSA.SC.Pool.Env.liberal M sem E F) d τ o ∧
        o.free = x.env.free ∪ ((bs.map Prod.snd).toFinset \ D) ∧ o.env = x.env.env ∧ F o.env ∧
        (V6807f849.Sys.live (sys M sem (SSA.SC.Pool.Env.liberal M sem E F))).Inf (d, τ, o) := by
  obtain ⟨bs, pr, run⟩ := back_live H marked inf out safe shown h.known (BackStart.inv H h)
  obtain ⟨o, rel, kn, free, ok⟩ := h.target_ok H eqv (out _ (.refl _)) apart pr
  exact ⟨bs, o, pr, ok, rel, kn, free, rel.env_eq, rel.env_eq.symm ▸ marked _ (.refl _),
    run _ _ _ rel⟩

/-- A disagreement of displayed tokens cannot be repaired by waiting for
pool steps. The observer stays put and no later state admits an observer
move. This is a statement about an arbitrary starting state. -/
theorem noLaterMove
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (bad : ¬ ShownAt M sem E G Rs F u.2.2) (path : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    v.2.2 = u.2.2 ∧ ∀ b w, ¬ (sys M sem (Env.lazyOf M sem E G Rs F)).move v b w := by
  have shows : ∀ s b w, (sys M sem (Env.lazyOf M sem E G Rs F)).move s b w →
      ShownAt M sem E G Rs F s.2.2 := by
    rintro ⟨d, τ, q⟩ b ⟨d', τ', q'⟩ mv
    rcases q with z | ⟨z, g⟩
    · rfl
    cases mv with
    | mk _ obs pool _ _ =>
      rcases q' with z' | pair
      · obtain ⟨rfl, _, _, rfl, _⟩ := obs
        cases pool with
        | quiet tokens => exact tokens.symm
      · exact obs.elim
  have same : v.2.2 = u.2.2 := by
    induction path with
    | refl => rfl
    | @tail a c _ tr ih =>
      rcases tr with step | ⟨b, mv⟩
      · cases step
        exact ih
      · exact (bad (ih ▸ shows a b c mv)).elim
  exact ⟨same, fun b w mv => bad (same ▸ shows v b w mv)⟩

end SSA.V710257e1.SC.Pool.Clients
