module

import Silmaril.SSA.KrishnaswamiUnifForward.Thms
import Silmaril.SSA.LazyReach.Thms

/-! Independent clients of Neel Krishnaswami’s sixteenth pass. Compare the
finite theorem with the path-local proof. See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.Vc314fd3e.SC.Pool.Clients

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok)
open _root_.SSA.V710257e1.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

/-- Recover the author’s exact arbitrary-ghost statement by the independent proof. -/
theorem fromOnePath (H : BackHyp M sem E fz own G)
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hR : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u v) :
    ∀ gh₀ : BkGh 𝔸,
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → w.2.1.out = FMap.empty) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → SafeActs M w.2.1) →
    (∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach u w → ShownAt M sem E G Rs F w.2.2) →
    Known (Env.lazyOf M sem E G Rs F) u.1 u.2.1 u.2.2 →
    BackInvAt M sem E own G Rs F (u, gh₀) →
    PrAt bs (lzOf v.2.2) →
    PrAt bs (lzOf u.2.2) ∧
      ∀ (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml Y) (x' : LibSt 𝔸 S W Fml Y E.Q),
        LzBackT M sem E F fz bs gh₀ u.1 u.2.1 ((Env.lazyOf M sem E G Rs F).part u.2.2) (lzOf u.2.2)
          D' σ' x' →
        ∃ (gh : BkGh 𝔸) (D'' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
          (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach (D', σ', x') (D'', σ'', x'') ∧
          LzBackT M sem E F fz bs gh v.1 v.2.1 ((Env.lazyOf M sem E G Rs F).part v.2.2)
            (lzOf v.2.2) D'' σ'' x'' := by
  intro g out safe shown kn inv pr
  obtain ⟨gh, _, sim⟩ := LazyReach.simulate H (LazyReach.Path.of_reach hR out safe) kn inv (shown _ hR)
  obtain ⟨p, run⟩ := sim bs pr
  refine ⟨p, fun D' σ' x' h => ?_⟩
  obtain ⟨⟨d, τ, o⟩, steps, rel⟩ := run (D', σ', x') h
  exact ⟨gh, d, τ, o, steps, rel⟩

/-- Apply the author's finite theorem and construct the initial target at the supplied list. -/
theorem fromAuthor (H : BackHyp M sem E fz own G)
    (eqv : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    (start : BackStart M sem E own G Rs F D σ x)
    {v : LazyReach.State S (Env.lazyOf M sem E G Rs F)}
    (reach : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) v)
    (out : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) w →
      w.2.1.out = FMap.empty)
    (safe : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) w →
      SafeActs M w.2.1)
    (shown : ∀ w, (sys M sem (Env.lazyOf M sem E G Rs F)).Reach (D, σ, Sum.inl x) w →
      ShownAt M sem E G Rs F w.2.2)
    (pr : PrAt bs (lzOf v.2.2)) :
    ∃ t gh t', Known (SSA.SC.Pool.Env.liberal M sem E F) t.1 t.2.1 t.2.2 ∧
      LazyReach.Related M sem E G Rs F fz bs ⟨∅⟩ (D, σ, Sum.inl x) t ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E F)).Reach t t' ∧
      LazyReach.Related M sem E G Rs F fz bs gh v t' := by
  obtain ⟨p, sim⟩ := back_reach H reach out safe shown start.known (start.inv H) pr
  obtain ⟨τ, o, rel, known, _⟩ := start.target H eqv (out _ (.refl _)) p
  obtain ⟨g, d, τ', o', steps, endRel⟩ := sim _ τ o rel
  exact ⟨(_, τ, o), g, (d, τ', o'), known, rel, steps, endRel⟩

/-- A prefix move with a prefix-shaped endpoint supplies the heap guard
for the next step. No hypothesis about the original displayed heap is needed. -/
theorem moveThenStep (w1 : NomSepAlg.W1 𝔸 W) (fresh : M.NoInvent)
    (pers : ∀ a, M.PersAct a) (named : E.Named G)
    {D D' sn sn' : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml Z} {g g' : Part 𝔸 W Fml}
    {o o' : LibSt 𝔸 S W Fml Y E.Q} {b : Bool}
    {v : LazyReach.State S (Env.lazyOf M sem E G Rs F)}
    (pre : PreStart M sem E G Rs F D σ g o sn) (out : PreOut σ o)
    (mv : (sys M sem (Env.lazyOf M sem E G Rs F)).move (D, σ, Sum.inl (LzSt.start S Y g o sn))
      b (D', τ, Sum.inl (LzSt.start S Y g' o' sn')))
    (st : (sys M sem (Env.lazyOf M sem E G Rs F)).step (D', τ, Sum.inl (LzSt.start S Y g' o' sn')) v) :
    PreStart M sem E G Rs F v.1 v.2.1 g' o' sn' ∧ PreOut v.2.1 o' := by
  have hp := PreStart.move w1 fresh pers named pre mv rfl
  have guard := PreStart.free_of_part named hp (PreStart.move_part mv rfl)
  exact ⟨(PreStart.step_of_free w1 fresh hp guard st).2,
    PreOut.step hp (PreOut.move pre out mv rfl) st⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- Removing an output whose value the permutation changes is excluded
even if the tables are untouched. This uses the cut itself, without PE. -/
theorem cutRejectsCollection {L : SSA.Pool.Env 𝔸 W Fml Z} {π : FinPerm 𝔸}
    {v w : LazyReach.State S L × Finset 𝔸 × Finset 𝔸} {b : Bool}
    {t : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    (old : v.1.2.1.out.val t = some (z, p)) (gone : w.1.2.1.out.val t = none)
    (moves : π • z ≠ z) :
    ¬ (sdCut M sem L π).move v b w := by
  rintro ⟨_, _, _, fixed⟩
  exact moves (fixed t z p old gone).2.1

end
end SSA.Vc314fd3e.SC.Pool.Clients
