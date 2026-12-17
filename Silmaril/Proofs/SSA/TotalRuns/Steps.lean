module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Rank.Thms
public import Silmaril.SSA.TotalRuns.Steps.Defs

/-! P2 uses Krishnaswami's multiset of ordinal ranks. A block ending
in an internal step strictly decreases it in the transitive closure. -/

public section

namespace SSA.TotalRuns.Proofs

universe u

variable {Y : Type*} {L : Sys Y} {f : ℕ → Y}

private theorem path_reach (h : ∀ i, L.tr (f i) (f (i + 1))) {i j : ℕ} (le : i ≤ j) :
    L.Reach (f i) (f j) := by
  induction j, le using Nat.le_induction with
  | base => exact .refl _
  | succ j _ ih => exact ih.tail (h j)

theorem eventually_moves (hf : FiniteSteps L (f 0)) (h : ∀ i, L.tr (f i) (f (i + 1))) :
    ∃ n, ∀ i ≥ n, ¬ L.step (f i) (f (i + 1)) := by
  by_contra! unbounded
  apply hf.2
  refine ⟨fun y => ∃ i, f i = y, ⟨0, rfl⟩, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨i, le, step⟩ := unbounded n
  exact ⟨f i, f (i + 1), path_reach h le, step, i + 1, rfl⟩

open Nom SepAlg Pool
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {sem : F → Set (Part A W F)} {lvl : F → ℕ} {E : Pool.Env A W F X}

private abbrev drop := Relation.CutExpand (fun a b : Ordinal.{u} => a < b)

variable {s t : Finset A × Cfg A S W F X × E.Q} {k : A → Ordinal.{u}}

private theorem descend (g : GoodTot M sem lvl s.1 s.2.1 k)
    (h : (Pool.sys M sem E).step s t) :
    ∃ k', GoodTot M sem lvl t.1 t.2.1 k' ∧
      drop (t.2.1.pool.dom.val.map k') (s.2.1.pool.dom.val.map k) := by
  cases h with
  | mk fit hs fresh =>
    obtain ⟨k', g', dec⟩ := g.step fit hs (fresh.mono_right Finset.subset_union_left)
    exact ⟨k', g'.mono Finset.subset_union_left, dec⟩

private theorem descent (g : GoodTot M sem lvl s.1 s.2.1 k)
    (h : (Pool.sys M sem E).Reach s t) :
    ∃ k', GoodTot M sem lvl t.1 t.2.1 k' ∧
      Relation.ReflTransGen drop (t.2.1.pool.dom.val.map k') (s.2.1.pool.dom.val.map k) := by
  induction h with
  | refl => exact ⟨k, g, .refl⟩
  | tail _ ht ih =>
    obtain ⟨k₁, g₁, dec⟩ := ih
    rcases ht with hs | ⟨_, hm⟩
    · obtain ⟨k₂, g₂, step⟩ := descend g₁ hs
      exact ⟨k₂, g₂, dec.head step⟩
    · cases hm with
      | mk _ _ mv _ _ =>
        refine ⟨k₁, (g₁.move mv).mono
          (Finset.subset_union_left.trans Finset.subset_union_left), ?_⟩
        cases mv <;> exact dec

theorem ranked (g : GoodTot M sem lvl s.1 s.2.1 k) :
    FiniteSteps (Pool.sys M sem E) s := by
  constructor
  · intro t ht bot
    obtain ⟨_, g'⟩ := GoodTot.reach ht g
    exact g'.not_div (.of_bot bot)
  · rintro ⟨I, hi, next⟩
    have wf : WellFounded drop.{u} := WellFounded.cutExpand (hr := wellFounded_lt)
    generalize eq : s.2.1.pool.dom.val.map k = μ
    induction μ using wf.transGen.induction generalizing s k with
    | _ μ ih =>
      obtain ⟨t, v, hr, hs, hv⟩ := next s hi
      obtain ⟨k₁, g₁, dec⟩ := descent g hr
      obtain ⟨k₂, g₂, last⟩ := descend g₁ hs
      subst μ
      exact ih _ (Relation.TransGen.head' last dec) g₂ hv rfl

theorem finiteSteps {Q : PostT A W F X} {Sp : PostP A W F} {D D' : Finset A}
    {c : Tree (thrSigF A F S).R X} {p : Part A W F} {m : WithTop ℕ} {O : Finset ℕ}
    (safe : M.SafeDTotRev True sem lvl Q Sp D c p m O) (sub : D ⊆ D')
    (T : Tbl A W F) (t : A) (o : Option F) (q : E.Q) :
    FiniteSteps (Pool.sys M sem E) (D', Cfg.one T t c p o, q) := by
  obtain ⟨α, hα⟩ := safe
  exact ranked (lvl := lvl) (GoodTot.one ⟨Q, Sp, D, m, O, sub, hα⟩ T t o)

end SSA.TotalRuns.Proofs
