module

public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Replace

/-! Induction on the pool ranks, then on the prefix up to a failed observation.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary.Proofs

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable {cl : Prop} {D U : Finset A} {σ τ : Cfg A S W F X} {i : A}
  {p g : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X} {rk : A → Ordinal.{u}}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) f, ∀ p ∈ sem f, π • p ∈ sem (π • f))
variable {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {v w : Finset A × Cfg A S W F X × E.Q}

structure Covered (M : Machine A S W) (sem : F → Set (Part A W F)) (lvl : F → ℕ)
    (cl : Prop) (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q]
    (v : Finset A × Cfg A S W F X × E.Q) (rk : A → Ordinal.{u}) : Prop where
  known : Known E v.1 v.2.1 v.2.2
  fit : Fits sem v.2.1 (E.part v.2.2)
  ranks : Ranked M sem lvl cl v.1 v.2.1 rk
  owners : cl → Owners v.2.1

private def Exposed (M : Machine A S W) (sem : F → Set (Part A W F)) (lvl : F → ℕ)
    (cl : Prop) (D : Finset A) (σ : Cfg A S W F X) (rk : A → Ordinal.{u}) :=
  ∀ i c p, σ.pool.val i = some (c, p) → Ready M sem lvl cl D (σ.tok.val i) (rk i) c p

include hw in
private theorem advance (cv : Covered M sem lvl cl E v rk)
    (all : Exposed M sem lvl cl v.1 v.2.1 rk) (s : (sys M sem E).step v w) :
    ∃ r, Covered M sem lvl cl E w r ∧
      Relation.CutExpand (· < ·) (w.2.1.pool.dom.val.map r) (v.2.1.pool.dom.val.map rk) := by
  have know := Known.step hw cv.known s
  cases s with
  | mk fit edge hd =>
    obtain ⟨⟨c, p⟩, hit⟩ := FMap.mem_dom_iff.mp edge.mem_pool
    obtain ⟨⟨r, ranks, lt⟩, own⟩ := takeStep cv.ranks cv.owners edge hit (all _ _ _ hit) fit
      (hd.mono_right Finset.subset_union_left)
    exact ⟨r, ⟨know, edge.fits cv.fit, ranks.mono Finset.subset_union_left, own⟩, lt⟩

private theorem observe {b : Bool} (cv : Covered M sem lvl cl E v rk) (no : ¬ cl)
    (s : (sys M sem E).move v b w) : Covered M sem lvl cl E w rk ∧ w.2.1.pool = v.2.1.pool := by
  have know := Known.move cv.known s
  cases s with
  | mk fit _ mv fit' _ =>
    refine ⟨⟨know, fit', ?_, fun h => (no h).elim⟩, mv.pool_eq⟩
    intro i c p ht
    rw [mv.pool_eq] at ht
    rw [mv.tok_of fit.out (FMap.mem_dom_of_eq_some ht)]
    exact (cv.ranks _ _ _ ht).mono (Finset.subset_union_left.trans Finset.subset_union_left)

private def Failure (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Pool.Env A W F X) (cl : Prop) (v : Finset A × Cfg A S W F X × E.Q) :=
  (sys M sem E).Div v ∨ (cl ∧ v.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem bad_iff : Bad M sem E cl v.1 v.2.1 v.2.2 ↔
    ∃ w, (sys M sem E).Reach v w ∧ Failure M sem E cl w := by
  constructor
  · rintro ⟨q, ⟨D, σ, path, div⟩ | ⟨yes, D, σ, path, err⟩⟩
    · exact ⟨_, path, .inl div⟩
    exact ⟨_, path, .inr ⟨yes, err⟩⟩
  rintro ⟨⟨D, σ, q⟩, path, div | ⟨yes, err⟩⟩
  · exact ⟨q, .inl ⟨D, σ, path, div⟩⟩
  exact ⟨q, .inr ⟨yes, D, σ, path, err⟩⟩

include hw hp he hi hs

/-- At fixed multiset only observer moves need induction on the path.
If a prefix must be replaced, transfer the entire remaining failure. -/
theorem exclude (nb : cl → ∀ a w, M.step a w ≠ some ∅)
    (frame : cl → ∀ q, NoHeld (E.part q)) (still : cl → ∀ u b w, ¬ (sys M sem E).move u b w)
    (cv : Covered M sem lvl cl E v rk) : ¬ Bad M sem E cl v.1 v.2.1 v.2.2 := by
  have wf : WellFounded (Relation.CutExpand (fun a b : Ordinal.{u} => a < b)) :=
    WellFounded.cutExpand (hr := wellFounded_lt)
  generalize eq : v.2.1.pool.dom.val.map rk = μ
  induction μ using wf.induction generalizing v rk with
  | h μ ih =>
    have expose {v : Finset A × Cfg A S W F X × E.Q} (cv : Covered M sem lvl cl E v rk)
        (eq : v.2.1.pool.dom.val.map rk = μ) (bad : Bad M sem E cl v.1 v.2.1 v.2.2) :
        Exposed M sem lvl cl v.1 v.2.1 rk := by
      intro i c p ht
      by_contra no
      obtain ⟨V, τ, kn, fit, ⟨r, ranks, lt⟩, own, fail⟩ :=
        replace hw hp he hi hs cv.known cv.fit cv.ranks cv.owners ht no bad
      rw [eq] at lt
      exact ih _ lt (v := (V, τ, v.2.2)) ⟨kn, fit, ranks, own⟩ rfl fail
    intro bad
    obtain ⟨w, path, err⟩ := bad_iff.mp bad
    clear bad
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have all := expose cv eq (bad_iff.mpr ⟨_, .refl _, err⟩)
      rcases err with div | ⟨on, live, dead⟩
      · rcases div.unfold with ⟨i, p, ht⟩ | ⟨_, step, more⟩
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, head⟩ := all i _ _ ht
          exact head.bot rfl trivial
        obtain ⟨r, next, lt⟩ := advance hw cv all step
        rw [eq] at lt
        exact ih _ lt next rfl (bad_iff.mpr ⟨_, .refl _, .inl more⟩)
      have ok := (sound hw hp he hi hs cv.known cv.fit cv.ranks.valid).here
      have yes : cl = True := propext ⟨fun _ => trivial, fun _ => on⟩
      rw [yes] at all
      exact live (dead_empty (nb on) (cv.owners on) (frame on _) ok all dead)
    | head edge tail inner =>
      rcases edge with step | ⟨b, mv⟩
      · have all := expose cv eq (bad_iff.mpr ⟨_, .head (.inl step) tail, err⟩)
        obtain ⟨r, next, lt⟩ := advance hw cv all step
        rw [eq] at lt
        exact ih _ lt next rfl (bad_iff.mpr ⟨_, tail, err⟩)
      obtain ⟨next, same⟩ := observe cv (fun yes => still yes _ _ _ mv) mv
      exact inner next (by rw [same, eq])

end SSA.TotalRuns.Hereditary.Proofs
