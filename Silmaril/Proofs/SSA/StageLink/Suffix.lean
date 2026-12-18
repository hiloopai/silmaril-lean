module

public import Silmaril.SSA.StageLink.Target.Thms

/-! Independent proofs for Neel Krishnaswami's stage proposal. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

variable {G D : Finset 𝔸} {J₀ : Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {z' : Y ⊕ A'} {p : Part 𝔸 W Fml}

open SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {g : Part 𝔸 W Fml} {sn B N : Finset 𝔸} {t : 𝔸} {tk : Option Fml}

namespace Proofs

theorem inf_union (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} (known : Known E D σ q) (j : Finset 𝔸)
    (h : Infs M sem E D σ q) : Infs M sem E (D ∪ j) σ q := by
  have rel : MoreRel E D j (D, σ, q) (D ∪ j, σ, q) := by
    refine ⟨subset_rfl, known, 1, fun _ _ => rfl, ?_⟩
    simp only [one_smul, FinPerm.map_eq_of_fixes (π := 1) (fun _ _ => rfl)]
  exact (more_sim hW hE hsem known.env j).inf rel h

theorem link_inf (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) {fz : Y ⊕ A' → Y} {own : W → Finset 𝔸}
    (back : BackHyp M sem E fz own G) {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')}
    {o : LibSt 𝔸 S W Fml Y E.Q} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {whole : Part 𝔸 W Fml}
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (apart : Disjoint σ.pool.dom o.pool.out.dom) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ) (LzSt.start S Y g o sn) B N (.cont t z' p tk) x)
    (mv : Move sem σ g (.cont t z' p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (new : Disjoint B (D ∪ supp (𝔸 := 𝔸) whole.1)) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let L := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    let E₁ := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    Infs M sem L D₁ σ' (.inl x) →
    (∀ v, (sys M sem L).Reach (D₁, σ', .inl x) v → v.2.1.out = FMap.empty ∧ SafeActs M v.2.1) →
    ∃ (bs : List (𝔸 × 𝔸)) (o' : LibSt 𝔸 S W Fml Y E.Q),
      let U := (bs.map Prod.snd).toFinset
      let K := D₁ ∪ U
      let target := (bdPerm bs • x.pool).withTbl σ'.toTbl
      PrAt bs x ∧ LzBackT M sem E (fun _ => False) fz bs ⟨∅⟩ D₁ σ' (LzSt.shown x) x K target o' ∧
      Known E₁ K target o' ∧ Infs M sem E₁ K target o' ∧ LibOk E G o' ∧
      o'.free = x.env.free ∪ (U \ D₁) ∧
      (∃ s : Finset 𝔸, s ⊆ D ∧ Disjoint s o'.free ∧ Supports (↑s : Set 𝔸) σ'.toTbl ∧
        (MvLbl.cont t z' p tk : MvLbl 𝔸 W Fml (Y ⊕ A')).names ⊆ s) ∧
      ∀ av : Finset 𝔸, ∃ (z : Y ⊕ A) (j : Finset 𝔸),
        Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) z \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) z ∧
        (z, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ z = z' ∧
        target = Cfg.one σ'.toTbl t (Tree.go c z) p tk ∧ Start E₁ (K ∪ j) σ'.toTbl t p tk o' ∧
        Infs M sem E₁ (K ∪ j) (Cfg.one σ'.toTbl t (Tree.go c z) p tk) o' := by
  intro D₁ L E₁ inf valid
  have hG := pre.seen.2.1.trans pre.seen.1
  have hD : D ⊆ D₁ := Finset.subset_union_left.trans Finset.subset_union_left
  have known : Known L D₁ σ' (Sum.inl x) := by
    have label := mv.given_subset pre.known.pool
    have hst := supports_lzOf (Q := LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) pre.known.state
    have named : E₁.Named G :=
      SSA.SC.Pool.Env.Named.liberal back.w1 back.pers back.equiv back.noInv back.semEq back.named
        (fun _ _ _ h => h)
    have hx := (LzThr.made back.w1 back.pers back.noInv named hG hst cont).1
    have sub : D ∪ B ⊆ D₁ :=
      (Finset.union_subset_union_right (LzThr.known back.w1 cont)).trans Finset.subset_union_left
    have bound := hx.mono (Finset.coe_subset.mpr (Finset.union_subset sub (label.trans hD)))
    exact ⟨pre.known.env.mono hD, (mv.supports pre.known.pool label).mono (Finset.coe_subset.mpr hD),
      fun π hπ => congrArg Sum.inl (bound π hπ)⟩
  have start := PreStart.backStart back pre fit cont mv fit' new known
  obtain ⟨bs, pr, all⟩ := back_inf back inf (fun v h => (valid v h).1)
    (fun v h => (valid v h).2) known (BackStart.inv back start)
  have postApart : Disjoint σ'.pool.dom x.env.pool.out.dom := by
    obtain ⟨-, _, _, _, he, _⟩ := LzThr.cont_start cont
    rw [mv.pool_eq, he]
    exact apart
  obtain ⟨o', rel, k, free, ok⟩ := BackStart.target_ok back (fun _ _ _ h => h) start
    (valid _ (Sys.Reach.refl _)).1 postApart pr
  have run := all _ _ o' rel
  have witnesses := link_target hc ht hJ pre cont mv (new.mono_right Finset.subset_union_left) pr whole
  refine ⟨bs, o', pr, rel, k, run, ok, free, ?_, ?_⟩
  · rw [free]
    exact (witnesses ∅).1
  intro av
  obtain ⟨z, j, hd, hj, hz, hm, he, pool⟩ := (witnesses av).2
  have more := inf_union back.w1 back.equiv back.semEq k j run
  rw [pool] at k more
  exact ⟨z, j, hd, hj, hz, hm, he, pool, k.start.mono Finset.subset_union_left, more⟩

end Proofs

end SSA.Pool.StageLink
