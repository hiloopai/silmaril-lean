module

public import Silmaril.SSA.StageLink.Suffix.Thms
public import Silmaril.SSA.StageLink.Restart.Thms
public import Silmaril.SSA.StageLink.Entry.Thms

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
  {a' : A'} {p : Part 𝔸 W Fml}

open SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]

variable {g : Part 𝔸 W Fml} {sn B N : Finset 𝔸} {t : 𝔸} {tk : Option Fml}

open SSA.V79f482db.SC.Pool (StageOk)

namespace Proofs

theorem feedback {sd : Finset 𝔸} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    (sdG : sd ⊆ G) (hc : FunSupports (↑sd : Set 𝔸) c) (ht : FunSupports (↑sd : Set 𝔸) τ)
    (hc' : FunSupports (↑G : Set 𝔸) c')
    (hJ : Supports (↑G : Set 𝔸) J₀) {fz : Y ⊕ A' → Y} {own : W → Finset 𝔸}
    (back : BackHyp M sem E fz own G) {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')}
    {o : LibSt 𝔸 S W Fml Y E.Q} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {whole : Part 𝔸 W Fml}
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ) (LzSt.start S Y g o sn) B N (.cont t (.inr a') p tk) x)
    (mv : Move sem σ g (.cont t (.inr a') p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (new : Disjoint B (D ∪ supp (𝔸 := 𝔸) whole.1)) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let L := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    let E₁ := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    Infs M sem L D₁ σ' (.inl x) →
    (∀ v, (sys M sem L).Reach (D₁, σ', .inl x) v → v.2.1.out = FMap.empty ∧ SafeActs M v.2.1) →
    ∃ (K : Finset 𝔸) (q : LibSt 𝔸 S W Fml Y E.Q), D₁ ⊆ K ∧ LibOk E G q ∧
      ∀ av : Finset 𝔸, ∃ (a : A) (j : Finset 𝔸),
        let D' := K ∪ j
        let g' := E₁.part q
        let pub := Cfg.one σ'.toTbl t (c' a') p tk
        let orig := Cfg.one σ'.toTbl t (c a) p tk
        let mapped := Cfg.one σ'.toTbl t (Tree.bind (c a) (Tree.rmap τ)) p tk
        let y := LzSt.start S Y g' q D'
        Disjoint j (av ∪ K) ∧ Supports (↑D' : Set 𝔸) a ∧ τ a = a' ∧ (a, p) ∈ Machine.namesPost J₀ D' ∧
        Infs M sem E₁ D' (Cfg.one σ'.toTbl t (Tree.dagger c a) p tk) q ∧
        PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D' pub g' q D' ∧
        Apart pub q ∧ StageOk M sem (Machine.namesPost J₀) sd G c c' τ D' orig g' q ∧
        SSA.Vf590ad4c.SC.Pool.FwdAt M sem E own G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
          (Sum.map id τ) (Tree.go c) 1 [] ⟨∅⟩ y (D', orig, (y.pool, g', q)) (D', mapped, .inl y) := by
  intro D₁ L E₁ inf valid
  obtain ⟨bs, q, -, rel, known, -, ok, -, -, all⟩ :=
    link_inf (hc.mono (Finset.coe_subset.mpr sdG)) (ht.mono (Finset.coe_subset.mpr sdG))
      hJ back pre apart.preOut fit cont mv fit' new inf valid
  let K := D₁ ∪ (bs.map Prod.snd).toFinset
  have d1 : D ⊆ D₁ := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨K, q, Finset.subset_union_left, ok, fun av => ?_⟩
  obtain ⟨z, j, dis, -, hz, mem, eq, pool, st, run⟩ := all av
  cases z with
  | inl y => cases eq
  | inr a =>
    have ha : Supports (↑(K ∪ j) : Set 𝔸) a := fun π hπ => Sum.inr.inj (hz π hπ)
    have image : τ a = a' := Sum.inr.inj eq
    have sub : D ⊆ K ∪ j := (d1.trans Finset.subset_union_left).trans Finset.subset_union_left
    let next : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A') := Sum.elim (fun y => Tree.ret (.inl y)) c'
    have hn : FunSupports (↑G : Set 𝔸) next := by
      intro π hπ v
      cases v with
      | inl y => exact Tree.smul_ret π _
      | inr b => exact hc' π hπ b
    rw [pool] at rel known
    obtain ⟨entry, separated, fits⟩ :=
      restart back.named ok pre apart fit cont mv rel known d1 sub Finset.subset_union_left next hn
    have goNamed : (SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E (fun _ => False) (Tree.go c)).Named (K ∪ j) :=
      Env.Named.resume back.w1 back.pers back.equiv back.noInv back.semEq hc.resume
        (sdG.trans (pre.seen.2.1.trans (pre.seen.1.trans sub))) st.env (fun _ _ _ h => h)
    subst a'
    obtain ⟨stage, -, fwd⟩ := enter (c' := c') (J := Machine.namesPost J₀) own sdG hc ht ha mem
      goNamed entry fits
    exact ⟨a, j, dis, ha, rfl, mem, run, entry, separated, stage, fwd⟩

end Proofs
end SSA.Pool.StageLink
