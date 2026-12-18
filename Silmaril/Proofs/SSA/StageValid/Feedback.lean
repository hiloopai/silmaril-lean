module

public import Silmaril.SSA.StageLink.Feedback.Thms
public import Silmaril.SSA.StageValid.Collection.Thms
public import Silmaril.SSA.StageValid.Entry.Thms

/-! Validity across feedback in Neel Krishnaswami's loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-valid.md`. -/

public section

universe u

namespace SSA.Pool.StageValid

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open StageLink (Rs Apart)
open SSA.V79f482db.SC.Pool (StageOk)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {G sd D sn B N : Finset 𝔸} {J₀ : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {g p whole : Part 𝔸 W Fml} {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')}
  {o : LibSt 𝔸 S W Fml Y E.Q} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {t root : 𝔸} {b : A'} {tk : Option Fml}

namespace Proofs

theorem feedback (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀) {fz : Y ⊕ A' → Y} {own : W → Finset 𝔸}
    (back : BackHyp M sem E fz own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (apart : Apart σ o) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ) (LzSt.start S Y g o sn) B N (.cont t (.inr b) p tk) x)
    (mv : Move sem σ g (.cont t (.inr b) p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let R := Rs G (Machine.namesPost J₀) c τ
    let L := Env.lazyOf M sem E G R (fun _ => False)
    let E₁ := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    ∀ {v₀}, Valid M sem L (fun K => sumPost Set.univ (J' K)) (fun _ => ∅) root v₀ →
    (sys M sem L).Reach v₀ (D, σ, .inl (LzSt.start S Y g o sn)) →
    Infs M sem L D₁ σ' (.inl x) →
    t = root ∧ (b, p) ∈ J' D ∧
    ∃ (K : Finset 𝔸) (q : LibSt 𝔸 S W Fml Y E.Q), D₁ ⊆ K ∧ LibOk E G q ∧
      ∀ av : Finset 𝔸, ∃ (a : A) (j : Finset 𝔸),
        let D' := K ∪ j
        let g' := E₁.part q
        let pub := Cfg.one σ'.toTbl t (c' b) p tk
        let orig := Cfg.one σ'.toTbl t (c a) p tk
        let mapped := Cfg.one σ'.toTbl t (Tree.bind (c a) (Tree.rmap τ)) p tk
        let y := LzSt.start S Y g' q D'
        Disjoint j (av ∪ K) ∧ Supports (↑D' : Set 𝔸) a ∧ τ a = b ∧ (a, p) ∈ Machine.namesPost J₀ D' ∧
        Infs M sem E₁ D' (Cfg.one σ'.toTbl t (Tree.dagger c a) p tk) q ∧
        PreStart M sem E G R (fun _ => False) D' pub g' q D' ∧
        Apart pub q ∧ StageOk M sem (Machine.namesPost J₀) sd G c c' τ D' orig g' q ∧
        SSA.Vf590ad4c.SC.Pool.FwdAt M sem E own G R (fun _ => False)
          (Sum.map id τ) (Tree.go c) 1 [] ⟨∅⟩ y (D', orig, (y.pool, g', q)) (D', mapped, .inl y) ∧
        Entries M sem E G R (fun _ => False) (Machine.namesPost J₀) J' c c' τ D' σ'.toTbl t a p tk q D' := by
  intro D₁ R L E₁ v₀ hv reached inf
  obtain ⟨id, post, _, safe⟩ := suffix (hv.reach reached) pre fit cont mv fresh
  obtain ⟨K, q, sub, ok, choices⟩ :=
    StageLink.feedback sdG H.hcs H.hτs (H.hcs'.mono (Finset.coe_subset.mpr sdG)) hJ back
      pre apart fit cont mv ⟨whole, cont_fits fit mv⟩
      (fresh.mono_right (Finset.union_subset subset_rfl (whole_subset pre fit))) inf safe
  refine ⟨id, post, K, q, sub, ok, fun av => ?_⟩
  obtain ⟨a, j, avoid, ha, image, mem, run, ready, sep, stage, fwd⟩ := choices av
  exact ⟨a, j, avoid, ha, image, mem, run, ready, sep, stage, fwd,
    entries H (sdG.trans stage.gD) ha mem (back.named.mono stage.gD)
      (fun _ _ _ h => h) ready.known.start stage.fit⟩

end Proofs
end SSA.Pool.StageValid
