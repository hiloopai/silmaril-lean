module

public import Silmaril.SSA.StageReader.Link.Thms
public import Silmaril.SSA.StageReader.Feedback.Defs

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open StageAbsorption (BackAt)
open StageLink (Rs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml A A' Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {o : LibSt 𝔸 S W Fml Y E.Q}
  {D₀ D G sn B N : Finset 𝔸} {g p whole : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml}
  {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')} {v m : Cfg 𝔸 S W Fml Y}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

variable {sd : Finset 𝔸} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {a' : A'} {root : 𝔸}

namespace Proofs

theorem feedback
    (unif : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) (Tree.go b)
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g o sn) B N (.cont t (.inr a') p tk) x)
    (mv : Move sem σ g (.cont t (.inr a') p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let H := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    Valid M sem H (fun K => sumPost Set.univ (J' K)) (fun _ => ∅) root
      (D, σ, .inl (LzSt.start S Y g o sn)) →
    Infs M sem H D₁ σ' (.inl x) →
    t = root ∧ (a', p) ∈ J' D ∧
      ∃ (bs : List (𝔸 × 𝔸)) (q : LibSt 𝔸 S W Fml Y E.Q),
        let K := D₁ ∪ (bs.map Prod.snd).toFinset
        PrAt bs x ∧ BackAt M sem E (fun _ => False) (Tree.go b) bs D₁ σ' x q ∧ LibOk E G q ∧
        ∀ av : Finset 𝔸, ∃ (a : A) (j : Finset 𝔸),
          Disjoint j (av ∪ K) ∧ Supports (↑(K ∪ j) : Set 𝔸) a ∧ τ a = a' ∧
          (a, p) ∈ Machine.namesPost J₀ (K ∪ j) ∧
          Next M sem E own J₀ J' sd G c b τ (K ∪ j) σ'.toTbl t a p tk q π s m := by
  intro D₁ H valid inf
  obtain ⟨id, post, -, guard⟩ := StageValid.suffix valid pre fit cont mv fresh
  have hc := unif.hcs.mono (Finset.coe_subset.mpr sdG)
  have ht := unif.hτs.mono (Finset.coe_subset.mpr sdG)
  obtain ⟨bs, q, pr, rel, ok, -, known, all⟩ := link_inf hc ht hJ back pre before old fit cont mv fresh
    (fun w h => (guard w h).1) (fun w h => (guard w h).2) inf
  let K := D₁ ∪ (bs.map Prod.snd).toFinset
  refine ⟨id, post, bs, q, pr, rel, ok, fun av => ?_⟩
  obtain ⟨w, j, dis, -, supp, mem, eq, target, run, joined⟩ := all av
  cases w with
  | inl y => cases eq
  | inr a =>
    have image : τ a = a' := Sum.inr.inj eq
    subst a'
    have ha : Supports (↑(K ∪ j) : Set 𝔸) a := fun π hπ => Sum.inr.inj (supp π hπ)
    have d1 : D ⊆ D₁ := Finset.subset_union_left.trans Finset.subset_union_left
    have sub : D ⊆ K ∪ j := (d1.trans Finset.subset_union_left).trans Finset.subset_union_left
    let next : Y ⊕ A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A') := Sum.elim (fun y => Tree.ret (.inl y)) b
    have hn : FunSupports (↑G : Set 𝔸) next := by
      intro π hπ z
      cases z with
      | inl y => exact Tree.smul_ret π _
      | inr a' => exact unif.hcs' π (fun k hk => hπ k (sdG hk)) a'
    obtain ⟨ρ, read, receipt⟩ := rel
    rw [target] at receipt known
    obtain ⟨ready, apart, fits⟩ :=
      StageLink.restart_of_ids back.named ok pre (StageAbsorption.apart before old.base) fit cont mv
        read.pool.dom_eq.subset receipt known d1 sub Finset.subset_union_left next hn
    have go : (SSA.Vc314fd3e.SC.Pool.Env.goOn M sem E (fun _ => False) (Tree.go c)).Named (K ∪ j) :=
      Env.Named.resume back.w1 back.pers back.equiv back.noInv back.semEq unif.hcs.resume
        (sdG.trans (pre.seen.2.1.trans (pre.seen.1.trans sub)))
        (known.env.mono Finset.subset_union_left) (fun _ _ _ h => h)
    obtain ⟨stage, -, fwd⟩ := StageLink.enter (c' := b) (J := Machine.namesPost J₀)
      own sdG unif.hcs unif.hτs ha mem go ready fits
    exact ⟨a, j, dis, ha, rfl, mem, run, joined, ready, apart, stage, fwd,
      StageValid.entries unif (sdG.trans stage.gD) ha mem (back.named.mono stage.gD)
        (fun _ _ _ h => h) ready.known.start stage.fit⟩

end Proofs
end SSA.Pool.StageReader
