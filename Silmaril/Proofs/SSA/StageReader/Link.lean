module

public import Silmaril.SSA.StageReader.Absorb.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms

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
  {D₀ D G sn B N : Finset 𝔸} {g p whole : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {z : Y ⊕ A'}
  {σ σ' : Cfg 𝔸 S W Fml (Y ⊕ A')} {v m : Cfg 𝔸 S W Fml Y}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {b : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {J₀ : Set (A × Part 𝔸 W Fml)}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

namespace Proofs

theorem link_inf
    (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) (Tree.go b)
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let H := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    let L := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    EmptySuffix M sem H (D₁, σ', .inl x) →
    (∀ w, (sys M sem H).Reach (D₁, σ', .inl x) w → SafeActs M w.2.1) →
    Infs M sem H D₁ σ' (.inl x) →
    ∃ (bs : List (𝔸 × 𝔸)) (q : LibSt 𝔸 S W Fml Y E.Q),
      let U := (bs.map Prod.snd).toFinset
      let K := D₁ ∪ U
      let target := (bdPerm bs • x.pool).withTbl σ'.toTbl
      PrAt bs x ∧ BackAt M sem E (fun _ => False) (Tree.go b) bs D₁ σ' x q ∧
      LibOk E G q ∧ q.free = o.free ∪ (U \ D₁) ∧ Known L K target q ∧
      ∀ av : Finset 𝔸, ∃ (w : Y ⊕ A) (j : Finset 𝔸),
        Disjoint j (av ∪ K) ∧ j = supp (𝔸 := 𝔸) w \ K ∧ Supports (↑(K ∪ j) : Set 𝔸) w ∧
        (w, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (K ∪ j)) ∧ Sum.map id τ w = z ∧
        target = Cfg.one σ'.toTbl t (Tree.go c w) p tk ∧
        Infs M sem L (K ∪ j) (Cfg.one σ'.toTbl t (Tree.go c w) p tk) q ∧
        LibJoinF M sem E G π (K ∪ j, Cfg.one σ'.toTbl t (Tree.go b z) p tk, q) s m := by
  intro D₁ H L empty safe live
  obtain ⟨bs, q, pr, rel, ok, free, all⟩ := absorb_inf back pre before old fit cont mv fresh empty safe live
  let K := D₁ ∪ (bs.map Prod.snd).toFinset
  refine ⟨bs, q, pr, rel, ok, free, (all K subset_rfl).1, fun av => ?_⟩
  obtain ⟨-, w, j, dis, exactJ, supp, post, image, eq⟩ :=
    StageLink.link_target hc ht hJ pre cont mv fresh pr whole av
  obtain ⟨_, run, join⟩ := all (K ∪ j) Finset.subset_union_left
  rw [eq] at run
  exact ⟨w, j, dis, exactJ, supp, post, image, eq, run, join⟩

theorem exit_inf {y : Y} {Post : Finset 𝔸 → Set ((Y ⊕ A') × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {root : 𝔸}
    (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀)
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False) D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) (Tree.go b)
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G
      (Rs G (Machine.namesPost J₀) c τ)
      (LzSt.start S Y g o sn) B N (.cont t (.inl y) p tk) x)
    (mv : Move sem σ g (.cont t (.inl y) p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let H := Env.lazyOf M sem E G (Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
    Valid M sem H Post Sp root (D, σ, .inl (LzSt.start S Y g o sn)) →
    Infs M sem H D₁ σ' (.inl x) → (sys M sem E).Inf s := by
  intro D₁ H valid inf
  have guard := (StageValid.suffix valid pre fit cont mv fresh).2.2.2
  obtain ⟨_, _, _, _, _, _, _, all⟩ := link_inf hc ht hJ back pre before old fit cont mv fresh
    (fun w h => (guard w h).1) (fun w h => (guard w h).2) inf
  obtain ⟨w, _, _, _, _, _, read, _, run, join⟩ := all ∅
  cases w with
  | inr a => cases read
  | inl y' =>
    have e : y' = y := Sum.inl.inj read
    subst y'
    exact SSA.Ve4af7af9.SC.Pool.libJoinF_inf back.w1 back.equiv back.noInv back.pers back.loc
      back.semEq back.tokNamed back.named join run

end Proofs
end SSA.Pool.StageReader
