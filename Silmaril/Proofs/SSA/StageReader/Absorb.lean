module

public import Silmaril.SSA.StageReader.Runs.Thms
public import Silmaril.SSA.StageAbsorption.Absorb.Thms
public import Silmaril.SSA.StageLink.Suffix.Thms
public import Silmaril.SSA.StageValid.Collection.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open StageAbsorption (BackAt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 Z] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {o : LibSt 𝔸 S W Fml Y E.Q}
  {D₀ D G sn B N : Finset 𝔸} {g p whole : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {z : Z}
  {σ σ' : Cfg 𝔸 S W Fml Z} {v m : Cfg 𝔸 S W Fml Y}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

namespace Proofs

theorem absorb_inf
    (back : BackHyp M sem E (id : Y → Y) own G)
    (pre : PreStart M sem E G R (fun _ => False) D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E (fun _ => False)) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let A := Env.lazyOf M sem E G R (fun _ => False)
    let L := SSA.SC.Pool.Env.liberal M sem E (fun _ => False)
    EmptySuffix M sem A (D₁, σ', .inl x) →
    (∀ w, (sys M sem A).Reach (D₁, σ', .inl x) w → SafeActs M w.2.1) →
    Infs M sem A D₁ σ' (.inl x) →
    ∃ (bs : List (𝔸 × 𝔸)) (q : LibSt 𝔸 S W Fml Y E.Q),
      let U := (bs.map Prod.snd).toFinset
      let K := D₁ ∪ U
      let target := (bdPerm bs • x.pool).withTbl σ'.toTbl
      PrAt bs x ∧ BackAt M sem E (fun _ => False) d bs D₁ σ' x q ∧
      LibOk E G q ∧ q.free = o.free ∪ (U \ D₁) ∧
      ∀ V : Finset 𝔸, K ⊆ V → Known L V target q ∧ Infs M sem L V target q ∧
        LibJoinF M sem E G π (V, Cfg.one σ'.toTbl t (d z) p tk, q) s m := by
  intro D₁ A L empty safe inf
  have noneOut : σ'.out = FMap.empty := empty _ (Sys.Reach.refl _)
  have post : Fits sem σ' (LzSt.shown x) := ⟨whole, StageValid.cont_fits fit mv⟩
  obtain ⟨sub, ρ, read, split⟩ := StageAbsorption.split_collect before mv noneOut
  let T : Y → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop := fun _ _ _ => False
  let A' := Env.lazyOf M sem E G T (fun _ => False)
  have entry : BackStart M sem E own G T (fun _ => False) D₁ ρ x :=
    StageAbsorption.start back (fun _ _ _ h => h) pre fit cont mv post fresh read split old sub
  have paired : Reading M sem A d (D₁, σ', .inl x) (D₁, ρ, .inl x) := ⟨rfl, rfl, read, post, empty⟩
  have live : Infs M sem A' D₁ ρ (.inl x) := (paired.inf_iff (T := T)).mp inf
  obtain ⟨bs, pr, all⟩ := back_inf back live (paired.empty_read (T := T))
    ((paired.safe_reach_iff (T := T)).mp safe) entry.known (BackStart.inv back entry)
  obtain ⟨q, rel, k, ok, free, joined⟩ :=
    StageAbsorption.absorb back (fun _ _ _ h => h) pre before old fit cont mv post noneOut fresh pr
  obtain ⟨ρ', read', receipt⟩ := show ∃ ρ', PRel (Cont d) NoRes σ' ρ' ∧ _ from rel
  rw [StageAbsorption.read_unique read' read] at receipt
  have run := all _ _ q receipt
  refine ⟨bs, q, pr, rel, ok, free, fun V more => ?_⟩
  have larger := StageLink.inf_union back.w1 back.equiv back.semEq k V run
  rw [Finset.union_eq_right.mpr more] at larger
  exact ⟨k.mono more, larger, joined V more⟩

end Proofs
end SSA.Pool.StageReader
