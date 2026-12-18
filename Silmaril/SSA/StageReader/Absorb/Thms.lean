module

public import Silmaril.SSA.StageReader.Runs.Thms
public import Silmaril.SSA.StageAbsorption.Absorb.Thms
public import Silmaril.SSA.StageLink.Suffix.Thms
public import Silmaril.SSA.StageValid.Collection.Thms
import Silmaril.Proofs.SSA.StageReader.Absorb

/-! Returning to the liberal observer in Neel Krishnaswami’s infinite-run stage.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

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

/-- Choose compatible bindings from a marked lazy suffix after reading its children.
One observer serves both the renamed lazy run and the public join at every
larger liberal reservation. The backward target itself uses the original
reservation together with the binding images. -/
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
        LibJoinF M sem E G π (V, Cfg.one σ'.toTbl t (d z) p tk, q) s m :=
  Proofs.absorb_inf back pre before old fit cont mv fresh

end SSA.Pool.StageReader
