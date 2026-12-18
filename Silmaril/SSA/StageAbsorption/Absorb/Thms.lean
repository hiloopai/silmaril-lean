module

public import Silmaril.SSA.StageAbsorption.Start.Thms
public import Silmaril.SSA.StageAbsorption.Join.Thms
public import Silmaril.SSA.StageAbsorption.Reader.Thms
import Silmaril.Proofs.SSA.StageAbsorption.Absorb

/-! Tree-valued absorption at a matched collection in Neel Krishnaswami’s loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-absorption.md`. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open SSA.Ve4af7af9.SC.Pool (LibJoinF)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {o : LibSt 𝔸 S W Fml Y E.Q}
  {D₀ D G sn : Finset 𝔸} {g p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {z : Z}
  {σ σ' : Cfg 𝔸 S W Fml Z} {v m : Cfg 𝔸 S W Fml Y}

variable {B N : Finset 𝔸} {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {whole : Part 𝔸 W Fml}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

variable {bs : List (𝔸 × 𝔸)}

/-- Only the chosen continuation changes under the bindings. The thread ID,
returned part and token stay fixed for every replacement table. -/
theorem renamed
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (label : (MvLbl.cont t z p tk : MvLbl 𝔸 W Fml Z).given ⊆ D)
    (fresh : Disjoint B D) (pr : PrAt bs x) :
    ∃ u, R z p u ∧ ∀ T : Tbl 𝔸 W Fml,
      (bdPerm bs • x.pool).withTbl T = Cfg.one T t (bdPerm bs • u) p tk :=
  Proofs.renamed cont label fresh pr

/-- Absorb every survivor at the first lazy collection using a tree-valued reader.
The unique observer at a fixed prophecy serves two different threads. The
renamed lazy continuation has a backward target at `K`. The resuming thread
at `d z` has the *same* liberal join as before at **every** extension of `K`.
In particular the external reservation and the permutation never change.
No value reader `Z → Y` or infinite suffix premise is required. -/
theorem absorb
    (back : BackHyp M sem E (id : Y → Y) own G)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (pre : PreStart M sem E G R F D σ g o sn)
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (old : LibJoinF M sem E G π (D₀, v, o) s m)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (empty : σ'.out = FMap.empty)
    (fresh : Disjoint B D) (pr : PrAt bs x) :
    let D₁ := D ∪ N ∪ supp (𝔸 := 𝔸) whole.1
    let U := (bs.map Prod.snd).toFinset
    let K := D₁ ∪ U
    let target := (bdPerm bs • x.pool).withTbl σ'.toTbl
    ∃ q : LibSt 𝔸 S W Fml Y E.Q, BackAt M sem E F d bs D₁ σ' x q ∧
      Known (SSA.SC.Pool.Env.liberal M sem E F) K target q ∧ LibOk E G q ∧
      q.free = o.free ∪ (U \ D₁) ∧ ∀ V : Finset 𝔸, K ⊆ V →
        LibJoinF M sem E G π (V, Cfg.one σ'.toTbl t (d z) p tk, q) s m :=
  Proofs.absorb back mark pre before old fit cont mv fit' empty fresh pr

end SSA.Pool.StageAbsorption
