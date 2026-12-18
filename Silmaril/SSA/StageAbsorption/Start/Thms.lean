module

public import Silmaril.SSA.StageAbsorption.Collection.Thms
public import Silmaril.SSA.StageAbsorption.Partition.Thms
public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSoundB.Defs
import Silmaril.Proofs.SSA.StageAbsorption.Start

/-! Backward entry with the identity reader in Neel Krishnaswami’s loop stage.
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
  {σ σ' : Cfg 𝔸 S W Fml Z} {v ρ m : Cfg 𝔸 S W Fml Y}

variable {B N : Finset 𝔸} {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {whole : Part 𝔸 W Fml}
  {π : FinPerm 𝔸} {s : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {own : W → Finset 𝔸}

/-- Start the released backward construction at exit type `Y` by binding each
survivor to the continuation. The actual lazy rest and underlying observer
stay in place. The split and previous liberal join supply confined support. -/
theorem start
    (back : BackHyp M sem E (id : Y → Y) own G)
    (mark : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q))
    (pre : PreStart M sem E G R F D σ g o sn)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (fresh : Disjoint B D)
    (read : PRel (Cont d) NoRes σ' ρ) (sp : Split v ρ (Cfg.one Tbl.nil t (d z) p tk))
    (old : LibJoinF M sem E G π (D₀, v, o) s m) (sub : D₀ ⊆ D) :
    BackStart M sem E own G (fun (_ : Y) _ _ => False) F (D ∪ N ∪ supp (𝔸 := 𝔸) whole.1) ρ x :=
  Proofs.start back mark pre fit cont mv fit' fresh read sp old sub

end SSA.Pool.StageAbsorption
