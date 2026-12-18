module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreKeep.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms
import Silmaril.Proofs.SSA.StageAbsorption.Collection

/-! Matching the first lazy collection with the resuming observer in Neel Krishnaswami’s loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-absorption.md`. -/

public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {o : LibSt 𝔸 S W Fml Y E.Q}
  {D₀ D G sn : Finset 𝔸} {g p : Part 𝔸 W Fml} {t : 𝔸} {tk : Option Fml} {z : Z}
  {σ σ' : Cfg 𝔸 S W Fml Z} {v : Cfg 𝔸 S W Fml Y}

omit [Nominal 𝔸 Z] in
/-- The pool already running the continuation splits into the surviving children
followed by `d` and the collected thread. The table stays with the children. -/
theorem split_collect {g' : Part 𝔸 W Fml}
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (mv : Move sem σ g (.cont t z p tk) σ' g') (empty : σ'.out = FMap.empty) :
    D₀ ⊆ D ∧ ∃ ρ : Cfg 𝔸 S W Fml Y,
      PRel (Cont d) NoRes σ' ρ ∧ Split v ρ (Cfg.one Tbl.nil t (d z) p tk) :=
  Proofs.split_collect before mv empty

variable {B N : Finset 𝔸}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}

/-- At first collection the lazy rest displays its product and installs exactly the selected tree. -/
theorem collected
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x) :
    LzSt.shown x = x.prod ∧ ∃ u, R z p u ∧ x.pool = Cfg.one Tbl.nil t u p tk :=
  Proofs.collected cont

/-- Match an actual lazy collection with a collection by the resuming observer.
Both consume the same result, part and token. The real move makes no names,
and the merged liberal state in `BRel` does not change. -/
theorem matched {whole : Part 𝔸 W Fml}
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (empty : σ'.out = FMap.empty) :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    let first := ((LzSt.start S Y g o sn).pool, g, o)
    let next := (Cfg.one Tbl.nil t (d z) p tk, LzSt.shown x, o)
    let D' := D ∪ supp (𝔸 := 𝔸) whole.1
    RsThr M sem L d first ∅ ∅ (.cont t z p tk) next ∧
      (W3r M sem L d).b (D, σ, first) (D', σ', next) ∧
      BRel sem L d (D', σ', next) (D₀, v, o) :=
  Proofs.matched before fit cont mv fit' empty

/-- Given the actual labeled lazy event, preserve its mark and label in the
resuming observer and take a full system move. The real reservation omits
the names made only for the lazy continuation. -/
theorem matched_move {whole : Part 𝔸 W Fml} {acc : Bool}
    (before : BRel sem (SSA.SC.Pool.Env.liberal M sem E F) d
      (D, σ, ((LzSt.start S Y g o sn).pool, g, o)) (D₀, v, o))
    (fit : FitsAt sem σ g whole)
    (event : (Env.lazyOf M sem E G R F).move (.inl (LzSt.start S Y g o sn)) B N
      (.cont t z p tk) acc (.inl x))
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fit' : Fits sem σ' (LzSt.shown x)) (empty : σ'.out = FMap.empty) :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    let A := L.resume M sem d (fun y => F y.env)
    let first := ((LzSt.start S Y g o sn).pool, g, o)
    let next := (Cfg.one Tbl.nil t (d z) p tk, LzSt.shown x, o)
    let D' := D ∪ supp (𝔸 := 𝔸) whole.1
    A.move first ∅ ∅ (.cont t z p tk) acc next ∧
      (sys M sem A).move (D, σ, first) acc (D', σ', next) ∧
      BRel sem L d (D', σ', next) (D₀, v, o) :=
  Proofs.matched_move before fit event mv fit' empty

end SSA.Pool.StageAbsorption
