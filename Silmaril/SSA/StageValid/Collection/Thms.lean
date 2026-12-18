module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart.Defs
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong4.Thms
import Silmaril.Proofs.SSA.StageValid.Collection

/-! Reachability and validity at a lazy collection in Neel Krishnaswami's SC model.
See `docs/ssa/ssa-v2/comparisons/stage-valid.md`. -/

public section

universe u

namespace SSA.Pool.StageValid

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml Y Z : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {G D sn B N : Finset 𝔸} {g p whole : Part 𝔸 W Fml}
  {σ σ' : Cfg 𝔸 S W Fml Z} {o : LibSt 𝔸 S W Fml Y E.Q}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {t root : 𝔸} {z : Z} {tk : Option Fml}

/-- Soundness alone discharges the action half of the suffix premise. -/
theorem sound_safeActs {L : Env 𝔸 W Fml Z} {v w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q}
    (h : Sound M sem L v) (path : (sys M sem L).Reach v w) : SafeActs M w.2.1 :=
  Proofs.sound_safeActs h path

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] in
/-- Taking the result and its optional token preserves the whole, even
when the round has peers. Post-move fit need not be assumed. -/
theorem cont_fits {g' : Part 𝔸 W Fml} (fit : FitsAt sem σ g whole)
    (mv : Move sem σ g (.cont t z p tk) σ' g') : FitsAt sem σ' g' whole :=
  Proofs.cont_fits fit mv

/-- At the prefix state all heap names of the whole are already reserved. -/
theorem whole_subset (pre : PreStart M sem E G R F D σ g o sn) (fit : FitsAt sem σ g whole) :
    supp (𝔸 := 𝔸) whole.1 ⊆ D :=
  Proofs.whole_subset pre fit

/-- The matching pool move and lazy continuation give an actual unmarked
system move. The label avoids both old unmade names and new stand-ins. -/
theorem cont_move (pre : PreStart M sem E G R F D σ g o sn)
    (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    (sys M sem (Env.lazyOf M sem E G R F)).move (D, σ, .inl (LzSt.start S Y g o sn)) false
      (D ∪ N ∪ supp (𝔸 := 𝔸) whole.1, σ', .inl x) :=
  Proofs.cont_move pre fit cont mv fresh

/-- A valid round can only yield its principal's result, at the *pre*-move
postcondition. After collection the ID remains reserved and occurs in neither map.
Every reachable suffix state has an empty round outbox and safe actions,
even when several children remain live. -/
theorem suffix {Post : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (valid : Valid M sem (Env.lazyOf M sem E G R F) Post Sp root
      (D, σ, .inl (LzSt.start S Y g o sn)))
    (pre : PreStart M sem E G R F D σ g o sn) (fit : FitsAt sem σ g whole)
    (cont : LzThr M sem (SSA.SC.Pool.Env.liberal M sem E F) G R
      (LzSt.start S Y g o sn) B N (.cont t z p tk) x)
    (mv : Move sem σ g (.cont t z p tk) σ' (LzSt.shown x))
    (fresh : Disjoint B D) :
    let L := Env.lazyOf M sem E G R F
    let w : Finset 𝔸 × Cfg 𝔸 S W Fml Z × L.Q := (D ∪ N ∪ supp (𝔸 := 𝔸) whole.1, σ', .inl x)
    t = root ∧ (z, p) ∈ Post D ∧ Gone t w ∧
      ∀ v, (sys M sem L).Reach w v → v.2.1.out = FMap.empty ∧ SafeActs M v.2.1 :=
  Proofs.suffix valid pre fit cont mv fresh

end SSA.Pool.StageValid
