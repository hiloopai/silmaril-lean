module

public import Silmaril.SSA.KrishnaswamiValidity.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.GhostMach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/RelabelRuns.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# The runs of a program of step 1 on the machine of the stage (notes/concurrent/ra/cas.md 5.3, (R3))

(TR2) at the level of runs.  The pool of a tree of step 1, with its ghost nodes, read along
`Atomic.inclG 𝔸`, has on the machine of the stage with the ghost step (`Atomic.machG 𝔸`,
`RA/Atomic/GhostMach.lean`) the runs it has in step 1 on `(overT 𝔸).MR`: by
`PRelab.outR_eq` and the like (`RA/RelabelPool.lean`) and `Atomic.machG_restrict_inclG`.  So each
theorem of step 1 about the runs of a typed closed program is one about the stage, for the term
and for its erasure, in both modes, and which terms have no ghost node is not needed.

* `Atomic.inStageG t`: the tree of the stage that a tree of step 1 with ghost nodes is.
* `Atomic.outR_inStageG`, `faults_inStageG_iff`, `exitsV_inStageG_iff`, `exits_inStageG_iff`,
  `diverges_inStageG_iff`, `deadlocks_inStageG_iff`, `poolTripleV_inStageG_iff`,
  `poolTripleTotalV_inStageG_iff`: **the same runs**, for a tree with a finite support.
* `RAV.run_triple_stage`, `run_tripleTotal_stage`, `outR_er_stage`, `run_triple_er_stage`,
  `run_tripleTotal_er_stage`: `run_triple_std`, `run_tripleTotal_std` (`RA/Adequacy.lean`),
  `outR_er_std`, `run_triple_er_std`, `run_tripleTotal_er_std` (`RA/EraseTyped.lean`), on
  `Atomic.machG 𝔸`.  The triples are `RPoolTripleV`, `RPoolTripleTotalV`
  (`RA/RelabelPool.lean`): `Atomic.machG 𝔸` is not the machine of an `Over`.
* For a tree with no ghost node.  `Atomic.outR_ghostIncl` (and `faults`, `exitsV`): a tree of the
  stage, read with the ghost operations, has on `machG 𝔸` the runs it has on `Atomic.mach 𝔸`.
  `outR_ghostIncl_std`: a tree over the standard actions, read with the ghost operations, has on
  `(overT 𝔸).MR` the runs it has on `RAV.mach 𝔸`.  `outR_inclA`: a tree over the standard
  actions, read in the stage, has on `Atomic.mach 𝔸` the runs it has on `RAV.mach 𝔸`.
  `outR_inStageG_ghostIncl`: so a tree over the standard actions, read as the tree of a typed
  term and then in the stage, has on `machG 𝔸` the runs its relabelling has on `Atomic.mach 𝔸`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {X : Type} [Nominal 𝔸 X]

/-! ## A tree of step 1 with its ghost nodes, on the machine of the stage with the ghost step -/

/-- The tree of the stage that a tree of step 1 with ghost nodes is: its relabelling along
`inclG 𝔸`. -/
noncomputable def inStageG
    (t : Tree (thrSig 𝔸 (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸))).R X) :
    Tree (thrSig 𝔸 (gsig 𝔸)).R X :=
  Tree.relabel₀ (inclG 𝔸) inclG_retBij t

section Runs

variable {t : Tree (thrSig 𝔸 (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸))).R X}
  {𝒱 : Views 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {x : X} {V : RA.View 𝔸}
  {PR : Set (RA.View 𝔸 × Mem 𝔸)} {QR : Set (X × RA.View 𝔸 × Mem 𝔸)}

omit [Infinite 𝔸] in
/-- The pool of the tree of the stage is the pool of the tree, read along `inclG 𝔸`. -/
theorem prelab_inStageG (ht : HasSupp t) :
    PRelab (inclG 𝔸) inclG_retBij (St.init t) (St.init (inStageG t)) :=
  PRelab.init ht

/-- **(TR2) for `out_RA`**: a tree of step 1 with its ghost nodes has, on the machine of the
stage with the ghost step, the `out_RA` it has in step 1. -/
theorem outR_inStageG (ht : HasSupp t) (𝒱 : Views 𝔸) (m : Mem 𝔸) :
    outR (machG 𝔸) (St.init (inStageG t), 𝒱) m = outR (overT 𝔸).MR (St.init t, 𝒱) m :=
  (prelab_inStageG ht).outR_eq inclG_inj machG_restrict_inclG 𝒱 m

theorem faults_inStageG_iff (ht : HasSupp t) :
    RPoolFaults (machG 𝔸) (St.init (inStageG t), 𝒱) m ↔
      RPoolFaults (overT 𝔸).MR (St.init t, 𝒱) m :=
  (prelab_inStageG ht).faults_iff inclG_inj machG_restrict_inclG

theorem exitsV_inStageG_iff (ht : HasSupp t) :
    RPoolExitsV (machG 𝔸) (St.init (inStageG t), 𝒱) m B x V m' ↔
      RPoolExitsV (overT 𝔸).MR (St.init t, 𝒱) m B x V m' :=
  (prelab_inStageG ht).exitsV_iff inclG_inj machG_restrict_inclG

theorem exits_inStageG_iff (ht : HasSupp t) :
    RPoolExits (machG 𝔸) (St.init (inStageG t), 𝒱) m B x m' ↔
      RPoolExits (overT 𝔸).MR (St.init t, 𝒱) m B x m' :=
  (prelab_inStageG ht).exits_iff inclG_inj machG_restrict_inclG

theorem diverges_inStageG_iff (ht : HasSupp t) :
    RPoolDiverges (machG 𝔸) (St.init (inStageG t), 𝒱) m ↔
      RPoolDiverges (overT 𝔸).MR (St.init t, 𝒱) m :=
  (prelab_inStageG ht).diverges_iff inclG_inj machG_restrict_inclG

theorem deadlocks_inStageG_iff (ht : HasSupp t) :
    RPoolDeadlocks9BA (machG 𝔸) (St.init (inStageG t), 𝒱) m ↔
      RPoolDeadlocks9BA (overT 𝔸).MR (St.init t, 𝒱) m :=
  (prelab_inStageG ht).deadlocks_iff inclG_inj machG_restrict_inclG

/-- **(TR2) for the triple of the RA pool.** -/
theorem poolTripleV_inStageG_iff (ht : HasSupp t) :
    RPoolTripleV (machG 𝔸) (St.init (inStageG t)) PR QR ↔
      (overT 𝔸).PoolTripleV (St.init t) PR QR :=
  (prelab_inStageG ht).poolTripleV_iff inclG_inj machG_restrict_inclG

/-- **(TR2) for the total triple of the RA pool.** -/
theorem poolTripleTotalV_inStageG_iff (ht : HasSupp t) :
    RPoolTripleTotalV (machG 𝔸) (St.init (inStageG t)) PR QR ↔
      (overT 𝔸).PoolTripleTotalV (St.init t) PR QR :=
  (prelab_inStageG ht).poolTripleTotalV_iff inclG_inj machG_restrict_inclG

end Runs

/-! ## A tree with no ghost node -/

section NoGhost

variable {t₂ : Tree (thrSig 𝔸 (asig 𝔸)).R X} {t₁ : Tree (thrSig 𝔸 (Std.asigD16 𝔸)).R X}
  {𝒱 : Views 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {x : X} {V : RA.View 𝔸}

omit [Infinite 𝔸] in
theorem prelab_ghostIncl (ht : HasSupp t₂) :
    PRelab (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij (St.init t₂)
      (St.init (Tree.relabel₀ (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸))
        ghostIncl_retBij t₂)) :=
  PRelab.init ht

/-- **A tree of the stage, read with the ghost operations, has on the machine of the stage with
the ghost step the `out_RA` it has on the machine of the stage.** -/
theorem outR_ghostIncl (ht : HasSupp t₂) (𝒱 : Views 𝔸) (m : Mem 𝔸) :
    outR (machG 𝔸) (St.init (Tree.relabel₀
        (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₂), 𝒱) m =
      outR (mach 𝔸) (St.init t₂, 𝒱) m :=
  (prelab_ghostIncl ht).outR_eq ghostIncl_inj machG_restrict_ghostIncl 𝒱 m

theorem faults_ghostIncl_iff (ht : HasSupp t₂) :
    RPoolFaults (machG 𝔸) (St.init (Tree.relabel₀
        (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₂), 𝒱) m ↔
      RPoolFaults (mach 𝔸) (St.init t₂, 𝒱) m :=
  (prelab_ghostIncl ht).faults_iff ghostIncl_inj machG_restrict_ghostIncl

theorem exitsV_ghostIncl_iff (ht : HasSupp t₂) :
    RPoolExitsV (machG 𝔸) (St.init (Tree.relabel₀
        (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₂), 𝒱) m B x V
        m' ↔
      RPoolExitsV (mach 𝔸) (St.init t₂, 𝒱) m B x V m' :=
  (prelab_ghostIncl ht).exitsV_iff ghostIncl_inj machG_restrict_ghostIncl

omit [Infinite 𝔸] in
theorem prelab_ghostIncl_std (ht : HasSupp t₁) :
    PRelab (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij
      (St.init t₁)
      (St.init (Tree.relabel₀ (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸))
        ghostIncl_retBij t₁)) :=
  PRelab.init ht

/-- A tree over the standard actions, read with the ghost operations, has on the RA machine of
step 1 with the ghost step the `out_RA` it has on the RA machine of step 1. -/
theorem outR_ghostIncl_std (ht : HasSupp t₁) (𝒱 : Views 𝔸) (m : Mem 𝔸) :
    outR (overT 𝔸).MR (St.init (Tree.relabel₀
        (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₁), 𝒱) m =
      outR (RAV.mach 𝔸) (St.init t₁, 𝒱) m :=
  (prelab_ghostIncl_std ht).outR_eq ghostIncl_inj
    ((over 𝔸).restrict_machT (El := TyDen (Std.base 𝔸))) 𝒱 m

theorem faults_ghostIncl_std_iff (ht : HasSupp t₁) :
    RPoolFaults (overT 𝔸).MR (St.init (Tree.relabel₀
        (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₁), 𝒱) m ↔
      RPoolFaults (RAV.mach 𝔸) (St.init t₁, 𝒱) m :=
  (prelab_ghostIncl_std ht).faults_iff ghostIncl_inj
    ((over 𝔸).restrict_machT (El := TyDen (Std.base 𝔸)))

theorem exitsV_ghostIncl_std_iff (ht : HasSupp t₁) :
    RPoolExitsV (overT 𝔸).MR (St.init (Tree.relabel₀
        (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₁), 𝒱) m B x
        V m' ↔
      RPoolExitsV (RAV.mach 𝔸) (St.init t₁, 𝒱) m B x V m' :=
  (prelab_ghostIncl_std ht).exitsV_iff ghostIncl_inj
    ((over 𝔸).restrict_machT (El := TyDen (Std.base 𝔸)))

omit [Infinite 𝔸] in
theorem prelab_inclA (ht : HasSupp t₁) :
    PRelab (inclA 𝔸) inclA_retBij (St.init t₁)
      (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁)) :=
  PRelab.init ht

/-- **(TR2) for `out_RA`, for a tree with no ghost node**: a tree over the standard actions, read
in the stage, has on the machine of the stage the `out_RA` it has on the RA machine of step 1. -/
theorem outR_inclA (ht : HasSupp t₁) (𝒱 : Views 𝔸) (m : Mem 𝔸) :
    outR (mach 𝔸) (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁), 𝒱) m =
      outR (RAV.mach 𝔸) (St.init t₁, 𝒱) m :=
  (prelab_inclA ht).outR_eq inclA_inj restrict_incl 𝒱 m

theorem faults_inclA_iff (ht : HasSupp t₁) :
    RPoolFaults (mach 𝔸) (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁), 𝒱) m ↔
      RPoolFaults (RAV.mach 𝔸) (St.init t₁, 𝒱) m :=
  (prelab_inclA ht).faults_iff inclA_inj restrict_incl

theorem exitsV_inclA_iff (ht : HasSupp t₁) :
    RPoolExitsV (mach 𝔸) (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁), 𝒱) m B x V m' ↔
      RPoolExitsV (RAV.mach 𝔸) (St.init t₁, 𝒱) m B x V m' :=
  (prelab_inclA ht).exitsV_iff inclA_inj restrict_incl

/-- **A tree over the standard actions, read as the tree of a typed term and then in the stage,
has on the machine of the stage with the ghost step the `out_RA` that its relabelling has on the
machine of the stage.** -/
theorem outR_inStageG_ghostIncl (ht : HasSupp t₁) (𝒱 : Views 𝔸) (m : Mem 𝔸) :
    outR (machG 𝔸) (St.init (inStageG (Tree.relabel₀
        (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₁)), 𝒱) m =
      outR (mach 𝔸) (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁), 𝒱) m :=
  ((outR_inStageG (hasSupp_relabel₀ ht) 𝒱 m).trans (outR_ghostIncl_std ht 𝒱 m)).trans
    (outR_inclA ht 𝒱 m).symm

theorem faults_inStageG_ghostIncl_iff (ht : HasSupp t₁) :
    RPoolFaults (machG 𝔸) (St.init (inStageG (Tree.relabel₀
        (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₁)), 𝒱) m ↔
      RPoolFaults (mach 𝔸) (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁), 𝒱) m :=
  ((faults_inStageG_iff (hasSupp_relabel₀ ht)).trans (faults_ghostIncl_std_iff ht)).trans
    (faults_inclA_iff ht).symm

theorem exitsV_inStageG_ghostIncl_iff (ht : HasSupp t₁) :
    RPoolExitsV (machG 𝔸) (St.init (inStageG (Tree.relabel₀
        (ghostIncl 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij t₁)), 𝒱) m B x
        V m' ↔
      RPoolExitsV (mach 𝔸) (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁), 𝒱) m B x V
        m' :=
  ((exitsV_inStageG_iff (hasSupp_relabel₀ ht)).trans (exitsV_ghostIncl_std_iff ht)).trans
    (exitsV_inclA_iff ht).symm

/-- A tree over the standard actions, read in the stage and then with the ghost operations, has
on the machine of the stage with the ghost step the `out_RA` its relabelling has on the machine
of the stage. -/
theorem outR_ghostIncl_inclA (ht : HasSupp t₁) (𝒱 : Views 𝔸) (m : Mem 𝔸) :
    outR (machG 𝔸) (St.init (Tree.relabel₀
        (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) ghostIncl_retBij
        (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁)), 𝒱) m =
      outR (mach 𝔸) (St.init (Tree.relabel₀ (inclA 𝔸) inclA_retBij t₁), 𝒱) m :=
  outR_ghostIncl (hasSupp_relabel₀ ht) 𝒱 m

end NoGhost

end Atomic

/-! ## The theorems of step 1 for a typed closed program, on the machine of the stage -/

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The tree of a typed closed program has a finite support. -/
theorem hasSupp_forget_den {A : Std.sigD16.Ty} (r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg) :
    HasSupp (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env []))) :=
  ⟨_, Tree.forget_supports (CTm9BA.supports_den r _)⟩

/-- The tree of the erasure of a typed closed program has a finite support. -/
theorem hasSupp_er_den {A : Std.sigD16.Ty} (r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg) :
    HasSupp (r.er.den (Std.thrD16 𝔸)
      ((Std.modelD16 𝔸).cenv .nil (PUnit.unit : (Std.modelD16 𝔸).env []))) :=
  ⟨_, ETm.supports_den r.er _⟩

section Std

variable {𝓔 : Graded.CEffAlg (Std.thrD16 𝔸)} {Ax : CAx9BA (Std.thrD16 𝔸)} {Rl : Bool → CRuleD16 → Prop}

/-- **(RA-T1′) on the machine of the stage, partial mode**: `Graded.run_triple_std` for the program read
in the stage, on `Atomic.machG 𝔸`. -/
theorem run_triple_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl (.reg .part (.arr A Q φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    RPoolTripleV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostD16 Q (Obs.obs ⊤ ∅)) ∅)) :=
  (Atomic.poolTripleV_inStageG_iff (hasSupp_forget_den r)).2 (Graded.run_triple_std h𝓔 hR hR' h hPre)

/-- **(RA-T1′) on the machine of the stage, total mode**: `Graded.run_tripleTotal_std` for the program
read in the stage, on `Atomic.machG 𝔸`. -/
theorem run_tripleTotal_stage (h𝓔 : 𝓔.ActValid)
    (hR : ¬ Rl false .eqEffectReg) (hR' : ¬ Rl false .eqEffectLab)
    {A : Std.sigD16.Ty} {Q : CAssnD16 (Std.thrD16 𝔸) [A]} {φ : Fx} {P : CAssnD16 (Std.thrD16 𝔸) []}
    {r : CTm9BA (Std.thrD16 𝔸) [] .nil (.arr A) .reg} {ε : 𝓔.E []}
    (h : Graded.CDerOn (Std.specsD16 𝔸) 𝓔 Ax Rl
      (.reg .tot (.arr A ((Ref.obsAD16 (Std.thrD16 𝔸) [A] ⊤ ∅).star Q) φ) r P ε)) {Pre : Set (Heap 𝔸)}
    (hPre : ∀ h ∈ Pre, (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.thrD16 𝔸).Fml) ∈
      P.sat (PUnit.unit : (Std.modelD16 𝔸).env [])) :
    RPoolTripleTotalV (Atomic.machG 𝔸)
      (St.init (Atomic.inStageG (Tree.forget (r.den (PUnit.unit : (Std.modelD16 𝔸).env [])))))
      ((overT 𝔸).upPre Pre) (plusR ((overT 𝔸).upQ (fun _ => exitPostTD16 Q) ∅)) :=
  (Atomic.poolTripleTotalV_inStageG_iff (hasSupp_forget_den r)).2
    (Graded.run_tripleTotal_std h𝓔 hR hR' h hPre)

end Std

end RAV

end SSA
