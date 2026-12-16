module

public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostWorld.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.WorldAt.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.ClausesNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostStage.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## The states, and the machines -/

variable (𝔸 Fam) in
/-- The states of the interpretation of the stage: a heap of the standard model, and the cells of
the atomic locations. -/
abbrev StW : Type := Heap 𝔸 × FMap 𝔸 (ACell Fam)

/-- (W1) for the states of the stage. -/
theorem stW_w1 : NomSepAlg.W1 𝔸 (StW 𝔸 Fam) := prodAlg_W1 (over 𝔸).sc_w1 FMap.w1

variable (𝔸 Fam) in
/-- The actions of the stage, and the ghost operations over the states of the stage. -/
abbrev gsigW : ActSig.{0} := ghostSig 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam)

variable (Fam) in
/-- What a ghost step reads of a memory: its erasure, and no cell. -/
noncomputable def eraseW (m : Mem 𝔸) : StW 𝔸 Fam := ((over 𝔸).erase m, emp)

theorem eraseW_smul (π : FinPerm 𝔸) (m : Mem 𝔸) : eraseW Fam (π • m) = π • eraseW Fam m :=
  Prod.ext ((over 𝔸).erase_smul π m) (NomSepAlg.smul_emp π).symm

variable (𝔸 Fam) in
/-- The standard machine beside the cells: the machine whose ghost steps are those of the stage.
Only its ghost steps are used. -/
noncomputable abbrev heapW : Machine 𝔸 (Std.asigD16 𝔸) (StW 𝔸 Fam) :=
  (Std.machD16 𝔸).passive (FMap 𝔸 (ACell Fam))

variable (𝔸 Fam) in
/-- **The machine of the pool of the stage, with the ghost step.** -/
noncomputable def machW : Machine 𝔸 ((gsigW 𝔸 Fam).withView 𝔸) (Mem 𝔸) :=
  ghostMach (TyDen (Std.base 𝔸)) (mach 𝔸) (eraseW Fam) (heapW 𝔸 Fam)

variable (𝔸 Fam) in
/-- **The machine of the whole, beside the cells, with the ghost step.**  A ghost step reads the
memory of the pool: no cell. -/
noncomputable def machWC : Machine 𝔸 ((gsigW 𝔸 Fam).withView 𝔸) (CMem 𝔸 Fam) :=
  ghostMach (TyDen (Std.base 𝔸)) (machC 𝔸 Fam) (fun zm => eraseW Fam ((besideC 𝔸 Fam).mem zm))
    (heapW 𝔸 Fam)

/-- Restricted to the actions of the stage, the machine of the pool is `Atomic.mach`. -/
theorem machW_restrict_ghostIncl :
    (machW 𝔸 Fam).restrict
        (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam)).withView = mach 𝔸 :=
  ghostMach_restrict_ghostIncl (mach 𝔸) (eraseW Fam) (heapW 𝔸 Fam)

/-- Restricted to the actions of the stage, the machine of the whole is `Atomic.machC`. -/
theorem machWC_restrict_ghostIncl :
    (machWC 𝔸 Fam).restrict
        (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam)).withView = machC 𝔸 Fam :=
  ghostMach_restrict_ghostIncl (machC 𝔸 Fam) _ (heapW 𝔸 Fam)

theorem machW_equivariant : (machW 𝔸 Fam).Equivariant :=
  ghostMach_equivariant equivariant eraseW_smul
    (Machine.passive_equivariant (over 𝔸).sc_equivariant)

theorem machWC_equivariant : (machWC 𝔸 Fam).Equivariant :=
  ghostMach_equivariant equivariantC (fun π zm => eraseW_smul π zm.1)
    (Machine.passive_equivariant (over 𝔸).sc_equivariant)

variable (𝔸 Fam) in
/-- The ghost kinds of the stage. -/
abbrev IsGhostW : (gsigW 𝔸 Fam).Kind → Prop :=
  IsGhostKind 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam)

/-- **The ghost steps of the pool of the stage are ghost steps** (`RStutters`, `RA/Erase.lean`). -/
theorem machW_rstutters : RStutters (machW 𝔸 Fam) (IsGhostW 𝔸 Fam) :=
  ghostMach_rstutters stW_w1 (mach 𝔸) (eraseW Fam) (heapW 𝔸 Fam)

/-! ## The clauses, and RA-safety -/

variable (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)

/-- The clauses of the stage with the ghost step: the four clauses, and none at an action of
step 1 or at a ghost kind. -/
def atFamW : XFam 𝔸 (gsigW 𝔸 Fam) (CMem 𝔸 Fam) Fml :=
  XFam.ghost (TyDen (Std.base 𝔸)) (StW 𝔸 Fam) (Protocols.atFam semR app)

/-- **RA-safety for the stage with the ghost step**: on the machine of the whole with the ghost
step, with the four clauses.  A ghost node has the clause `base` of step 1. -/
abbrev ASafeW {X : Type} [Nominal 𝔸 X] : RSafeRel 𝔸 (gsigW 𝔸 Fam) (CMem 𝔸 Fam) Fml X :=
  RSafeX (machWC 𝔸 Fam) semR (atFamW semR app)

variable (Fam) in
/-- A tree of the stage, read with the ghost kinds: it has no ghost node. -/
noncomputable def inW {X : Type} [Nominal 𝔸 X] (c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X) :
    Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X :=
  Tree.relabel (ghostIncl 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (StW 𝔸 Fam)) ghostIncl_retBij c

variable {semR app} {X : Type} [Nominal 𝔸 X]

/-- **A tree of the stage with no ghost node** is safe with the ghost step exactly if it is safe
in the sense of `Protocols.ASafe`.  So each rule and each example of the stage holds in `ASafeW`. -/
theorem aSafeW_inW_iff {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X}
    {p : APart 𝔸 Fam Fml} :
    ASafeW semR app Q Sp D V (inW Fam c) p ↔ Protocols.ASafe semR app Q Sp D V c p :=
  rSafeX_ghost_iff (machC 𝔸 Fam) _ (heapW 𝔸 Fam)

/-- **A triple of the model holds with the ghost step.**  A rule of the stage is a triple of a tree
with no ghost node; with `RSafeX.bind`, which is for every machine and family, what follows it may
have ghost nodes. -/
theorem Protocols.ATriple.inW {s : Finset 𝔸} {A : VAssn 𝔸 Fam Fml}
    {c : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R X} {B : X → VAssn 𝔸 Fam Fml}
    (h : Protocols.ATriple semR app s A c B) {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}
    (hs : s ⊆ D) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : p ∈ A V) :
    ASafeW semR app (retPost B) (fun _ => ∅) D V (inW Fam c) p :=
  aSafeW_inW_iff.2 (h D V p hs hV hp)

/-- A node of an atomic operation, with the ghost step: it is safe exactly if its clause holds of
the safety of its subtrees, which may have ghost nodes. -/
theorem aSafeW_extra_iff {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Sp : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
    {D : Finset 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml} {k : (asig 𝔸).Kind} {v : (asig 𝔸).Arg k}
    {κ : (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R ⟨.inl (.inl k), v⟩ →
      Tree (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).R X}
    {C : XCl 𝔸 (asig 𝔸) (CMem 𝔸 Fam) Fml k} (hC : Protocols.atFam semR app k = some C) :
    ASafeW semR app Q Sp D V
        (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).Act) κ) p ↔
      Supports (↑D : Set 𝔸)
          (Tree.node (⟨.inl (.inl k), v⟩ : (thrSigF 𝔸 Fml (gsigW 𝔸 Fam)).Act) κ) ∧
        supp (𝔸 := 𝔸) V ⊆ D ∧
        C.holds v D V p fun D' V' b p' => ASafeW semR app Q Sp D' V' (κ b) p' :=
  rSafeX_ghost_extra_iff hC

/-! ## The node `observe` -/

/-- **What an `observe` of the stage may read** (plan §9, 68; cas.md 8.2, item 9): the family is
kept when the cells are dropped.  It holds of a family of heaps, lifted; it fails of a family that
asks for a cell. -/
def NoCell {A : Type} [MulAction (FinPerm 𝔸) A] (𝓟 : SSA.Fam 𝔸 A (StW 𝔸 Fam)) : Prop :=
  ∀ (x : A) (w : StW 𝔸 Fam), w ∈ 𝓟.sat x → (w.1, emp) ∈ 𝓟.sat x

/-! ## The world -/

variable (𝔸 Fam) in
/-- The pool runs `machW`; safety is stated on `machWC`. -/
noncomputable def besideW : Beside (machW 𝔸 Fam) (machWC 𝔸 Fam) :=
  Beside.ghost (TyDen (Std.base 𝔸)) stW_w1 (besideC 𝔸 Fam) (eraseW Fam) (heapW 𝔸 Fam)

variable (semR app) in
/-- **The extension of the world for the atomic locations, with the ghost step**: the invariant of
`Protocols.atExt`.  A ghost step leaves the memory, so it keeps it. -/
noncomputable def atExtW : WExt (besideW 𝔸 Fam) (atFamW semR app) :=
  WExt.ghost (TyDen (Std.base 𝔸)) stW_w1 (Protocols.atExt semR app) (eraseW Fam) (heapW 𝔸 Fam)

variable (semR app) in
/-- **The world of the stage with the ghost step.** -/
abbrev AGoodW (Qm : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X) (Spm : RPostS 𝔸 (CMem 𝔸 Fam) Fml) :=
  Good (X := X) (besideW 𝔸 Fam) semR (atExtW semR app) Qm Spm

end Atomic

end RAV

end SSA
