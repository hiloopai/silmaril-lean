module

public import Silmaril.SSA.Krishnaswami76b54c82.Thread.PoolLazyS4K.Defs
public import Silmaril.SSA.Krishnaswami7f394f5c.Thread.PoolLazyS4Inv.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Defs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridge.Defs
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Defs

/-! One lock for the historical S4 stage invariant at `76b54c82`.
The SC heap machine is paired with a custom singleton formula interpretation.
`newAt` and `newInv` use the released correction at `7f394f5c`.

Independent proof work on Neel Krishnaswami’s SSA-v2.
See `docs/ssa/ssa-v2/comparisons/stage-self-lock.md` and `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.StageSelfLock
open Nom Pool SepAlg V76b54c82.SC.Pool
open scoped Pointwise ProdAlg
open V2a3fbcd1.SC.Pool (LzSt)
open V4648594c.SC.Pool (BkGh)
open SC.Pool (LibSt)

universe u

/-- Every lock entry, if present, is held. -/
def AllHeld {𝔸 W Fml : Type u} (T : Tbl 𝔸 W Fml) : Prop :=
  ∀ n e, T.lk.val n = some e → e.2.isHeld = true

/-- The ordinary heap is empty in the displayed parts. Formulas and atoms are natural numbers. -/
abbrev W := Heap ℕ
abbrev M := (Designated.SC.Std.model ℕ).Mt
abbrev S := (Designated.SC.Std.model ℕ).sig
abbrev P := Part ℕ W ℕ
/-- Use the same product instance as the nominal algebra in all the join tests. -/
abbrev partSA : SepAlg P := (inferInstance : NomSepAlg ℕ P).toSepAlg
attribute [local instance] partSA
abbrev C := Cfg ℕ S W ℕ
abbrev T := Tree (thrSigF ℕ ℕ S).R
abbrev A := Unit ⊕ Unit
abbrev Z := Unit ⊕ A
/-- Known names include the lock 0 and the distinct thread 1. -/
abbrev D : Finset ℕ := {0, 1}

/-- A quarter share with specified held bit and formula. -/
def quarter (b : Bool) (n : ℕ) : LCell ℕ := ⟨1 / 4, b, n, by norm_num, by norm_num⟩
def three : LCell ℕ := ⟨3 / 4, false, 0, by norm_num, by norm_num⟩
abbrev qr (b : Bool := false) : P := cell W 0 (quarter b 0)
abbrev half (b : Bool) : P := cell W 0 (halfCell b 0)
/-- The real rest and observer together retain three unheld quarters. -/
abbrev after : P := cell W 0 three
abbrev allC (b : Bool) : P := cell W 0 (LCell.full b 0)

/-- Formula n describes exactly a quarter of its own nonheld cell. -/
def sem (n : ℕ) : Set P := {cell W n (quarter false n)}

/-- A still observer owns the unheld half throughout. -/
abbrev E := Pool.Env.still Unit (half false)
abbrev F : E.Q → Prop := fun _ => False
/-- On feedback the body keeps its held half. The two loop bodies are identical. -/
abbrev J : Finset ℕ → Set (A × P) := fun _ => {v | v.2 = half true}
abbrev startA : A := .inl ()
abbrev nextZ : Z := .inr (.inr ())
/-- The first round returns on the right. The continuation releases lock 0 and exits. -/
def body : A → T Z
  | .inl _ => Tree.ret nextZ
  | .inr _ => releaseN 0 (Tree.ret (.inl ()))
abbrev releasing : T Unit := releaseN 0 (Tree.ret ())
abbrev τ : Z → Z := Sum.map id id

/-- Resumption requires the exact continuation of this body. -/
abbrev Rs (z : Z) (_ : P) (u : T Unit) : Prop := u = Tree.go body z

/-- The round postcondition is independent of the knowledge index. -/
abbrev Jr (z : Z) (p : P) : Prop := (z, p) ∈ sumPost Set.univ (J D)

abbrev L := Ve2a996fe.SC.Pool.Env.lazyOf M sem E D Rs F
abbrev R := Vc314fd3e.SC.Pool.Env.goOn M sem E F (Tree.go body)
abbrev Lib := SC.Pool.Env.liberal M sem E F

abbrev Tb := Tbl ℕ W ℕ
abbrev held : Tb := heldTbl 0 0
abbrev freed : Tb := ⟨FMap.single 0 (0, .free (qr false)), FMap.empty⟩
abbrev noneC {Y : Type} (tb : Tb) : C Y := ⟨tb, FMap.empty, FMap.empty, FMap.empty, emp⟩
abbrev lib : LibSt ℕ S W ℕ Unit E.Q := LibSt.start S Unit (half false) ()
abbrev X := LzSt ℕ S W ℕ Unit (LibSt ℕ S W ℕ Unit E.Q)
abbrev clean (p : C Unit) (g : P) : X := ⟨p, g, lib, ∅, ∅, [], D, emp⟩
/-- Empty rest at stage entry. -/
abbrev x0 := clean (noneC Tbl.nil) (half false)
abbrev live := Cfg.one Tbl.nil 1 releasing (half true) none
/-- The resumed loop is now a rest thread, poised to release. -/
abbrev x1 := clean live (allC true)
abbrev done (tb : Tb) : C Unit := Cfg.one tb 1 (Tree.ret ()) (qr false) none
/-- The rest retained a free copy with one quarter deposited and one still in thread 1. -/
abbrev x2 := clean (done freed) (allC false)
/-- Initial real and lazy round. -/
abbrev σ0 : C Z := Cfg.one held 1 (body startA) (half true) none
/-- The round has returned to the outbox. -/
abbrev σ1 : C Z := Cfg.oneRet held 1 nextZ (half true) none
/-- After resumption the round has no thread. Its lock is still held. -/
abbrev σ2 : C Z := noneC held
/-- Only the real round changes its table on this matching pair of moves. -/
abbrev σ3 : C Z := noneC freed
/-- The three real environment states correspond to x0, x1 and x2. -/
abbrev q0 : R.Q := (noneC Tbl.nil, half false, lib)
abbrev q1 : R.Q := (live, allC true, lib)
abbrev q2 : R.Q := (done Tbl.nil, after, lib)
abbrev gh : BkGh ℕ := ⟨∅⟩
abbrev real (σ : C Z) (q : R.Q) := (D, σ, q)
abbrev lazyS (σ : C Z) (x : X) := (D, σ, (Sum.inl x : L.Q))
/-- Historical strong relation at identity permutation and empty prefix. -/
abbrev oldAt (σ : C Z) (q : R.Q) (ξ : C Z) (x : X) :=
  FwdAt M sem E Heap.dom D Rs F τ (Tree.go body) 1 [] gh x (real σ q) (lazyS ξ x)
abbrev oldInv (σ : C Z) (q : R.Q) (ξ : C Z) (x : X) :=
  S4Inv M sem E Heap.dom D Rs F Jr J body body id D 1 [] x (real σ q) (lazyS ξ x)

abbrev cont : MvLbl ℕ W ℕ Z := .cont 1 nextZ (half true) none
abbrev rel : MvLbl ℕ W ℕ Z := .node (.release 0 (qr false))

/-- Released strong relation at the same indices. -/
abbrev newAt (σ : C Z) (q : R.Q) (ξ : C Z) (x : X) :=
  V7f394f5c.SC.Pool.FwdAt M sem E Heap.dom D Rs F τ (Tree.go body) 1 [] gh x (real σ q) (lazyS ξ x)
abbrev newInv (σ : C Z) (q : R.Q) (ξ : C Z) (x : X) :=
  V7f394f5c.SC.Pool.S4Inv M sem E Heap.dom D Rs F Jr J body body id D 1 [] x (real σ q) (lazyS ξ x)

end SSA.StageSelfLock
