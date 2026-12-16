module

public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/GhostMach.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# The machine of the stage with the ghost step (notes/concurrent/ra/cas.md 5.3, (R2))

A typed term of step 1 denotes a tree over the standard actions and the ghost operations, and the
machine of the stage (`Atomic.mach`) has no ghost step.  Here the machine of the stage is given
the ghost step of step 1, so that the pool of every typed term of step 1 is a pool of a machine of
the stage.

* `ghostStep`, `ghostMach El MR erase M₀`: **a machine with views `MR` over `S₁`, with the ghost
  step**: at `⟨.inl k, x⟩` the step of `MR`; at `⟨.inr γ, (𝓟, V)⟩` the ghost step of the machine
  of threads `M₀.withGhostT El` from `erase m`, through `ghostOut V m`.  It is `Over.stepT` with
  the machine with views and the erasure given apart, so `S₁` need not be the signature of `M₀`.
  `Over.machT_eq_ghostMach`: the machine of `RA/Ghost.lean` is the instance at `R.MR`, `R.erase`.
* `ghostMap El W f`: a map of signatures `f : S₁ → S₂`, with the identity on the ghost kinds;
  `ghostMap_retBij`, `ghostMap_inj`.
* `ghostMach_restrict`: the restriction of `ghostMach El MR erase M₀` along `ghostMap El W f` at
  views is `ghostMach El (f*MR) erase M₀`.  `ghostMach_restrict_ghostIncl`: its restriction to
  the actions of `S₁` is `MR`.
* `Over.ghostMach_actStep_ghost`, `Over.ghostMach_rstutters`: with the erasure of an `Over`, a
  ghost step at a view makes no name and leaves the view and the memory, and one that does not
  fault has an outcome (`RStutters`, `RA/Erase.lean`).
* `Atomic.machG 𝔸`: **the machine of the stage with the ghost step**, over `Atomic.gsig 𝔸`.
  `Atomic.inclG 𝔸`: the actions of step 1 and the ghost operations, in those of the stage and the
  ghost operations.  `Atomic.machG_restrict_inclG`: the restriction of `machG 𝔸` along `inclG 𝔸`
  is the RA machine of step 1 with the ghost step, `(overT 𝔸).MR`.
  `Atomic.machG_restrict_ghostIncl`: its restriction to the actions of the stage is
  `Atomic.mach 𝔸`.  `Atomic.machG_rstutters`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

/-! ## A machine with views, with the ghost step -/

section GhostMach

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ S₁ : ActSig.{0}} {Srt : Type}
  {El : Srt → Type} {W : Type} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Ret k)] [∀ k, Nominal 𝔸 (S₁.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]

variable (El) in
/-- The step of each action of `S₁` and of each ghost operation, at a view.  An action of `S₁` is
the step of `MR`.  A ghost step is run on the erased memory, on the machine of threads of `M₀`:
its outcomes `νB. (b, _)` are `νB. ((b, V), m)`, and it faults where the ghost step of the machine
of threads faults. -/
noncomputable def ghostStep (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) : (k : (ghostSig 𝔸 S₁ El W).Kind) →
    (ghostSig 𝔸 S₁ El W).Arg k × RA.View 𝔸 → Mem →
      Option (Set (Res 𝔸 (((ghostSig 𝔸 S₁ El W).Ret k × RA.View 𝔸) × Mem)))
  | .inl k, x, m => MR.step (⟨k, x⟩ : (S₁.withView 𝔸).Act) m
  | .inr γ, x, m =>
    ((M₀.withGhostTD16 El).step (⟨.inr γ, x.1⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m)).map
      (ghostOut (Y := GKind.Ret 𝔸 El γ) x.2 m)

variable (El) in
/-- **The machine with views `MR`, with the ghost step** of the machine of threads of `M₀` from
the erasure of the memory. -/
noncomputable def ghostMach (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) : Machine 𝔸 ((ghostSig 𝔸 S₁ El W).withView 𝔸) Mem where
  step a m := ghostStep El MR erase M₀ a.kind a.arg m

theorem ghostMach_step_inl (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) (k : S₁.Kind) (x : S₁.Arg k × RA.View 𝔸) (m : Mem) :
    (ghostMach El MR erase M₀).step (⟨.inl k, x⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m =
      MR.step (⟨k, x⟩ : (S₁.withView 𝔸).Act) m :=
  rfl

theorem ghostMach_step_inr (MR : Machine 𝔸 (S₁.withView 𝔸) Mem) (erase : Mem → W)
    (M₀ : Machine 𝔸 S₀ W) (γ : GKind Srt) (𝓟 : GKind.Arg 𝔸 El W γ) (V : RA.View 𝔸) (m : Mem) :
    (ghostMach El MR erase M₀).step
        (⟨.inr γ, (𝓟, V)⟩ : ((ghostSig 𝔸 S₁ El W).withView 𝔸).Act) m =
      ((M₀.withGhostTD16 El).step (⟨.inr γ, 𝓟⟩ : (ghostSig 𝔸 S₀ El W).Act) (erase m)).map
        (ghostOut V m) :=
  rfl

variable (𝔸 S₁ El W) in
/-- The ghost kinds of `S₁` with the ghost operations. -/
def IsGhostKind : (ghostSig 𝔸 S₁ El W).Kind → Prop
  | .inl _ => False
  | .inr _ => True

/-! ### A map of signatures, with the identity on the ghost kinds -/

section Map

variable {S₂ : ActSig.{0}} [∀ k, Nominal 𝔸 (S₁.Arg k)] [∀ k, Nominal 𝔸 (S₂.Arg k)]
  [∀ k, Nominal 𝔸 (S₂.Ret k)]

variable (El W) in
/-- The arguments along `ghostMap`. -/
def ghostMapArg (f : ActSig.Hom 𝔸 S₁ S₂) : (k : (ghostSig 𝔸 S₁ El W).Kind) →
    (ghostSig 𝔸 S₁ El W).Arg k → (ghostSig 𝔸 S₂ El W).Arg (Sum.map f.kind id k)
  | .inl k => f.arg k
  | .inr _ => fun a => a

variable (El W) in
/-- The results along `ghostMap`. -/
def ghostMapRet (f : ActSig.Hom 𝔸 S₁ S₂) : (k : (ghostSig 𝔸 S₁ El W).Kind) →
    (ghostSig 𝔸 S₂ El W).Ret (Sum.map f.kind id k) → (ghostSig 𝔸 S₁ El W).Ret k
  | .inl k => f.ret k
  | .inr _ => fun b => b

variable (El W) in
/-- **A map of signatures, with the identity on the ghost kinds.** -/
def ghostMap (f : ActSig.Hom 𝔸 S₁ S₂) :
    ActSig.Hom 𝔸 (ghostSig 𝔸 S₁ El W) (ghostSig 𝔸 S₂ El W) where
  kind := Sum.map f.kind id
  arg := ghostMapArg El W f
  ret := ghostMapRet El W f
  arg_smul := fun π k a => by
    rcases k with k | γ
    · exact f.arg_smul π k a
    · rfl
  ret_smul := fun π k b => by
    rcases k with k | γ
    · exact f.ret_smul π k b
    · rfl

end Map

end GhostMach

/-! ## The machine of the stage with the ghost step -/

namespace Atomic

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable (𝔸) in
/-- The actions of the stage and the ghost operations of the standard model. -/
abbrev gsig : ActSig.{0} := ghostSig 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)

variable (𝔸) in
/-- **The machine of the stage with the ghost step**: at an action of the stage the step of
`Atomic.mach 𝔸`; at a ghost kind the ghost step of step 1, that of the machine of threads of the
standard model from the erasure of the memory. -/
noncomputable def machG : Machine 𝔸 ((gsig 𝔸).withView 𝔸) (Mem 𝔸) :=
  ghostMach (TyDen (Std.base 𝔸)) (mach 𝔸) (over 𝔸).erase (Std.machD16 𝔸)

variable (𝔸) in
/-- The actions of step 1 and the ghost operations, in those of the stage and the ghost
operations: `inclA 𝔸`, with the identity on the ghost kinds. -/
abbrev inclG :
    ActSig.Hom 𝔸 (ghostSig 𝔸 (Std.asigD16 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)) (gsig 𝔸) :=
  ghostMap (TyDen (Std.base 𝔸)) (Heap 𝔸) (inclA 𝔸)

variable (𝔸) in
/-- The ghost kinds of the stage with the ghost operations. -/
abbrev IsGhost : (gsig 𝔸).Kind → Prop :=
  IsGhostKind 𝔸 (asig 𝔸) (TyDen (Std.base 𝔸)) (Heap 𝔸)

end Atomic

end RAV

end SSA
