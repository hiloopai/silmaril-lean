module

public import Silmaril.Logic.HOLLight.Semantics.Type
public import Silmaril.Semantics.Domain.ScottInduction

@[expose] public section

/-! # Domain interpretations of HOLCF

The class and definition laws follow Cpo, Cfun and Fixrec in Isabelle2026.
The independent interpretation uses the library's ω-cpos and continuous maps. -/

namespace Silmaril.Logic.Isabelle.Logics.HOLCF

open HOLLight OmegaCompletePartialOrder Semantics

universe u
variable {I D C : Type u}

/-- HOLCF's chain test compares consecutive elements. -/
def Ascending [LE D] (Y : ℕ → D) : Prop := ∀ n, Y n ≤ Y (n + 1)

/-- Cpo.cont requires the image of a chain to have the indicated lub.
Monotonicity is a consequence. -/
def Cont {A B : Type*} [OmegaCompletePartialOrder A] [PartialOrder B] (f : A → B) : Prop :=
  ∀ c : Chain A, IsLUB (Set.range (fun i => f (c i))) (f (ωSup c))

/-- The subset used in Cfun.cpodef, with the inherited pointwise order. -/
abbrev CFun (A B : Type*) [OmegaCompletePartialOrder A] [OmegaCompletePartialOrder B] :=
  {f : A → B // Cont f}

/-- Values of the monomorphic HOL symbols before imposing any class laws. -/
structure Operations (I D C : Type u) where
  zero : I
  suc : I → I
  below : D → D → Carrier.bool.{u}
  bottom : D
  lub : (I → D) → D
  cont : (D → D) → Carrier.bool.{u}
  adm : (D → Carrier.bool.{u}) → Carrier.bool.{u}
  rep : C → D → D
  abs : (D → D) → C
  iterate : C → D → I → D
  fix : C → D

/-- Class assumptions and defining equations. The first three laws
describe the natural number index up to renaming. -/
inductive Law
  | sucNeZero | sucInj | natInd
  | belowRefl | belowTrans | belowAntisym | minimal | cpo
  | contDef | admDef | repCont | repAbs | absRep
  | iterateZero | iterateSuc | fixDef
  deriving DecidableEq, Repr

/-- Theorems available as rules in the presentation. -/
inductive Rule
  | beta | mono | lubApp | fixCont | fixEq | fixLeastBelow | iterateBelowFix | fixInd
  deriving DecidableEq, Repr

namespace Operations

open Carrier (Truth)
variable (R : Operations I D C)

def le (x y : D) := Truth (R.below x y)
def chain (Y : I → D) := ∀ n, R.le (Y n) (Y (R.suc n))

/-- A lub is characterized by having precisely the upper bounds of the range. -/
def isLub (Y : I → D) (x : D) := ∀ z, (∀ i, R.le (Y i) z) ↔ R.le x z

def law : Law → Prop
  | .sucNeZero => ∀ i, R.suc i ≠ R.zero
  | .sucInj => ∀ i j, R.suc i = R.suc j → i = j
  | .natInd => ∀ P : I → Carrier.bool.{u}, Truth (P R.zero) →
      (∀ i, Truth (P i) → Truth (P (R.suc i))) → ∀ i, Truth (P i)
  | .belowRefl => ∀ x, R.le x x
  | .belowTrans => ∀ x y z, R.le x y → R.le y z → R.le x z
  | .belowAntisym => ∀ x y, R.le x y → R.le y x → x = y
  | .minimal => ∀ x, R.le R.bottom x
  | .cpo => ∀ Y, R.chain Y → R.isLub Y (R.lub Y)
  | .contDef => ∀ f, Truth (R.cont f) ↔
      ∀ Y, R.chain Y → R.isLub (fun i => f (Y i)) (f (R.lub Y))
  | .admDef => ∀ P, Truth (R.adm P) ↔
      ∀ Y, R.chain Y → (∀ i, Truth (P (Y i))) → Truth (P (R.lub Y))
  | .repCont => ∀ F, Truth (R.cont (R.rep F))
  | .repAbs => ∀ f, Truth (R.cont f) → R.rep (R.abs f) = f
  | .absRep => ∀ F, R.abs (R.rep F) = F
  | .iterateZero => ∀ F x, R.iterate F x R.zero = x
  | .iterateSuc => ∀ F x i, R.iterate F x (R.suc i) = R.rep F (R.iterate F x i)
  | .fixDef => ∀ F, R.fix F = R.lub (R.iterate F R.bottom)

/-- The pointwise order and pointwise supremum of Cfun.thy. -/
def mapChain (Fs : I → C) := ∀ i x, R.le (R.rep (Fs i) x) (R.rep (Fs (R.suc i)) x)
def mapLub (Fs : I → C) := R.abs (fun x => R.lub (fun i => R.rep (Fs i) x))

def rule : Rule → Prop
  | .beta => ∀ f x, Truth (R.cont f) → R.rep (R.abs f) x = f x
  | .mono => ∀ F x y, R.le x y → R.le (R.rep F x) (R.rep F y)
  | .lubApp => ∀ Fs Y, R.mapChain Fs → R.chain Y →
      R.lub (fun i => R.rep (Fs i) (Y i)) = R.rep (R.mapLub Fs) (R.lub Y)
  | .fixCont => ∀ Fs, R.mapChain Fs → R.fix (R.mapLub Fs) = R.lub (fun i => R.fix (Fs i))
  | .fixEq => ∀ F, R.fix F = R.rep F (R.fix F)
  | .fixLeastBelow => ∀ F x, R.le (R.rep F x) x → R.le (R.fix F) x
  | .iterateBelowFix => ∀ F i, R.le (R.iterate F R.bottom i) (R.fix F)
  | .fixInd => ∀ F P, Truth (R.adm P) → Truth (P R.bottom) →
      (∀ x, Truth (P x) → Truth (P (R.rep F x))) → Truth (P (R.fix F))

end Operations

/-- A representation in the existing native structures. Unspecified values of
the total HOL functions off the chain/continuous subsets remain free. -/
structure Representation (R : Operations I D C) where
  [cpo : OmegaCompletePartialOrder D]
  [pointed : OrderBot D]
  index : ℕ ≃ I
  maps : C ≃ (D →𝒄 D)
  zero : index 0 = R.zero
  suc : ∀ n, index (n + 1) = R.suc (index n)
  below : ∀ x y, R.le x y ↔ x ≤ y
  bottom : R.bottom = ⊥
  lub : ∀ c : Chain D, R.lub (fun i => c (index.symm i)) = ωSup c
  cont : ∀ f, Carrier.Truth (R.cont f) ↔ ωScottContinuous f
  adm : ∀ P, Carrier.Truth (R.adm P) ↔ Domain.ChainClosed {x | Carrier.Truth (P x)}
  rep : ∀ F, R.rep F = ⇑(maps F)
  abs : ∀ g : D →𝒄 D, R.abs g = maps.symm g
  iterate : ∀ F x n, R.iterate F x (index n) = (maps F)^[n] x
  fix : ∀ F, R.fix F = Domain.fixHom (maps F)

/-- Expand a pointed ω-cpo. The fallback values make HOL operations total. -/
noncomputable def standard (D : Type u) [OmegaCompletePartialOrder D] [OrderBot D] :
    Operations Carrier.ind.{u} D (D →𝒄 D) := by
  classical
  exact {
    zero := ⟨0⟩, suc := fun i => ⟨i.down + 1⟩
    below := fun x y => Carrier.ofProp (x ≤ y), bottom := ⊥
    lub := fun Y => if h : Monotone (fun n => Y ⟨n⟩) then ωSup ⟨⟨_, h⟩⟩ else ⊥
    cont := fun f => Carrier.ofProp (ωScottContinuous f)
    adm := fun P => Carrier.ofProp (Domain.ChainClosed {x | Carrier.Truth (P x)})
    rep := fun F => F
    abs := fun f => if h : ωScottContinuous f then ContinuousHom.ofFun f h else ⊥
    iterate := fun F x i => F^[i.down] x
    fix := Domain.fixHom }

end Silmaril.Logic.Isabelle.Logics.HOLCF
