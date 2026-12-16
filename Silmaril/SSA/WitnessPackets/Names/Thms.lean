module

public import Silmaril.SSA.WitnessPackets.Names.Defs
public import Silmaril.SSA.WitnessPackets.Thms
import Silmaril.Proofs.SSA.WitnessPackets.Basis
import Silmaril.Proofs.SSA.WitnessPackets.Bound
import Silmaril.Proofs.SSA.WitnessPackets.Names
import Silmaril.Proofs.SSA.WitnessPackets.Orbits

/-! # Hiding a witness using one spare address per missing argument name -/

public section

namespace SSA.WitnessPackets

open Ref Nom SSA.Std HeapTypicality RecordSaturation RecordBasis BaseRuleRepair

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {A Y : sig.Ty} {L : LTyR (model N) Γ l} {P : Assn (model N) (A :: Y :: Γ)}
  {φ : Fx} {t u : RTm (model N) Γ l (.lab (.arr A))}

/-- Keep the argument sort and its alias pattern. Rename the missing
names and store the inverse renaming in a finite ghost heap. -/
theorem packet_of_spare (h : SpareNames P) : ∃ q : Packet N Γ A A, q.Covers P :=
  Proofs.packet_of_spare h

/-- The input test for this construction can be made on minimal heaps alone. -/
theorem spare_iff_basis :
    SpareNames P ↔ ∀ γ x w, w ∈ (basis (hidden P)).sat (γ, x) → Supplies P γ x w :=
  Proofs.spare_iff_basis

/-- Exact finite list of tests at a fixed input. Only the set of
external pointers used as keys matters, up to permutation. -/
theorem supplies_iff_orbits {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N} :
    Supplies P γ x w ↔ OrbitTest P γ x w :=
  Proofs.supplies_iff_orbits

/-- With no external pointers, one admissible witness with enough
names outside the whole input support suffices, and is necessary for
this key test. There is no upper bound on the size of the argument. -/
theorem supplies_iff_count {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}
    (empty : externalNames γ x w = ∅) :
    Supplies P γ x w ↔ ∃ y, w ∈ P.sat ((γ, y), x) ∧
      missing γ x ≤ (supp (𝔸 := N) y \ supp ((γ, x), w)).card :=
  Proofs.supplies_iff_count empty

/-- All terms and derivations of the original five-contract system are allowed. -/
theorem ex_of_spare (h : SpareNames P)
    (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (specs N) (effects N) L t u (.arr A (hidden P) φ) :=
  let ⟨_, c⟩ := packet_of_spare h
  ex_arrow c d

/-- Choose between direct visibility and spare keys per environment and
argument. Only minimal heaps of the union over witnesses are tested. -/
theorem ex_of_basis (c : InputCover P)
    (d : TypedEquation (specs N) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (specs N) (effects N) L t u (.arr A (hidden P) φ) :=
  Proofs.ex_of_basis c d

/-- Any covering packet, with an arbitrary key sort, requires either
visibility on every minimal footprint or the ability to expose any one
candidate address on every such footprint. -/
theorem packet_bound {Z : sig.Ty} {q : Packet N Γ A Z} (c : q.Covers P)
    (γ : (model N).env Γ) (x : (model N).ty A) :
    let B := (basis (hidden P)).sat (γ, x)
    B ⊆ (hidden (visible P)).sat (γ, x) ∨
      ∀ w ∈ B, ∀ k ∉ supp (γ, x) ∪ w.dom, ∃ y, k ∈ supp (𝔸 := N) y ∧ w ∈ P.sat ((γ, y), x) :=
  Proofs.packet_bound c γ x

/-- With at most one missing name per admitted argument, no alternative
packet can extend the input test. Other derivations may still hide the witness. -/
theorem inputCover_of_one {Z : sig.Ty} {q : Packet N Γ A Z} (c : q.Covers P)
    (n : ∀ γ x, ((hidden P).sat (γ, x)).Nonempty → missing γ x ≤ 1) : InputCover P :=
  Proofs.inputCover_of_one c n

/-- A failure of the unrestricted rule must have a single-entry, single-exit
instance failing both tests at the same environment and argument. The minimal
heaps causing the two failures need not agree. -/
theorem base_obstruction (h : ∃ Γ Y, ExFailure N Γ Y) :
    ∃ (Γ : Ctx sig) (b : SBase) (C A : sig.Ty)
      (t u : RTm (model N) Γ (.arr C) (.lab (.arr A))) (P : Assn (model N) (A :: .base b :: Γ)),
      let L := LTyR.arr (I := model N) (Γ := Γ) C .top .one
      let B := LTyR.arr A P .none
      Upward B ∧ Der (specs N) (effects N) (.eqLab L.wk t.wk u.wk B) ∧
        ¬ Der (specs N) (effects N) (.eqLab L t u B.ex) ∧ ¬ InputCover P :=
  Proofs.base_obstruction h

end SSA.WitnessPackets
