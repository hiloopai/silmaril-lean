module

public import Silmaril.SSA.ResourceLaws.Rules.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.ResourceLaws.Derivation.Thms

import Silmaril.Proofs.SSA.ResourceLaws.Write

/-! Neel Krishnaswami's λ_lab with assertions, base §§3.8 and 4.8.
Standard cells, including pointer payloads. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Machine Ref SSA.Std BaseStructure
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
  (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))

/-- Removing any cell at the given key makes room for its new contents. -/
theorem cell_room : (ptAny (𝔸 := 𝔸) l).Room ((pt l v).wk (A := .unit)) :=
  Proofs.cell_room l v

/-- A fresh key always admits a new cell, even with a name-valued payload. -/
theorem fresh_room : ((pt (𝔸 := 𝔸) (.var .z) v.wk).wk (A := .unit)).AvailNu :=
  Proofs.fresh_room v

/-- The unconstrained cell family permits this heap as a predicate, but the
step cannot produce the pointer as a free name if the family does not name it. -/
theorem private_pointer (a b : 𝔸) (hne : a ≠ b) :
    Heap.single a (.name b) ∈ (ptAnyF a).sat PUnit.unit ∧
    Res.mk ∅ (PUnit.unit, Heap.single a (.name b)) ∉ inhaleSet (ptAnyF a) emp :=
  Proofs.private_pointer a b hne

variable (γ : (model 𝔸).env Γ) {X : Type} [Nominal 𝔸 X] {t : Finset 𝔸} {r : (model 𝔸).T X}

/-- Fixed-frame write is exhale followed by exact refill before any supported tail. -/
theorem write_refill (hr : Supports (↑t : Set 𝔸) r) :
    (model 𝔸).M.Agree
      (((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val v γ)).bind fun _ => r)
      (((model 𝔸).exhale .unit ((ptAny l).wk.fam γ)).bind fun _ =>
        ((model 𝔸).inhale .unit ((pt l v).wk.fam γ)).bind fun _ => r) ((ptAny l).sat γ) :=
  Proofs.write_refill l v γ hr

/-- Overwriting the very cell havocked erases all possible refill choices. -/
theorem havoc_write (hr : Supports (↑t : Set 𝔸) r) :
    let c := ((model 𝔸).act SEOp.write ((model 𝔸).val l γ, (model 𝔸).val v γ)).bind fun _ => r
    (model 𝔸).M.Agree (((model 𝔸).havocT ((ptAny l).wk.fam γ)).bind fun _ => c) c
      ((ptAny l).sat γ) :=
  Proofs.havoc_write l v γ hr

variable (sg : Specs (model 𝔸))

/-- The total refill rule types a cell update and its continuation.
Global availability of the new cell is not required. -/
theorem derive_refill {k : sig.LTy} {L : LTyR (model 𝔸) Γ k} {F : Assn (model 𝔸) Γ}
    {u : RTm (model 𝔸) Γ k .reg} {ε : Fx}
    (d : Der sg (HeapTypicality.effects 𝔸) (.reg .tot L u ((pt l v).star F) ε)) :
    Der sg (HeapTypicality.effects 𝔸)
      (.reg .tot L (.exhale .unit (ptAny l).wk (.inhale .unit (pt l v).wk.wk u.wk.wk))
        ((ptAny l).star F) (Fx.detNb.both (Fx.none.both ε))) :=
  Proofs.derive_refill l v sg d

/-- A total new/inhale program returns the chosen address and owns the specified cell. -/
theorem derive_fresh :
    Der sg (HeapTypicality.effects 𝔸)
      (.reg .tot (.arr (.base SBase.loc) (pt (.var .z) v.wk) Fx.one)
        (.new (.inhale .unit (pt (.var .z) v.wk).wk (RTm.exit (.var (.s .z))))) .emp
        (Fx.detNb.both (Fx.none.both Fx.one))) :=
  Proofs.derive_fresh v sg

end SSA.ResourceLaws
