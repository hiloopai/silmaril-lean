module

public import Silmaril.Machine.ArchFragment.Codec.Defs
import Silmaril.Proofs.Machine.ArchFragment.Codec.Tuple

/-!
# Laws for generic architecture-fragment codecs
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

universe u v w

namespace Registers

variable {Reg : Type u} {Value : Reg → Type v} {S T U : Reg → Bool}

@[simp] theorem restrict_refl (h : RegisterSubset S S) (x : Registers Reg Value S) :
    restrict h x = x := by
  funext r
  rfl

theorem subset_trans (hst : RegisterSubset S T) (htu : RegisterSubset T U) :
    RegisterSubset S U := by
  intro r hs
  exact htu r (hst r hs)

theorem restrict_trans (hst : RegisterSubset S T) (htu : RegisterSubset T U)
    (x : Registers Reg Value U) :
    restrict hst (restrict htu x) = restrict (subset_trans hst htu) x := by
  funext r
  rfl

end Registers

namespace PartialRepr

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

/-- The representation is characterized by its relation. -/
theorem repr_iff [PartialRepr Ty Regs] (x : Ty) (r : Regs) :
    PartialRepr.repr? x = some r ↔ SimplyRepresented.related x r := by
  constructor
  · exact PartialRepr.sound x r
  · exact PartialRepr.complete x r

end PartialRepr

namespace TotalRepr

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

theorem repr_iff [TotalRepr Ty Regs] (x : Ty) (r : Regs) :
    TotalRepr.repr x = r ↔ SimplyRepresented.related x r := by
  constructor
  · exact TotalRepr.sound x r
  · exact TotalRepr.complete x r

end TotalRepr

namespace PartialParse

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

theorem parse_iff [PartialParse Ty Regs] (r : Regs) (x : Ty) :
    PartialParse.parse? r = some x ↔ SimplyRepresented.related x r := by
  constructor
  · exact PartialParse.sound r x
  · exact PartialParse.complete r x

end PartialParse

namespace TotalParse

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

theorem parse_iff [TotalParse Ty Regs] (r : Regs) (x : Ty) :
    TotalParse.parse r = x ↔ SimplyRepresented.related x r := by
  constructor
  · exact TotalParse.sound r x
  · exact TotalParse.complete r x

end TotalParse

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

@[simp] theorem parse_repr [TotalParse Ty Regs] [TotalRepr Ty Regs] (x : Ty) :
    TotalParse.parse (TotalRepr.repr x : Regs) = x :=
  TotalParse.complete _ _ (TotalRepr.sound _ _ rfl)

@[simp] theorem repr_parse [TotalParse Ty Regs] [TotalRepr Ty Regs] (r : Regs) :
    TotalRepr.repr (TotalParse.parse r : Ty) = r :=
  TotalRepr.complete _ _ (TotalParse.sound _ _ rfl)

/-- A partial encoder on the original domain. Failure to satisfy the
additional predicate prevents representation even for a lossless base codec. -/
def checkedRepr [PartialRepr Ty Regs] (P : Ty → Prop) [DecidablePred P] (x : Ty) :
    Option Regs :=
  if P x then PartialRepr.repr? x else none

theorem checkedRepr_iff [PartialRepr Ty Regs] (P : Ty → Prop) [DecidablePred P]
    (x : Ty) (r : Regs) :
    checkedRepr P x = some r ↔ SimplyRepresented.refine P x r := by
  by_cases h : P x <;> simp [checkedRepr, SimplyRepresented.refine, h, PartialRepr.repr_iff]

abbrev PartialRepr.guard [PartialRepr Ty Regs] (P : Ty → Prop) [DecidablePred P] :
    @PartialRepr Ty Regs ⟨SimplyRepresented.refine P⟩ :=
  @PartialRepr.mk Ty Regs ⟨SimplyRepresented.refine P⟩ (checkedRepr P)
    (fun x r => (checkedRepr_iff P x r).mp) (fun x r => (checkedRepr_iff P x r).mpr)

theorem checkedParse_iff [PartialParse Ty Regs] (P : Ty → Prop) [DecidablePred P]
    (r : Regs) (x : Subtype P) :
    checkedParse P r = some x ↔ PartialParse.parse? r = some x.val :=
  Silmaril.Proofs.Machine.ArchFragment.Codec.checkedParse_iff P r x

instance (P : Ty → Prop) [DecidablePred P] [PartialParse Ty Regs] : PartialParse (Subtype P) Regs where
  parse? := checkedParse P
  sound r x h := PartialParse.sound r x.val ((checkedParse_iff P r x).mp h)
  complete r x h := (checkedParse_iff P r x).mpr (PartialParse.complete r x.val h)

namespace Registers

variable {R : Type} [DecidableEq R] {V : R → Type}

theorem uncons_cons (k : R) (ks : List R) (hk : k ∉ ks)
    (x : V k × Registers R V (names ks)) : uncons k ks (cons k ks x) = x :=
  Silmaril.Proofs.Machine.ArchFragment.Codec.uncons_cons k ks hk x

theorem cons_uncons (k : R) (ks : List R) (x : Registers R V (names (k :: ks))) :
    cons k ks (uncons k ks x) = x :=
  Silmaril.Proofs.Machine.ArchFragment.Codec.cons_uncons k ks x

/-- Distinct names let every tuple inhabit exactly one observation and conversely.
This says nothing about joint realizability if two names alias the same cell. -/
def tupleEquiv (V : R → Type) : (ks : List R) → ks.Nodup → Tuple V ks ≃ Registers R V (names ks)
  | [], _ =>
    { toFun := fun _ r => False.elim (by simpa [names] using r.property)
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun r => False.elim (by simpa [names] using r.property) }
  | k :: ks, h =>
    ((Equiv.refl (V k)).prodCongr (tupleEquiv V ks (List.nodup_cons.mp h).2)).trans
      ⟨cons k ks, uncons k ks, uncons_cons k ks (List.nodup_cons.mp h).1, cons_uncons k ks⟩

end Registers
end Silmaril.Machine.ArchFragment
