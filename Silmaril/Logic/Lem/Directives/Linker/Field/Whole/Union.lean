module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Check
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Read
public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Field.Whole.Union

/-! # Field assignments in a union with ordinary directive readers -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Union
open Core Elaboration
open Reconstruction.Whole (Contract Covered InstallReaderAt)

variable {t : Surface.Target} {w v : World} {s : Scope} {d : Surface.Decl} {pub : Publication}
    {f : Extension w v} {P : Reconstruction.Whole.Profile}

/-- Even when a field and an ordinary function share a name and token,
the function policy cannot justify the field declaration. -/
theorem disjoint (form : IsDirective d.val) {plan} :
    ¬ Linker.Whole.contract t P f s d pub plan :=
  fun ⟨_, _, rule, _⟩ => Proofs.header rule form

variable {C : Contract} {L : Contract.Law (Linker.Whole.contract t P)} {K : Contract.Law C}

/-- A mixed reader must use the other component's exact plan and trees. -/
theorem matches_iff (form : IsDirective d.val)
    (x : Reconstruction.Whole.Installation (Contract.union (Linker.Whole.contract t P) C) f s d pub) :
    Contract.Law.union L K x ↔ ∃ y : Reconstruction.Whole.Installation C f s d pub, y.right = x ∧ K y :=
  or_iff_right (fun ⟨y, _⟩ => disjoint form y.authorized)

theorem covered_iff (form : IsDirective d.val) :
    Covered (Contract.union (Linker.Whole.contract t P) C) f s d pub ↔ Covered C f s d pub :=
  ⟨fun ⟨q, h, ok⟩ => ⟨q, h.resolve_left (disjoint form), ok⟩,
    fun ⟨q, h, ok⟩ => ⟨q, .inr h, ok⟩⟩

/-- For the two directive components in a Standard link, the assignment
criterion is necessary and sufficient. -/
theorem covered_iff_supplied (a : Standard.Prepared t) (A : Assignment) (hr : w.rules = some a.rules)
    (form : IsDirective d.val) (auth : Reconstruction.Authorized w v s d pub) :
    Covered (Contract.union (Linker.Whole.contract t P) (contract a.groups t A)) f s d pub ↔
      Supplied a.groups t A w s d.val pub :=
  (covered_iff form).trans (Whole.covered_iff_supplied a f hr form auth)

/-- This includes the built-in reader with its Boolean and combinator quotations. -/
theorem general_declines (form : IsDirective d.val) {r D} (g : InstallReaderAt L r D)
    (hr : w.rules = r) (hd : w.types = D) (i : CheckedInstallation w s d pub) :
    g hr hd i = none := by
  cases g hr hd i with
  | none => rfl
  | some h => obtain ⟨x, _⟩ := h.down; exact (disjoint form x.authorized).elim

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Union
