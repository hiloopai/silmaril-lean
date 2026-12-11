module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Check
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Printed.Machine.Pairs

/-! # Agreement of the two sides of a Machine_word comparison -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
  (c : Linked.Certificate d) {a : Ty 0}

theorem OperandsMatch.equal {q p} (x : OperandsMatch d c q p) : eval d q = value d c p :=
  Proofs.operand_eq d c x

theorem Paired.equal {q p} (z : Paired d c q p) : eval d q = value d c p :=
  Proofs.paired_eq d c z

theorem Match.value {d : Standard.Linked t ss} {c : Linked.Certificate d} {k xs} (x : Match d c k xs) : Machine.value d c x.printed = x.source.claim.run :=
  (reduced_eq d c _).symm.trans ((x.operands.equal d c).symm.trans ((beta_eq d _).trans (Observations.run_eq d _)))

/-- The operand decomposition of the linked equality is unique. -/
theorem fieldOperands {q p z} (f : Field d q z)
    (x : OperandsMatch d c (Directives.Linker.beta q.term) p) :
    ∃ w : val d x.arg = BitVec 16,
      cast w (value d c x.printed.lhs) = z ∧ cast w (value d c x.printed.rhs) = z :=
  Proofs.fieldOperands d c f x

theorem reassembled {q p} (f : Field d q 1234#16)
    (x : OperandsMatch d c (Directives.Linker.beta q.term) p) :
    ∃ w : val d x.arg = BitVec 16, ∀ b : Backend,
      cast w (value d c x.printed.lhs) = reassemble b 1234#16 := by
  obtain ⟨w, l, _⟩ := fieldOperands d c f x
  exact ⟨w, fun b => l.trans (reassemble_eq b _).symm⟩

theorem inserted {q p} (f : Field d q 1106#16)
    (x : OperandsMatch d c (Directives.Linker.beta q.term) p) :
    ∃ w : val d x.arg = BitVec 16, ∀ b : Backend,
      cast w (value d c x.printed.lhs) = b.update 1234#16 1 8 41#8 := by
  obtain ⟨w, l, _⟩ := fieldOperands d c f x
  exact ⟨w, fun b => l.trans (update_eq b).symm⟩

theorem ordered {rd rows} (ok : (check d c rd rows).isOk) :
    Order.Ordered d "Machine_word" (Verified d c) rows := by
  cases h : check d c rd rows with
  | error _ => rw [h] at ok; cases ok
  | ok v => exact v.down

variable {d c} {k : String} {xs : Fields} (m : Match d c k xs)

theorem Match.origin : Machine.value d c m.printed = true ↔
    @Term.value _ m.source.claim.origin.types _ _ m.source.claim.origin.runtime m.source.claim.checked.term Fin.elim0 = true :=
  ((congrArg (· = true) m.value).to_iff).trans m.source.holds_iff

open HOL4.FromLem in
theorem Match.hol4 {h : Standard.Linked .hol ss} {c} (m : Match h c k xs)
    {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (g : Globals B (F h) S 0) (K : HOL4.KernelModel O)
    (std : @HOL4.FromLem.Standard _ (D h) B K.families)
    (ok : OnUses (Globals.AgreesAt g (model h c) (K.restrict S) Fin.elim0) m.printed) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) g m.printed (fun i => i.elim0)).lower ↔ m.source.Holds := by
  have v := eq_of_heq (Numbers.Emitted.ground_eq _ _ _ _ std ok)
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (v.trans m.value)))

universe u
theorem Match.isabelle {i : Standard.Linked .isabelle ss} {c} (m : Match i c k xs)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame m.printed).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame m.printed).binding (model i c) Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits m.printed).sentence ↔ m.source.Holds :=
  (ToIsabelle.represented_valid m.printed.close _ Fin.elim0 N R).trans
    ⟨fun h => m.value.symm.trans (h _), fun h env => by
      rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact m.value.trans h⟩

theorem Match.identifies (q : Shallow.NamedObligation d.development ["Machine_word", k])
    (keys : (d.development.obligations.map (·.key)).Nodup) :
    q.claim = m.source.claim.obligation :=
  Linked.sameClaim d keys q (d.development.obligation_mem (List.mem_of_find?_eq_some m.source.found)) m.source.key_eq

theorem Match.holds_iff (q : Shallow.NamedObligation d.development ["Machine_word", k])
    (keys : (d.development.obligations.map (·.key)).Nodup) :
    Machine.value d c m.printed = true ↔ q.Holds := by
  rw [m.value, Shallow.NamedObligation.Holds, m.identifies q keys]
  exact (Development.concrete_iff m.source.claim).symm

/-- A success covers every selected source occurrence with its full
expression, a re-rendering of the native row and a proof of truth. -/
theorem selected {rd rows ts n b} (ok : (check d c rd rows).isOk)
    (src : InSources d.source.inputs ["Machine_word"] (.claim .assertion ts n b))
    (sel : Elaboration.selected t (claimTargets .assertion ts)) :
    ∃ xs ∈ rows, ∃ m : Match d c n.val xs, m.source.claim.source = b ∧ Machine.value d c m.printed = true := by
  obtain ⟨row, mem, ⟨o, yes⟩, original⟩ := Order.selected (ordered d c ok) src sel
  exact ⟨row, mem, o, original o.source, o.value.trans yes⟩

theorem cross_target {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss}
    {a b xs ys types} (p : Match h a k xs) (q : Match i b k ys)
    (l : (h.development.obligations.map (·.key)).Nodup) (r : (i.development.obligations.map (·.key)).Nodup)
    (pair : Agreement.Selected.Match h i types ["Machine_word", k]) :
    Machine.value h a p.printed = Machine.value i b q.printed :=
  Bool.eq_iff_iff.mpr ((p.holds_iff pair.left l).trans (pair.holds_iff.trans (q.holds_iff pair.right r).symm))

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
