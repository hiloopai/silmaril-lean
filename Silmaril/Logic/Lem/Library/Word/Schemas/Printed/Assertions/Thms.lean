module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Batch
public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Coverage
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Alignment

/-! # Source and target satisfaction for checked Word assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields)
variable {ss : Sources} {t : Surface.Target} {d : Standard.Linked t ss}
variable {a : Ty 0} {c : Linked.Certificate d} {C : Linked.Ctors d c.shapes} {xs : Fields} {k : String}

theorem mono_eq {k} (u : Export (world d) k ⟨0, a⟩) : eval d (mono u) = Observations.M d _ u.val Fin.elim0 := by
  let _ := D d
  unfold eval mono Term.value; exact eq_of_heq (Ref.eval_term _ _ _ _ _)

theorem fixed32 (o : BitOp) (u job) :
    model d c C _ (.role (.fixed false o u job)) Fin.elim0 =
      (Word.Symbol.int32 o).meaning d.prepared.backend (P d) d.prepared.types Fin.elim0 :=
  (mono_eq u).trans (congrFun (Observations.word d (.int32 o) job u.property) Fin.elim0)

theorem fixed64 (o : BitOp) (u job) :
    model d c C _ (.role (.fixed true o u job)) Fin.elim0 =
      (Word.Symbol.int64 o).meaning d.prepared.backend (P d) d.prepared.types Fin.elim0 :=
  (mono_eq u).trans (congrFun (Observations.word d (.int64 o) job u.property) Fin.elim0)

theorem named (label : String) (u : Export (world d) ["Word", label] ⟨0, a⟩) :
    model d c C _ (.role (.word label u)) Fin.elim0 = eval d (mono u) := rfl

theorem Aligned.value {u : Closed (world d).frag a} {p} (h : Aligned d c C u p) :
    readValue d c C p = eval d u := Proofs.value h

variable (m : Match d c C k xs)

theorem Match.value : readValue d c C m.printed = m.source.claim.run :=
  m.aligned.value.trans ((normalized d c m.retained _).property.trans (Observations.run_eq d _))

theorem Match.origin : readValue d c C m.printed = true ↔
    @Term.value _ m.source.claim.origin.types _ _ m.source.claim.origin.runtime m.source.claim.checked.term Fin.elim0 = true :=
  ((congrArg (· = true) m.value).to_iff).trans m.source.holds_iff

open HOL4.FromLem in
theorem Match.hol4 {h : Standard.Linked .hol ss} {c C} (m : Match h c C k xs)
    {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (g : Globals B (fragment h) S 0) (K : HOL4.KernelModel O)
    (std : @HOL4.FromLem.Standard _ (D h) B K.families)
    (ok : OnUses (Globals.AgreesAt g (model h c C) (K.restrict S) Fin.elim0) m.printed) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) g m.printed (fun i => i.elim0)).lower ↔ m.source.Holds := by
  have v := eq_of_heq (Numbers.Emitted.ground_eq _ _ _ _ std ok)
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (v.trans m.value)))

universe u
theorem Match.isabelle {i : Standard.Linked .isabelle ss} {c C} (m : Match i c C k xs)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame m.printed).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame m.printed).binding (model i c C) Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits m.printed).sentence ↔ m.source.Holds :=
  (ToIsabelle.represented_valid m.printed.close _ Fin.elim0 N R).trans
    ⟨fun h => m.value.symm.trans (h _), fun h env => by
      rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact m.value.trans h⟩

theorem Match.identifies (q : Shallow.NamedObligation d.development ["Word", k])
    (keys : (d.development.obligations.map (·.key)).Nodup) :
    q.claim = m.source.claim.obligation :=
  Linked.sameClaim d keys q (d.development.obligation_mem (List.mem_of_find?_eq_some m.source.found)) m.source.key_eq

theorem Match.holds_iff (q : Shallow.NamedObligation d.development ["Word", k])
    (keys : (d.development.obligations.map (·.key)).Nodup) :
    readValue d c C m.printed = true ↔ q.Holds := by
  rw [m.value, Shallow.NamedObligation.Holds, m.identifies q keys]
  exact (Development.concrete_iff m.source.claim).symm

/-- A success covers every selected source occurrence with its full
expression, a re-rendering of the native row and a proof of truth. -/
theorem selected {rd rows ts n b} (ok : (check d c C rd rows).isOk)
    (src : InSources d.source.inputs ["Word"] (.claim .assertion ts n b))
    (sel : Elaboration.selected t (claimTargets .assertion ts)) :
    ∃ xs ∈ rows, ∃ m : Match d c C n.val xs, m.source.claim.source = b ∧ readValue d c C m.printed = true := by
  obtain ⟨row, mem, ⟨o, yes⟩, original⟩ := Order.selected (ordered d c C ok) src sel
  exact ⟨row, mem, o, original o.source, o.value.trans yes⟩

theorem cross_target {h : Standard.Linked .hol ss} {i : Standard.Linked .isabelle ss}
    {a b A B xs ys types} (p : Match h a A k xs) (q : Match i b B k ys)
    (l : (h.development.obligations.map (·.key)).Nodup) (r : (i.development.obligations.map (·.key)).Nodup)
    (pair : Agreement.Selected.Match h i types ["Word", k]) :
    readValue h a A p.printed = readValue i b B q.printed :=
  Bool.eq_iff_iff.mpr ((p.holds_iff pair.left l).trans (pair.holds_iff.trans (q.holds_iff pair.right r).symm))

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
