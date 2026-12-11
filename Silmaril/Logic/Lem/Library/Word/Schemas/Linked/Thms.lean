module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Linked.Check
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Linked.Coverage

/-! # From successful body and source checks to HOL4 and Isabelle/HOL entailment -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Linked
open Elaboration Core CrossTarget Observations Linked.Template
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable (s : Representation.Shapes (D d)) (e : Exports (world d))

theorem methods_eq (ok : (methods? d s e).isSome) :
    readback e (carriers d) s = compiled s t :=
  ((methods? d s e).get ok).property.trans (compiled_eq s t).symm

theorem holds (ok : (methods? d s e).isSome) {a} (q : Match d e a) : q.source.Holds :=
  (q.native_iff d (carriers d) s).mpr (by rw [methods_eq d s e ok]; exact compiled_law s t a)

/-- Coordinates remove the dependence on the two allocation and width profiles. -/
theorem Certificate.agree {hh ii} {h : Standard.Linked .hol hh} {i : Standard.Linked .isabelle ii}
    (a : Certificate h) (b : Certificate i) :
    readback a.exports (carriers h) a.shapes = readback b.exports (carriers i) b.shapes :=
  ((methods? h _ _).get a.valid).property.trans ((methods? i _ _).get b.valid).property.symm

theorem Sizes.clean (x : Sizes d s) (y : BitSeq) :
    M d _ x.cleanSym.val Fin.elim0 (s.iso y) = s.iso y.clean := by
  rw [x.cleanLaw]; unfold cleanV; erw [Equiv.symm_apply_apply]

theorem Sizes.resize (x : Sizes d s) (n : Option Nat) (y : BitSeq) :
    M d _ x.sizeSym.val Fin.elim0 (option d s .nat n) (s.iso y) = s.iso (BitSeq.resize n y) := by
  rw [x.sizeLaw]; unfold sizeV; erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem Sizes.zero (x : Sizes d s) (y : BitSeq) :
    M d _ x.sizeSym.val Fin.elim0 (option d s .nat (some (0 : Nat))) (s.iso y) = s.iso y.clean := by
  erw [x.resize, BitSeq.resize_zero]

theorem Certificate.holds (x : Certificate d) (a : Law) : (x.matched d a).source.Holds :=
  Linked.holds d _ _ x.valid (x.matched d a)

/-- Identify the original occurrence before transporting its truth. -/
theorem Certificate.atSource (x : Certificate d) {ts n b}
    (src : InSources d.source.inputs ["Word"] (.claim .lemma ts n b))
    (sel : Elaboration.selected t (claimTargets .lemma ts))
    (keys : (d.development.obligations.map (·.key)).Nodup) (a : Law) (name : n.val = a.name) :
    (x.matched d a).source.claim.source = b ∧ (x.matched d a).source.Holds := by
  obtain ⟨u, mem, k, _, body⟩ := d.development.claimed src sel
  have key : u.key = ["Word", a.name] := by rw [k, name]; rfl
  exact ⟨(congrArg Obligation.source (sameClaim d keys (x.matched d a).source mem key)).trans body, x.holds d a⟩

theorem Certificate.hol4 {h : Standard.Linked .hol ss} (c : Certificate h) (a : Law) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj h.signature).Entails ∅
      (HOL4.FromLem.Family.sentence V (c.matched h a).source.claim.sentence) :=
  (Development.obligation_target_iff _ ((Development.toHOL4 V).ρ.app _) (Development.hol4_expansive V _)).mp (c.holds h a)

theorem Certificate.isabelle {i : Standard.Linked .isabelle ss} (c : Certificate i) (a : Law) :
    (Development.isabelle.I.obj i.signature).Entails ∅
      (ToIsabelle.translate (c.matched i a).source.claim.sentence) :=
  (Development.obligation_target_iff _ (Development.toIsabelle.ρ.app _) (Development.isabelle_expansive _)).mp (c.holds i a)

/-- A single conclusion for every linked Word or Machine_word obligation.
The two semantic checks and the name coverage test are executable. -/
theorem Certificate.allClaims (x : Certificate d) (ok : (Observations.verify d).toOption.isSome)
    (all : complete d) (q : Obligation (world d)) (mem : q ∈ d.development.obligations)
    (owner : wordKey q.key) : q.sentence.holds (Development.runtime (world d)) := by
  rcases Proofs.classify d x all q mem owner with closed | ⟨a, rfl⟩
  · exact (Observations.verified d ok q (List.mem_filter.mpr ⟨mem, closed⟩)).holds
  · exact x.holds d a

theorem Certificate.allSources (x : Certificate d) (ok : (Observations.verify d).toOption.isSome)
    (all : complete d) {path kind ts n b} (src : InSources d.source.inputs path (.claim kind ts n b))
    (sel : Elaboration.selected t (claimTargets kind ts)) (owner : path = ["Word"] ∨ path = ["Machine_word"]) :
    ∃ q ∈ d.development.obligations, q.key = path ++ [n.val] ∧ q.kind = kind ∧
      q.source = b ∧ q.sentence.holds (Development.runtime (world d)) := by
  obtain ⟨q, mem, k, typ, body⟩ := d.development.claimed src sel
  have who : wordKey q.key := by rcases owner with rfl | rfl <;> simp [wordKey, k]
  exact ⟨q, mem, k, typ, body, x.allClaims d ok all q mem who⟩

end Silmaril.Logic.Lem.Library.Word.Schemas.Linked
