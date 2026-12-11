module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Targets
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering.Printers

/-! # Faithful transport and the obstruction to using the uncorrected Map printers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
open Core Elaboration Literals
open Development
universe u v z
open CategoryTheory (homOfLE)

variable {t : Surface.Target} {ss : Sources} {d : Standard.Linked t ss} {ready k}
    (a : Paired d ready k)

/-- Every reduct into the adapted room sees the saved definitions. -/
theorem Paired.source (M : (adapted d.development).Model) :
    a.goal.claim.sentence.holds M.val ↔ a.test.result .corrected = true := by
  have e := Set.mem_singleton_iff.mp ((Set.ext_iff.mp (adapted_models _) _).mp M.property)
  exact (congrArg a.goal.claim.sentence.holds e).to_iff.trans a.certificate.correct

/-- Applies to the ordinary HOL4 and Isabelle comorphisms, including
refutations, in each admitted model. No model expansivity is needed. -/
theorem Paired.corridor {R : Institution.Room} (f : Institution.Corridor (plain.room (adapted d.development)) R)
    (M : R.Mod) : R.Sat M (f.sen a.goal.claim.sentence) ↔ a.test.result .corrected = true :=
  (f.sat M _).trans (a.source (f.mod.obj M))

/-- The same observation after further source declarations. -/
theorem Paired.extension {A : Development.Signature} (f : Embedding (adapted d.development) A) (M : A.Model) :
    (a.goal.claim.sentence.map f.hom).holds M.val ↔ a.test.result .corrected = true :=
  (f.satisfaction M _).trans (a.source (f.reduct M))

/-- A pointwise obstruction, even for rooms with different hom universes.
Any satisfaction-preserving sentence map and reduct would supply such
a source model. Equivalence at just this one target model suffices. -/
theorem Paired.no_map {R : Institution.Room.{u, v, z}} (N : R.Mod) (native : R.Sen)
    (sep : ∀ M : (adapted d.development).Model, ¬ (R.Sat N native ↔ a.goal.claim.sentence.holds M.val)) :
    ¬ ∃ (sen : Sentence d.development.world.frag → R.Sen) (red : R.Mod → (adapted d.development).Model),
      (∀ X p, R.Sat X (sen p) ↔ p.holds (red X).val) ∧ (R.Sat N (sen a.goal.claim.sentence) ↔ R.Sat N native) :=
  fun ⟨_, red, sat, eq⟩ => sep (red N) (eq.symm.trans (sat N _))

namespace Paired
open Native
variable (M : (adapted d.development).Model) (r : Reading)

section HOL4
variable {O : HOL4.TypeOps} {L : HOL4.FromLem.Library O} {S T : HOL4.Signature O}
    (inc : S ≤ T) (ok : declared L S) (K : HOL4.KernelModel O)
    (std : @HOL4.FromLem.Standard _ hol4Types L K.families) (h : Aligned L S K)

include std h in
/-- The corrected sentence preserves satisfaction unconditionally under
the primitive premises. For the entrywise sentence this is an exact test. -/
theorem hol4_iff :
    ((HOL4.room T).Sat (.mk (K.restrict T)) ((hol4Sentence L a.test r ok).map inc) ↔
      a.goal.claim.sentence.holds M.val) ↔ a.test.result r = a.test.result .corrected :=
  (iff_congr (hol4_sat L K a.test r inc ok std h) (a.source M)).trans Bool.eq_iff_iff.symm

include std h in
theorem hol4_separates (diff : a.test.result .entrywise ≠ a.test.result .corrected) :
    ∀ M : (adapted d.development).Model,
      ¬ ((HOL4.room T).Sat (.mk (K.restrict T)) ((hol4Sentence L a.test .entrywise ok).map inc) ↔
        a.goal.claim.sentence.holds M.val) :=
  fun X eq => diff ((a.hol4_iff X .entrywise inc ok K std h).mp eq)

/-- Even with completely free choices of sentence translation and model
reduct, the entrywise translation of this goal is impossible. The
checked imports have a simultaneous realization. -/
theorem hol4_no_map (diff : a.test.result .entrywise ≠ a.test.result .corrected) (sep : L.Separated)
    (sen : Sentence d.development.world.frag → (HOL4.room T).Sen)
    (red : (HOL4.room T).Mod → (adapted d.development).Model)
    (sat : ∀ X p, (HOL4.room T).Sat X (sen p) ↔ p.holds (red X).val) :
    sen a.goal.claim.sentence ≠ (hol4Sentence L a.test .entrywise ok).map inc := by
  obtain ⟨H, std, okH⟩ := consistent L S sep ok
  exact fun eq => a.no_map _ _ (a.hol4_separates inc ok H std okH diff) ⟨sen, red, sat, by rw [eq]⟩

end HOL4

section Isabelle
variable (locals : List (Ty 0)) {T : Institution.Metatheory.HolSig} (inc : (Native.imports.layout locals).sign ≤ T)
    (Z : (Isabelle.HOL.inst.{u}.I.obj T).Mod)
    (rep : Lem.ToHOL.Representation (Native.imports.binding locals) (Native.model isa) Fin.elim0
      ((Isabelle.HOL.inst.{u}.I.map (homOfLE inc)).mod.obj Z).obj.as.object)

include rep in
theorem isa_iff (hd : Lem.ToHOL.domains (Native.assertion a.test true r) ⊆ locals) :
    ((Isabelle.HOL.inst.{u}.I.obj T).Sat Z ((isaSentence a.test r locals hd).map inc) ↔
      a.goal.claim.sentence.holds M.val) ↔ a.test.result r = a.test.result .corrected :=
  (iff_congr (isa_sat a.test r locals hd inc Z rep) (a.source M)).trans Bool.eq_iff_iff.symm

include rep in
theorem isa_separates (diff : a.test.result .entrywise ≠ a.test.result .corrected)
    (hd : Lem.ToHOL.domains (Native.assertion a.test true .entrywise) ⊆ locals) :
    ∀ M : (adapted d.development).Model,
      ¬ ((Isabelle.HOL.inst.{u}.I.obj T).Sat Z ((isaSentence a.test .entrywise locals hd).map inc) ↔
        a.goal.claim.sentence.holds M.val) :=
  fun X eq => diff ((a.isa_iff X .entrywise locals inc Z rep hd).mp eq)

/-- The canonical expansion witnesses the obstruction without an
existence premise on a representing model. -/
theorem isa_no_map (diff : a.test.result .entrywise ≠ a.test.result .corrected)
    (hd : Lem.ToHOL.domains (Native.assertion a.test true .entrywise) ⊆ locals)
    (sen : Sentence d.development.world.frag → (Isabelle.HOL.inst.{0}.I.obj T).Sen)
    (red : (Isabelle.HOL.inst.{0}.I.obj T).Mod → (adapted d.development).Model)
    (sat : ∀ X p, (Isabelle.HOL.inst.{0}.I.obj T).Sat X (sen p) ↔ p.holds (red X).val) :
    sen a.goal.claim.sentence ≠ (isaSentence a.test .entrywise locals hd).map inc := by
  intro eq
  have obs := (sat (isaModel locals inc) a.goal.claim.sentence).trans (a.source _)
  erw [eq, isa_expanded] at obs; exact diff (Bool.eq_iff_iff.mpr obs)

end Isabelle
end Paired

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lowering
