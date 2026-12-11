module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Finite.Thms
import Silmaril.Proofs.Logic.Lem.Library.Collections.Ordered.Consumer.Run

/-! # Meaning of the checked comparison in the final runtime -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer
open Core Elaboration

variable {w : World} {key : Key} (q : Checked w key) (δ : TyEnv 1)
variable (c : (δ 0).carrier → (δ 0).carrier → Label w) (s t : @Val 1 w.types δ (set elem))

theorem Checked.test (x y : (δ 0).carrier) : q.less δ c x y = true ↔ c x y = lt q.toInputs :=
  q.equality _ _

/-- Relate the selected LT test to the strict comparator of the enumeration
laws. Only injectivity of the constructor encoding and its LT tag are used. -/
theorem Checked.strict (encode : Ordering ↪ Label w) (tag : encode .lt = lt q.toInputs)
    (cmp : (δ 0).carrier → (δ 0).carrier → Ordering) :
    q.less δ (fun x y => encode (cmp x y)) = Ordered.strict cmp := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [q.test, ← tag, encode.injective.eq_iff, Ordered.strict, beq_iff_eq]

/-- Calls the actual list operation and the same conversion on both
operands. No claim about the contents of the two lists is built into the check. -/
theorem Checked.run (on : w.rules.isSome) : q.consumer.value δ c s t =
    q.lex.value δ c (q.convert.value δ (q.less δ c) s) (q.convert.value δ (q.less δ c) t) :=
  Proofs.run q δ c s t on

/-- At a checked HOL4 site only the caller's choice of the whole function
determines the two operands of the linked list comparison. -/
theorem Checked.hol {b : Standard.Prepared .hol} {arb fs}
    (d : DevelopmentWith (policy b arb) b.types fs) (job : d.files.jobs.any (Client.installs .ordered))
    (v : Checked d.world key) (h : Carriers d.world.types)
    (cmp : (δ 0).carrier → (δ 0).carrier → Label d.world) (u z : @Val 1 d.world.types δ (set elem)) :
    v.consumer.value δ cmp u z = v.lex.value δ cmp
      (arb (δ 0) (v.less δ cmp) (h.pred δ elem u)) (arb (δ 0) (v.less δ cmp) (h.pred δ elem z)) := by
  rw [v.run δ cmp u z (by rw [d.files.extension.rules_eq]; rfl),
    Proofs.chosen v δ d.files.extension.types_eq h b.carriers arb (imported b arb d job)]
  rfl

/-- On finite sets the Standard Isabelle model supplies two merge sorts.
Agreement with the native insertion-sort choice requires the order laws. -/
theorem Checked.isabelle {ss} (d : Standard.Linked .isabelle ss)
    (job : d.development.files.jobs.any (Client.installs .ordered))
    (v : Checked d.development.world key) (h : Carriers d.development.world.types)
    (cmp : (δ 0).carrier → (δ 0).carrier → Label d.development.world)
    (u z : @Val 1 d.development.world.types δ (set elem))
    (fu : (h.elts δ elem u).Finite) (fz : (h.elts δ elem z).Finite) :
    v.consumer.value δ cmp u z = v.lex.value δ cmp
      (Sets.ordered fu (v.less δ cmp)) (Sets.ordered fz (v.less δ cmp)) := by
  have law := Proofs.sorted v δ d.development.files.extension.types_eq h d.prepared.carriers (isabelle_import d job)
  rw [v.run δ cmp u z (by rw [d.development.files.extension.rules_eq]; rfl), law _ u fu, law _ z fz]

/-- Compare the very lists admitted by the printed Isabelle operation.
No choice of the initial enumerations is needed. -/
theorem Checked.isabelle_candidates {ss} (d : Standard.Linked .isabelle ss)
    (job : d.development.files.jobs.any (Client.installs .ordered))
    (v : Checked d.development.world key) (h : Carriers d.development.world.types)
    (encode : Ordering ↪ Label d.development.world) (tag : encode .lt = lt v.toInputs)
    (cmp : (δ 0).carrier → (δ 0).carrier → Ordering) [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (u z : @Val 1 d.development.world.types δ (set elem)) {xs ys : List (δ 0).carrier}
    (hx : xs ∈ candidates (Ordered.strict cmp) (h.elts δ elem u))
    (hy : ys ∈ candidates (Ordered.strict cmp) (h.elts δ elem z)) :
    let c := fun x y => encode (cmp x y)
    v.consumer.value δ c u z = v.lex.value δ c xs ys := by
  dsimp only
  erw [Checked.isabelle δ d job v h _ u z (candidates_nonempty.mp ⟨_, hx⟩) (candidates_nonempty.mp ⟨_, hy⟩),
    v.strict δ encode tag cmp, ← candidate_eq cmp hx, ← candidate_eq cmp hy]

end Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer
