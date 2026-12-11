module

public import Silmaril.Proofs.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Evaluation

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs.Proofs
open Core
variable {w : Elaboration.World} {s : Elaboration.Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  (M : @Model w.types w.frag) (g : Scoped w s rs cs)
  (eqs : Generation.EqualArgs w.types g.sig Fin.elim0) (C : g.Codecs) {i : Fin rs.length}

theorem check_iff (v : Generation.Witness w.types Fin.elim0 g.block i) (xs : Args w.types g.sig Fin.elim0 i) :
    check M g eqs v = some xs ↔ Certifies M g eqs v xs :=
  Generation.Mapped.check_iff M (demands M g) eqs _ g.all_conjunctive
    (fun _ _ _ _ => @decide_eq_true_iff _ (Classical.propDecidable _)) v xs

theorem node_iff (ops : Operations (s := s) M g.lib)
    (k : Generation.Slot g.block) (ρ : @Env 0 _ w.types Fin.elim0 (Generation.clause g.block k).locals.types)
    (sub : ∀ j, Generation.Witness w.types Fin.elim0 g.block (Generation.child (Generation.clause g.block k) j).rel)
    (xs : Args w.types g.sig Fin.elim0 (Generation.clause g.block k).head.rel) :
    letI := w.types
    let r := Generation.clause g.block k
    Certifies M g eqs (.node k ρ sub) xs ↔
      Generation.guards M Fin.elim0 ρ r.premise = true ∧
      (∀ j, Certifies M g eqs (sub j) ((Generation.child r j).fact M Fin.elim0 ρ).2) ∧
      (∀ x ∈ demands M g k ρ, x.holds (facts M g)) ∧ (r.head.fact M Fin.elim0 ρ).2 = xs := by
  let _ := w.types
  dsimp only
  rw [← check_iff, check, Generation.Mapped.check_node, facts_eq M g ops]
  simp only [truth, decide_eq_true_eq]
  exact and_congr_right fun _ => and_congr (forall_congr' fun j => check_iff M g eqs (sub j) _) Iff.rfl

theorem complete (ops : Operations (s := s) M g.lib) (xs : Args w.types g.sig Fin.elim0 i) :
    xs ∈ facts M g i ↔ ∃ v, Certifies M g eqs v xs := by
  rw [facts_eq M g ops, ← Generation.Mapped.verify_iff M (demands M g) eqs g.all_conjunctive]
  exact ⟨fun ⟨c, h⟩ => ⟨_, c, rfl, h⟩, fun ⟨_, c, _, h⟩ => ⟨c, h⟩⟩

theorem accepts (Y : @Model w.types g.fragment) (ok : Matches M g eqs C Y)
    (xs : Args w.types g.sig Fin.elim0 i) :
    letI := w.types
    Binders.applyPred (g.sig i).types (Y _ (.rel i) Fin.elim0) xs = true ↔ xs ∈ facts M g i := by
  let _ := w.types
  rw [ok.predicate]
  change xs ∈ relations (characteristic (facts M g)) i ↔ _
  rw [relations_characteristic]

theorem checker_iff (Y : @Model w.types g.fragment) (ok : Matches M g eqs C Y) (hc : (rs.get i).check.isSome)
    (v : Generation.Witness w.types Fin.elim0 g.block i) (xs : Args w.types g.sig Fin.elim0 i) :
    (C.results.maybeAt Fin.elim0 _).symm (Y _ (.check i hc) Fin.elim0 (C.wit i (g.deps.1 i hc) v)) =
      some (Adapter.bundle C.results Fin.elim0 (g.sig i).types xs) ↔ Certifies M g eqs v xs := by
  rw [ok.checker]
  exact ⟨fun ⟨_, h, eq⟩ => (Adapter.bundle_injective _ _ _ eq) ▸ h, fun h => ⟨_, h, rfl⟩⟩

theorem correctness (ops : Operations (s := s) M g.lib) : Matches M g eqs C (table M g eqs C) := by
  constructor
  · intro i; rw [facts_eq M g ops]; rfl
  · exact fun _ _ => rfl
  · intro j hc v out
    simp only [table, Equiv.symm_apply_apply, Option.map_eq_some_iff, check_iff]

theorem unique {Y Z : @Model w.types g.fragment} (h : Matches M g eqs C Y) (k : Matches M g eqs C Z) :
    Y = Z := by
  let _ := w.types
  funext ty c δ
  cases c with
  | rel j =>
    cases Subsingleton.elim Fin.elim0 δ
    exact (h.predicate j).trans (k.predicate j).symm
  | ctor r hw =>
    cases Subsingleton.elim Fin.elim0 δ
    exact (h.constructor r hw).trans (k.constructor r hw).symm
  | check j hc =>
    cases Subsingleton.elim Fin.elim0 δ
    apply funext
    intro x
    obtain ⟨v, rfl⟩ := (C.wit j (g.deps.1 j hc)).surjective x
    apply (C.results.maybeAt Fin.elim0 _).symm.injective
    exact Option.ext fun b => (h.checker j hc v b).trans (k.checker j hc v b).symm

theorem runtime_table (Q : Adapter.Full w.types) :
    table w.runtime g (Q.eqArgs g.sig _ Fin.elim0) C = g.model Q C := by
  let _ := w.types
  have eq : truth g.denotes = g.test Q := by
    funext x
    apply Bool.eq_iff_iff.mpr
    exact (@decide_eq_true_iff _ (Classical.propDecidable _)).trans (g.accepts_iff Q x.1 x.2).symm
  funext ty c δ
  cases c with
  | rel j =>
    cases Subsingleton.elim Fin.elim0 δ
    simp only [table, Group.model, runtime_demands]
    exact (g.predicates_eq Q j).symm
  | ctor => rfl
  | check j hc =>
    cases Subsingleton.elim Fin.elim0 δ
    simp only [table, check, runtime_demands]
    rw [show truth (Generation.Mapped.denotes w.runtime g.demands) = g.test Q from eq]
    rfl

/-- Checker agreement is a per-witness condition, even when two
preceding models give the same least family. -/
theorem matches_iff (N : @Model w.types w.frag) (Y : @Model w.types g.fragment) (ok : Matches N g eqs C Y) :
    Matches M g eqs C Y ↔ SameResults M g eqs N := by
  let _ := w.types
  constructor
  · intro h
    refine ⟨?_, fun j hc v xs => (checker_iff M g eqs C Y h hc v xs).symm.trans (checker_iff N g eqs C Y ok hc v xs)⟩
    funext j
    apply Set.ext
    exact fun xs => (accepts M g eqs C Y h xs).symm.trans (accepts N g eqs C Y ok xs)
  · rintro ⟨same, agree⟩
    refine ⟨fun j => same.symm ▸ ok.predicate j, ok.constructor, fun j hc v out => ?_⟩
    rw [ok.checker]
    exact exists_congr fun xs => and_congr_left' (agree j hc v xs).symm

theorem same_of_evaluation (N : @Model w.types w.frag)
    (left : Operations (s := s) M g.lib) (right : Operations (s := s) N g.lib)
    (rows : demands M g = demands N g)
    (agree : ∀ k : Generation.Slot g.block, let r := Generation.clause g.block k
      ∀ ρ, Generation.guards M Fin.elim0 ρ r.premise = Generation.guards N Fin.elim0 ρ r.premise ∧
        (r.head.fact M Fin.elim0 ρ).2 = (r.head.fact N Fin.elim0 ρ).2 ∧
        ∀ j, ((Generation.child r j).fact M Fin.elim0 ρ).2 = ((Generation.child r j).fact N Fin.elim0 ρ).2) :
    SameResults M g eqs N := by
  let _ := w.types
  let D := demands N g
  have verified {j} (a : Generation.Mapped.Certificate D j) :
      Generation.Mapped.verify M D eqs a = Generation.Mapped.verify N D eqs a := by
    induction a with
    | node k ρ sub more ih im =>
      obtain ⟨hg, hh, hc⟩ := agree k ρ
      apply Option.ext
      intro xs
      rw [Generation.Mapped.verify_node, Generation.Mapped.verify_node, hg, hh]
      simp only [ih, im, hc]
      rfl
  have per {j} (v : Generation.Witness w.types Fin.elim0 g.block j) xs :
      Certifies M g eqs v xs ↔ Certifies N g eqs v xs := by
    unfold Certifies
    rw [rows]
    exact exists_congr fun a => and_congr_right fun _ => eq_iff_iff.mp (congrArg (· = some xs) (verified a))
  refine ⟨?_, fun _ _ v xs => per v xs⟩
  funext j
  apply Set.ext
  intro xs
  rw [complete M g eqs left, complete N g eqs right]
  exact exists_congr fun v => per v xs

end Silmaril.Logic.Lem.Indreln.Source.Mapped.Coverage.Inputs.Proofs
