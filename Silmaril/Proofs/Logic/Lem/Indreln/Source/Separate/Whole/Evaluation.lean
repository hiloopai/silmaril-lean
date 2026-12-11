module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Whole.Meaning
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Inputs.Thms
import Silmaril.Logic.Lem.Datatype.Operators.Transport

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage.Proofs
open Core Generation Reconstruction.Expression
open Mapped.Coverage.Inputs (interpret split runtime_rows)
open Elaboration (Scope World)

variable {f : Family} {w : World} {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  (g : Group f w s rs cs) (C : f.Codec w.types) (Q : Adapter.Full w.types)
  (law : Mapped.Laws (c := f.ctx w s rs) (Mapped.runtimeMeaning (f.ctx w s rs)))

include law in
private theorem premise (k : Fin cs.length) (X : Relations w.types f.sig Fin.elim0)
    (ρ : @Env 0 _ w.types Fin.elim0 (g.clause k).locals) :
    letI := w.types
    (g.premise k).denote w.runtime Fin.elim0
      (interpret (c := f.ctx w s rs) w.runtime (Mapped.runtimeMeaning (f.ctx w s rs)) (Mapped.truth X)) ρ = true ↔
    if h : usesLists (g.clause k).body = true then (g.clause k).body.holds ρ (g.library ⟨k, h⟩) X
    else (g.clause k).body.direct.holds w.runtime Fin.elim0 X ρ := by
  let _ := w.types
  unfold Group.premise
  dsimp only
  split
  · rename_i h
    erw [dite_eq_left h, split _ _ rfl rfl law, runtime_rows]
    exact (Mapped.Body.holds_iff ..).symm
  · rename_i h
    let P := Syntax.premise_iff.mp (direct_links (g.clause k).body h)
    erw [dite_eq_right h, Tree.denote_mapForms]
    change P.choose.tree.denote _ _ (Syntax.interpret (c := f.ctx w s rs) Fin.elim0 _ _) ρ = true ↔ _
    erw [P.choose.holds_iff _ _ _ _ _ law, P.choose_spec]
    have eq : (fun i => {xs | Mapped.truth X ⟨i, xs⟩ = true}) = X :=
      funext fun _ => Set.ext fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)
    rw [eq]

include law in
theorem closed (X : Relations w.types f.sig Fin.elim0) :
    Closed g C w.runtime X ↔ g.Closed C X := by
  let _ := w.types
  refine and_congr Iff.rfl (forall_congr' fun k => forall_congr' fun ρ => ?_)
  exact imp_congr (premise g law k X ρ)
    (iff_of_eq (congrArg (fun x => x.holds X) ((g.clause k).conclusion_eq law ρ)))

include law in
theorem facts_eq : facts g C w.runtime = (g.site C).denotes := by
  funext i
  apply Set.ext
  exact fun _ => forall_congr' fun X => imp_congr_left ((closed g C law X).trans (g.closed_iff C X).symm)

theorem row_eq (k) : row g w.runtime k = g.row k := by
  unfold row Group.row
  refine congrArg (fun z : Row w.types f.sig (layout (g.clause k).direct) =>
    ((g.aligns k).2.1 ▸ z : Row w.types f.sig (f.shape.ctor (g.slot k)))) ?_
  funext ρ
  simp only [instantiate]
  erw [runtime_rows (g.clause k).body ρ]
  rfl

private theorem missing (k) (miss : ∀ j, g.slot j ≠ k) : (g.site C).row k = none := by
  simp [Group.site, Group.atSlot, miss]

include law in
theorem checks : Checks g C w.runtime (fun _ => g.run C Q) := by
  constructor
  · intro i a hit
    exact funext fun x => (g.site C).read_input _ _ hit x
  · intro k ρ sub xs
    rw [row_eq, facts_eq g C law]
    exact g.run_node C Q k ρ sub xs
  · intro k hi miss ρ sub
    change (g.site C).input _ = none at hi
    simp only [Group.run, Site.read, hi, missing g C k miss]

include law in
theorem assigned : Matches g C w.runtime (g.model C Q) := by
  let _ := w.types
  constructor
  · intro j xs
    rw [facts_eq g C law]
    change Curried.uncurry _ _ _ (g.predicate C Q (g.current j)) xs = true ↔ _
    erw [Group.predicate, Curried.uncurry_curry]
    exact (g.site C).accepts_iff Q _
  · intro k
    rfl
  · refine ⟨_, checks g C Q law, fun j tree => ?_⟩
    simp only [Group.model, Group.checker, Equiv.symm_apply_apply]

variable {g C} {M : @Model w.types w.frag}

theorem read_unique {R S : Reads f w.types} (h : Checks g C M R) (l : Checks g C M S) : R = S := by
  funext i v
  induction v with
  | node k ρ sub ih =>
    cases hI : inputs g C M (f.shape.ctor k).head with
    | some a => rw [h.prior _ a hI, l.prior _ a hI]
    | none =>
      by_cases slot : ∃ j, g.slot j = k
      · obtain ⟨j, rfl⟩ := slot
        apply Option.ext
        intro xs
        refine (h.node j ρ sub xs).trans (Iff.trans ?_ (l.node j ρ sub xs).symm)
        simp only [ih]
      · have miss := not_exists.mp slot
        rw [h.absent k hI miss, l.absent k hI miss]

theorem unique {Y Z : @Model w.types g.fragment} (h : Matches g C M Y) (l : Matches g C M Z) : Y = Z := by
  let _ := w.types
  funext ty x δ
  cases x with
  | rel j =>
    rw [Subsingleton.elim δ Fin.elim0]
    have eq := funext fun xs => Bool.eq_iff_iff.mpr ((h.predicate j xs).trans (l.predicate j xs).symm)
    exact (Datatype.uncurried Fin.elim0 _ .bool).injective eq
  | ctor k =>
    rw [Subsingleton.elim δ Fin.elim0]
    exact (h.constructor k).trans (l.constructor k).symm
  | check j =>
    rw [Subsingleton.elim δ Fin.elim0]
    obtain ⟨R, hr, he⟩ := h.checker
    obtain ⟨S, hs, le⟩ := l.checker
    rw [read_unique hr hs] at he
    apply funext
    intro x
    obtain ⟨v, rfl⟩ := (C.value (g.current j)).surjective x
    exact (C.results.maybeAt Fin.elim0 _).symm.injective ((he j v).trans (le j v).symm)

end Silmaril.Logic.Lem.Indreln.Source.Separate.Coverage.Proofs
