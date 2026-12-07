module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Metadata.Defs
public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Thms
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
import Mathlib.Data.List.Forall2

public section
namespace Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata

open Silmaril.Cerberus Core Bmc.Preexec Bmc.PreexecCat Bmc.CoreBoolSpine.Effectful Bmc.CoreActionMetadata
open Bmc.CoreBoolSpine.Effectful.CheckedMetadata

theorem generate_exact {M : MemoryModel} {a : Type} (allowed : List Sym) (n : Nat)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (r : Result M a)
    (h : CheckedMetadata.generate allowed n e deps = some r) :
    Bmc.CoreBoolSpine.Effectful.lower allowed n (fun path _ => Entries.leafAt r.generated.rows path) e deps =
        some ⟨r.plan, r.generated.preexec⟩ ∧
      List.Forall₂ (RowMatches (armIds r.plan.shape.path)) (occurrences [] e) r.generated.rows := by
  cases hv : view n [] e with
  | none => simp [CheckedMetadata.generate, hv] at h
  | some shape =>
    cases hr : collect (armIds shape.path) (occurrences [] e) with
    | none => simp [CheckedMetadata.generate, hv, hr] at h
    | some rows =>
      cases hp : Bmc.CoreBoolSpine.Effectful.lower allowed n (fun path _ => Entries.leafAt rows path) e deps with
      | none => simp [CheckedMetadata.generate, hv, hr, hp] at h
      | some out =>
        obtain ⟨plan, p⟩ := out
        by_cases ha : rows.map (Entry.signature ∘ Prod.snd) = (allActions p).map (fun x => (x.id, x.polarity))
        · have eq : (⟨plan, ⟨p, rows, ha⟩⟩ : Result M a) = r := by
            simpa [CheckedMetadata.generate, hv, hr, hp, ha] using h
          subst r
          have shapeEq : shape = plan.shape := Option.some.inj (hv.symm.trans (plan_of_lower hp).1)
          exact ⟨hp, shapeEq ▸ collect_exact _ _ _ hr⟩
        · simp [CheckedMetadata.generate, hv, hr, hp, ha] at h

theorem vertex_exact {M : MemoryModel} {a : Type} {allowed : List Sym} {n : Nat}
    {e : Expr M a BaseType Sym} {deps : DependencyCandidates} {r : Result M a}
    (h : CheckedMetadata.generate allowed n e deps = some r) (v : Vertex r.generated.preexec)
    (sameLoc : Bmc.Cat.Matrix (ids r.generated.preexec).length)
    (value : Bmc.BaseWitness.ValueFacts (ids r.generated.preexec).length) :
    ∃ path act,
      (occurrences [] e)[v.val]? = some (path, act) ∧
      r.generated.rows[v.val]? = some (path, r.generated.entry v) ∧
      Classifies (r.generated.entry v).id act (r.generated.entry v) ∧
      some (r.generated.entry v).signature =
        ((allActions r.generated.preexec).map (fun x => (x.id, x.polarity)))[v.val]? ∧
      ((r.metadata sameLoc value).event v).form = (r.generated.entry v).form := by
  have rows := (generate_exact allowed n e deps r h).2
  have len : r.generated.rows.length = (ids r.generated.preexec).length := by
    simpa [ids] using congrArg List.length r.generated.aligned
  have hr : v.val < r.generated.rows.length := len.symm ▸ v.isLt
  have ho : v.val < (occurrences [] e).length := rows.length_eq.symm ▸ hr
  let occ := (occurrences [] e)[v.val]'ho
  let row := r.generated.rows[v.val]'hr
  have matchRow : RowMatches (armIds r.plan.shape.path) occ row := rows.get ho hr
  have entry : r.generated.entry v = row.2 := rfl
  refine ⟨occ.1, occ.2, ?_, ?_, ?_, r.generated.entry_signature v, rfl⟩
  · rw [List.getElem?_eq_getElem ho]
  · rw [List.getElem?_eq_getElem hr, entry, matchRow.1]
  · rw [entry]
    exact matchRow.2.2

end Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata
