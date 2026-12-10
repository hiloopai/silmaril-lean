module

import Silmaril.Logic.Lem.Library.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! The optional coverage replay appends certified source literals here.
The observable test locates both the publishing job and the shallow import.
The equality law follows from Standard's structural rule at that job. -/

open Silmaril.Logic.Lem Elaboration Library.Basic
open scoped Shallow

private def site : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.path = ["Basic_classes"] ∧ p = structuralSite)
  | _ => false

private def hasImport {t ss} (d : Standard.Linked t ss) : Bool :=
  d.development.files.jobs.any site &&
    (Shallow.value? d.development Op.structural.key Op.structural.scheme).any
      (fun u => decide (u.key = Op.structural.key))

private theorem equation {t ss} (d : Standard.Linked t ss) (hit : hasImport d) :
    ∃ u : Shallow.Value d.development Op.structural.key Op.structural.scheme,
      ∀ δ, Op.structural.Law δ (u.apply δ) := by
  obtain ⟨jobs, ref⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨u, _, hu⟩ := (Option.any_eq_true _ _).mp ref
  obtain ⟨j, hj, selected⟩ := List.any_eq_true.mp jobs
  unfold site at selected
  split at selected
  · obtain ⟨sc, rfl⟩ := of_decide_eq_true selected
    exact ⟨u, fun δ => (d.structural hj sc).2.shallow u (of_decide_eq_true hu) δ⟩
  · cases selected

private def textsOf {ss} (_ : Shallow.Parsed ss) := ss

private abbrev Full := (D : Core.TypeModel) → Standard.Predicates D

private def observed {ss} (files : Shallow.Parsed ss) (t : Surface.Target) (q : Full) :=
  (Standard.linkFiles t files.val (some q)).toOption.any fun b =>
    hasImport ⟨b.1, files.val, files.property, b.2⟩

private def ImportsEquality (t : Surface.Target) (ss : Sources) : Prop :=
  ∃ d : Standard.Linked t ss, Standard.linkSources t ss (some Standard.fullPredicates) = .ok d ∧
    ∃ u : Shallow.Value d.development Op.structural.key Op.structural.scheme,
      ∀ δ, Op.structural.Law δ (u.apply δ)

private theorem imported {ss t} (files : Shallow.Parsed ss) (hit : ∀ q, observed files t q = true) :
    ImportsEquality t ss := by
  have ok := hit Standard.fullPredicates
  unfold observed at ok
  cases result : Standard.linkFiles t files.val (some Standard.fullPredicates) with
  | error e => rw [result] at ok; cases ok
  | ok b =>
    rw [result] at ok
    refine ⟨⟨b.1, files.val, files.property, b.2⟩, ?_, equation _ ok⟩
    unfold Standard.linkSources
    split
    · rename_i e eq; cases eq.symm.trans files.property
    · rename_i fs eq; cases Except.ok.inj (eq.symm.trans files.property); rw [result]; rfl
