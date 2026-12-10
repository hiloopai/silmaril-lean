module

public import Silmaril.Calculi.ForspElgot.Relational.Thms
public import Silmaril.Proofs.Calculi.ForspMetaTree.Loop

/-! # Powerset interpretation of the lifted primitive relation -/

public section
namespace Silmaril.Calculi.ForspMetaTree.Proofs
open Forsp ForspMeta Elgot
open ForspTyped.Partial (Outcome result)
open ForspElgot (relational mem_denoteConfig)
open scoped Elgot.Nondet

variable {S D P W : Type} [DecidableEq S] (g : Rules S W)
    (spec : PrimSpec S D P W) (c : ListConfig S D P W)

theorem forwardId (h : ListHandler S D P W) :
    forward (m := Id) g h = handler g h := by
  funext op st
  symm
  change graph (handler g h) op st (forward g h op st)
  rw [← liftPrim_graph]
  unfold liftPrim forward
  cases invocation op st.stack with
  | none => rfl
  | some req =>
    obtain ⟨p, s, tail⟩ := req
    exact ⟨h p s, rfl, rfl⟩

theorem forwardSet : relational (liftPrim g spec) = forward g (relational spec) := by
  funext p st
  apply Nondet.ext
  intro a
  change liftPrim g spec p st a ↔ _
  unfold liftPrim forward
  cases invocation p st.stack with
  | none => simp only [Nondet.mem_pure_iff, eq_comm]
  | some req =>
    obtain ⟨q, s, tail⟩ := req
    simp only [Nondet.mem_bind_iff, Nondet.mem_pure_iff, eq_comm]
    rfl

theorem finite (o : HostOutcome S D P W) :
    (∃ i, Runs rules (liftPrim g spec) i (start c) (result o)) ↔
      ∃ v, (∃ n, Runs g spec n c (result v)) ∧ o = encode v := by
  rw [← mem_denoteConfig, forwardSet, execute, map_eq_pure_bind]
  simp only [Nondet.mem_bind_iff, Nondet.mem_pure_iff, mem_denoteConfig]

theorem terminalRun (h : ListHandler S D P W) (o : Outcome S D P W) :
    (∃ i, run g h i c = result o) ↔ ∃ i, Runs g (graph h) i c (result o) := by
  have term : (result o).terminal := by cases o <;> trivial
  constructor
  · rintro ⟨i, he⟩
    obtain ⟨j, _, hj⟩ := (run_terminal_iff term).mpr he
    exact ⟨j, hj⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (run_terminal_iff term).mp ⟨i, Nat.le_refl _, hi⟩⟩

theorem executable (h : ListHandler S D P W) (o : HostOutcome S D P W) :
    (∃ i, runHost g h i c = result o) ↔
      ∃ v, (∃ n, run g h n c = result v) ∧ o = encode v := by
  unfold runHost
  rw [terminalRun, ← liftPrim_graph, finite]
  simp only [terminalRun]

theorem observes {Y : Type} (h : ListHandler S D P W) (obs : ListResult S D P W → Option Y)
    (live : ∀ d, obs (.more d) = none) (y : Y) :
    (∃ i, (ForspMeta.decode (runHost g h i c)).bind obs = some y) ↔
      ∃ n, obs (run g h n c) = some y := by
  constructor
  · rintro ⟨i, hi⟩
    cases he : runHost g h i c with
    | more _ | error _ _ => simp [he, ForspMeta.decode] at hi
    | done st =>
      obtain ⟨v, ⟨n, hn⟩, ho⟩ := (executable g c h (.ok st)).mp ⟨i, he⟩
      change runHost g h i c = result (.ok st) at he
      rw [he, ho] at hi
      exact ⟨n, by rw [hn]; exact hi⟩
  · rintro ⟨n, hn⟩
    have finish (v) (hv : run g h n c = result v) :
        ∃ i, (ForspMeta.decode (runHost g h i c)).bind obs = some y := by
      obtain ⟨i, hi⟩ := (executable g c h _).mpr ⟨v, ⟨n, hv⟩, rfl⟩
      rw [hv] at hn
      exact ⟨i, by rw [hi]; exact hn⟩
    cases he : run g h n c with
    | more _ => simp [he, live] at hn
    | done st => exact finish (.ok st) he
    | error e st => exact finish (.error (e, st)) he

theorem noOutput (h : ListHandler S D P W) :
    Diverges g (graph h) c ↔ ¬ ∃ o i, run g h i c = result o := by
  rw [Forsp.diverges_iff]
  constructor
  · rintro hu ⟨o, i, hi⟩
    obtain ⟨d, hd⟩ := hu i
    rw [hi] at hd
    cases o <;> cases hd
  · intro hn i
    cases hi : run g h i c with
    | more d => exact ⟨d, rfl⟩
    | done st => exact (hn ⟨.ok st, i, hi⟩).elim
    | error e st => exact (hn ⟨.error (e, st), i, hi⟩).elim

theorem diverges (h : ListHandler S D P W) :
    Diverges rules (graph (handler g h)) (start c) ↔ Diverges g (graph h) c := by
  rw [noOutput, noOutput]
  change (¬ ∃ o i, runHost g h i c = result o) ↔ _
  apply not_congr
  constructor
  · rintro ⟨o, ho⟩
    obtain ⟨v, hv, _⟩ := (executable g c h o).mp ho
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨encode v, (executable g c h _).mpr ⟨v, hv, rfl⟩⟩

theorem typed {Γ Δ : ForspTyped.Ctx} {s t : ForspTyped.Shape}
    (p : ForspTyped.Code Γ s Δ t) {b : Reference.Value} {st : Reference.State}
    {x : ForspTyped.Env Γ × s.Meaning} (hb : ForspTyped.Relabel p.erase b)
    (hx : ForspTyped.Related Γ s x st) :
    ∃ out, ForspTyped.Silent st.world out.world ∧ ForspTyped.Related Δ t (p.denote x) out ∧
      ∀ o, (∃ i, runHost Reference.rules Reference.handler i ⟨.code b, st, []⟩ = result o) ↔
        o = encode (.ok out) := by
  obtain ⟨out, hs, hr, he⟩ := ForspTyped.adequacy p hb hx
  refine ⟨out, hs, hr, ?_⟩
  intro o
  rw [executable]
  simp only [he, exists_eq_left]

end Silmaril.Calculi.ForspMetaTree.Proofs
