module

public import Silmaril.Cerberus.Bmc.ScalarParamInit.Defs
public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Thms
public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Thms
public import Silmaril.Cerberus.Bmc.ScopedBody.Thms
public import Silmaril.Cerberus.Bmc.CorePreexec.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.ScalarParamInit

open Silmaril.Cerberus
open Core Bmc.Preexec Bmc.PreexecCat Bmc.ScalarParamInit

variable {M : MemoryModel} {a σ : Type}

theorem project_iff (p : Parameter) (in_ : ScalarInputs p) (r : Row) :
    project p in_ = some r ↔ p.type = .object .pointer ∧
      (∃ ann, p.objectType = .mk ann (.basic (.integer (.signed .int)))) ∧ r = ⟨p, in_⟩ := by
  constructor
  · intro h
    unfold project at h
    split at h
    · rename_i ann ht ho
      exact ⟨ht, ⟨ann, ho⟩, (Option.some.inj h).symm⟩
    · contradiction
  · rintro ⟨ht, ⟨ann, ho⟩, rfl⟩
    simp [project, ht, ho]

private theorem id_pos (p : Bmc.CoreAdapter.Path) (id : ActionId)
    (h : Bmc.CoreOccurrenceIds.idOf p = some id) : 0 < id := by
  induction p generalizing id with
  | nil => cases Option.some.inj h; decide
  | cons i p ih =>
    simp only [Bmc.CoreOccurrenceIds.idOf] at h
    split at h
    · obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp h
      have hj' := ih j hj
      rw [← he]
      exact Nat.add_pos_left (Nat.mul_pos (by decide) hj') i
    · contradiction

private theorem present_actions (b : Bmc.CorePreexec.Body σ) (id : ActionId) :
    b.Present id → id ∈ b.lowerActions.map Bmc.Preexec.Action.id := by
  induction b <;> simp_all [Bmc.CorePreexec.Body.Present, Bmc.CorePreexec.Body.lowerActions,
    List.map_append, List.map_map, Function.comp_def, guardAction]
  all_goals (rename_i il ir; exact Or.imp il ir)

private theorem before_present (b : Bmc.CorePreexec.Body σ) (i j : ActionId) :
    b.Before i j → b.Present i ∧ b.Present j := by
  have pos (x : Bmc.CorePreexec.Body σ) (id : ActionId) : x.Positive id → x.Present id := by
    induction x with
    | seq mode _ _ _ _ _ => cases mode <;> simp_all [Bmc.CorePreexec.Body.Positive, Bmc.CorePreexec.Body.Present] <;> tauto
    | branch _ _ _ _ il ir | par _ _ il ir => exact Or.imp il ir
    | _ => simp_all [Bmc.CorePreexec.Body.Positive, Bmc.CorePreexec.Body.Present]
  induction b with
  | seq mode g l r il ir =>
    cases mode <;> simp only [Bmc.CorePreexec.Body.Before, Bmc.CorePreexec.Body.Present]
    · have h := pos l i; tauto
    · tauto
  | branch _ _ _ _ il ir | par _ _ il ir =>
    rintro (h | h)
    · exact ⟨Or.inl (il h).1, Or.inl (il h).2⟩
    · exact ⟨Or.inr (ir h).1, Or.inr (ir h).2⟩
  | _ => simp [Bmc.CorePreexec.Body.Before]

/-- The source partition and order filters erase the prefix products because
the initial thread is neither an ordinary thread nor a direct parent. -/
theorem source_build (r : Row) (s : SourceInput σ)
    (ha : ∀ x ∈ s.actions, x.id ≠ initId ∧ s.threadOf x.id ≠ s.initialThread)
    (ho : ∀ e ∈ s.order, e.1 ≠ initId ∧ e.2 ≠ initId)
    (hp : s.parent s.initialThread = none)
    (hn : ∀ t, t ≠ s.initialThread → s.parent t ≠ some s.initialThread) :
    (r.source s).build = r.attach s.build := by
  let t := (r.source s).threadOf
  have hinit : t initId = s.initialThread := by simp [t, Row.source]
  have ht (i : ActionId) (h : i ≠ initId) : t i = s.threadOf i := by simp [t, Row.source, h]
  let cross := s.actions.map (fun x => (initId, x.id))
  have hide (test : Edge → Bool) (h : ∀ x ∈ s.actions, test (initId, x.id) = false) :
      cross.filter test = [] := by
    rw [List.filter_eq_nil_iff]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    simp [h x hx]
  have hpo : ((r.source s).build).po = s.build.po := by
    change (cross ++ s.order).filter (fun (i,j) => t i == t j) = _
    rw [List.filter_append, hide _ (by
      intro x hx
      simp [hinit, ht _ (ha x hx).1, Ne.symm (ha x hx).2]), List.nil_append]
    apply List.filter_congr
    rintro ⟨i,j⟩ hm
    exact congrArg₂ (· == ·) (ht i (ho _ hm).1) (ht j (ho _ hm).2)
  have hasw : ((r.source s).build).asw = s.build.asw := by
    change (cross ++ s.order).filter (fun (i,j) =>
      s.parent (t i) == some (t j) || s.parent (t j) == some (t i)) = _
    rw [List.filter_append, hide _ (by
      intro x hx
      simp [hinit, ht _ (ha x hx).1, hp, hn _ (ha x hx).2]), List.nil_append]
    apply List.filter_congr
    rintro ⟨i,j⟩ hm
    simp [ht i (ho _ hm).1, ht j (ho _ hm).2]
  have hactions : (r.source s).build.actions = s.build.actions := by
    change (s.actions ++ [r.action]).filter (fun (x : Bmc.Preexec.Action σ) => !(t x.id == s.initialThread)) = _
    have hdrop : ([r.action] : List (Bmc.Preexec.Action σ)).filter
        (fun (x : Bmc.Preexec.Action σ) => !(t x.id == s.initialThread)) = [] := by
      simp [Row.action, Row.entry, hinit]
    rw [List.filter_append, hdrop, List.append_nil]
    apply List.filter_congr
    intro x hx
    change (!(t x.id == s.initialThread)) = (!(s.threadOf x.id == s.initialThread))
    rw [ht _ (ha x hx).1]
  have hinitial : (r.source s).build.initialActions = r.action :: s.build.initialActions := by
    change (s.actions ++ [r.action]).filter (fun (x : Bmc.Preexec.Action σ) => t x.id == s.initialThread) = _
    have hnil : s.actions.filter (fun x => s.threadOf x.id == s.initialThread) = [] := by
      rw [List.filter_eq_nil_iff]
      exact fun x hx => by simpa using (ha x hx).2
    have hf : s.actions.filter (fun x => t x.id == s.initialThread) = [] := by
      rw [← hnil]
      exact List.filter_congr fun (x : Bmc.Preexec.Action σ) hx => by rw [ht _ (ha x hx).1]
    rw [List.filter_append, hf]
    simp [Row.action, Row.entry, hinit, SourceInput.build, hnil]
  have dep (xs : Edges) : xs.filter ((r.source s).build.po.contains) = xs.filter s.build.po.contains := by
    rw [hpo]
  have hd : (r.source s).build.addr = s.build.addr := dep s.deps.addr
  have ht' : (r.source s).build.data = s.build.data := dep s.deps.data
  have hc : (r.source s).build.ctrl = s.build.ctrl := dep s.deps.ctrl
  generalize (r.source s).build = left at *
  generalize s.build = right at *
  cases left; cases right
  simp_all [Row.attach]

theorem entries_aligned (g : Generated σ) :
    g.entries.map Bmc.CoreActionMetadata.Entry.signature =
      (allActions g.preexec).map (fun x => (x.id, x.polarity)) := by
  simp only [Generated.entries, List.map_cons, List.map_map, Generated.preexec, Row.attach, allActions,
    List.cons_append, Row.action, Bmc.CoreActionMetadata.Entry.signature]
  exact congrArg (g.row.entry.signature :: ·) g.body.aligned

private theorem no_zero (ρ : Bmc.CoreGuard.Bindings Sym σ) (e : Expr M a BaseType Sym)
    (deps : DependencyCandidates) (g : Bmc.CoreActionMetadata.Generated σ)
    (h : Bmc.CoreOccurrenceIds.generate ρ e deps = some g) : initId ∉ ids g.preexec := by
  have hentries := (Bmc.CoreActionMetadata.generate_sound ρ _ e deps g h).2
  intro hzero
  obtain ⟨x, hx, he⟩ := List.mem_map.mp hzero
  have hm : (x.id, x.polarity) ∈ g.rows.map (Bmc.CoreActionMetadata.Entry.signature ∘ Prod.snd) := by
    rw [g.aligned]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨⟨p, en⟩, hm, he'⟩ := List.mem_map.mp hm
  have hid : en.id = initId := (congrArg Prod.fst he').trans he
  obtain ⟨_, _, hh, _⟩ := hentries p en hm
  have hz := id_pos _ _ hh
  rw [hid] at hz
  exact Nat.lt_irrefl 0 hz

private theorem check_parts (p : Parameter) (in_ : ScalarInputs p) (ρ : Bmc.CoreGuard.Bindings Sym σ)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (g : Generated σ)
    (h : generate p in_ ρ e deps = some g) :
    project p in_ = some g.row ∧ Bmc.CoreOccurrenceIds.generate ρ e deps = some g.body := by
  unfold generate at h
  obtain ⟨row, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨body, hb, he⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj he
  exact ⟨hr, hb⟩

theorem generate_exact (p : Parameter) (in_ : ScalarInputs p) (ρ : Bmc.CoreGuard.Bindings Sym σ)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (g : Generated σ)
    (h : generate p in_ ρ e deps = some g) :
    project p in_ = some g.row ∧
      List.Forall₂ (Bmc.CoreActionMetadata.RowMatches Bmc.CoreOccurrenceIds.idOf)
        (Bmc.CoreActionMetadata.occurrences [] e) g.body.rows ∧
      g.preexec.initialActions = [g.row.action] ∧ idsUnique g.preexec ∧
      ∃ (t : Bmc.ScopedBody.Scope σ) (b : Bmc.CorePreexec.Body σ),
        Bmc.ScopedBody.Scoped ρ e t ∧
        Bmc.CoreAdapter.Lowers (t.facts (fun path _ => Bmc.CoreActionMetadata.Entries.leafAt g.body.rows path)) [] e b ∧
        g.body.preexec = (b.sourceInput deps).build ∧ g.preexec = (g.row.source (b.sourceInput deps)).build := by
  obtain ⟨hr, hb⟩ := check_parts p in_ ρ e deps g h
  obtain ⟨hl, hrows⟩ := Bmc.CoreActionMetadata.generate_exact ρ _ e deps g.body hb
  obtain ⟨t, b, ht, hlowers, hgen⟩ := Bmc.ScopedBody.lowerPreexec_sound _ _ _ _ _ hl
  obtain ⟨he, huniq⟩ := (Bmc.CorePreexec.generate_eq_some b deps _).mp hgen
  have hi : g.body.preexec.initialActions = [] := he ▸ Bmc.CorePreexec.initial_empty b deps
  have hz := no_zero ρ e deps g.body hb
  have hz' : initId ∉ b.lowerActions.map Bmc.Preexec.Action.id := by
    rw [he] at hz
    simpa [ids, allActions, Bmc.CorePreexec.Body.sourceInput, SourceInput.build] using hz
  have hf : (g.row.source (b.sourceInput deps)).build = g.row.attach (b.sourceInput deps).build := by
    apply source_build
    · intro x hx
      refine ⟨?_, by simp [Bmc.CorePreexec.Body.sourceInput]⟩
      intro hx0
      exact hz' (List.mem_map.mpr ⟨x, hx, hx0⟩)
    · rintro ⟨i,j⟩ h
      have hp := before_present b i j ((Bmc.CorePreexec.mem_order b i j).mp h)
      exact ⟨fun h => hz' (h ▸ present_actions b i hp.1), fun h => hz' (h ▸ present_actions b j hp.2)⟩
    · rfl
    · intro t _
      cases t with
      | zero => simp [Bmc.CorePreexec.Body.sourceInput]
      | succ t =>
        simp [Bmc.CorePreexec.Body.sourceInput]
  refine ⟨hr, hrows, by simp [Generated.preexec, Row.attach, hi], ?_, t, b, ht, hlowers, he, ?_⟩
  · change (initId :: ids g.body.preexec).Nodup
    exact List.nodup_cons.mpr ⟨hz, huniq⟩
  · simpa only [Generated.preexec, he] using hf.symm

end Silmaril.Proofs.Cerberus.Bmc.ScalarParamInit
