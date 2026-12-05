module

public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CoreActionMetadata

open Silmaril.Cerberus
open Core Bmc.CoreActionMetadata Bmc.Preexec Bmc.CoreAdapter Bmc.PreexecCat

variable {M : MemoryModel} {a bty sym σ : Type}

theorem classify_iff (id : ActionId) (act : PolarizedAction M a bty sym) (entry : Entry) :
    classify id act = some entry ↔ Classifies id act entry := by
  constructor
  · intro h
    unfold classify at h
    split at h <;> first | contradiction | cases h; constructor
  · intro h
    cases h <;> rfl

private theorem collect_sound (idsOf : Ids) (xs : List (Path × PolarizedAction M a bty sym))
    (rows : List (Path × Entry)) (h : collect idsOf xs = some rows) :
    ∀ p info, (p, info) ∈ rows →
      ∃ act, (p, act) ∈ xs ∧ idsOf p = some info.id ∧ Classifies info.id act info := by
  induction xs generalizing rows with
  | nil => simp [collect] at h; subst rows; simp
  | cons x xs ih =>
    obtain ⟨q, act⟩ := x
    cases hid : idsOf q with
    | none => simp [collect, hid] at h
    | some id =>
      cases hinfo : classify id act with
      | none => simp [collect, hid, hinfo] at h
      | some entry =>
        cases ht : collect idsOf xs with
        | none =>
          simp [collect] at ht
          simp [collect, hid, hinfo, ht] at h
        | some rest =>
          have hr : (q, entry) :: rest = rows := by
            have hh := ht
            simp [collect] at hh
            simpa [collect, hid, hinfo, hh] using h
          have hc := (classify_iff id act entry).mp hinfo
          have he : id = entry.id := by cases hc <;> rfl
          subst rows
          intro p info hm
          simp only [List.mem_cons, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩ | hm
          · exact ⟨act, List.mem_cons_self, he ▸ hid, he ▸ hc⟩
          · obtain ⟨other, hm, ho, hd⟩ := ih rest ht p info hm
            exact ⟨other, List.mem_cons_of_mem _ hm, ho, hd⟩

theorem generate_sound (ρ : Bmc.CoreGuard.Bindings Sym σ) (idsOf : Ids) (e : Expr M a BaseType Sym)
    (deps : DependencyCandidates) (out : Generated σ) (h : generate ρ idsOf e deps = some out) :
    Bmc.ScopedBody.lowerPreexec ρ (fun p _ => Entries.leafAt out.rows p) e deps = .ok out.preexec ∧
    ∀ p info, (p, info) ∈ out.rows →
      ∃ act, (p, act) ∈ occurrences [] e ∧ idsOf p = some info.id ∧ Classifies info.id act info := by
  cases hc : collect idsOf (occurrences [] e) with
  | none => simp [generate, hc] at h
  | some rows =>
    cases hp : Bmc.ScopedBody.lowerPreexec ρ (fun p _ => Entries.leafAt rows p) e deps with
    | error err => simp [generate, hc, hp, Except.toOption] at h
    | ok p =>
      simp [generate, hc, hp, Except.toOption] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨hp, collect_sound _ _ _ hc⟩

theorem entry_signature (g : Generated σ) (v : Vertex g.preexec) :
    some (g.entry v).signature = ((allActions g.preexec).map (fun x => (x.id, x.polarity)))[v.val]? := by
  have hlen : g.rows.length = (ids g.preexec).length := by
    simpa [ids] using congrArg List.length g.aligned
  rw [← g.aligned, List.getElem?_map, List.getElem?_eq_getElem (hlen.symm ▸ v.isLt)]
  rfl

end Silmaril.Proofs.Cerberus.Bmc.CoreActionMetadata
