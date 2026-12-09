module

public import Silmaril.Cerberus.Bmc.ScalarRfScript.Defs
public import Silmaril.Cerberus.Bmc.ScalarRfSmt.Thms
import Silmaril.Cerberus.Bmc.CoreCopySmt.Thms
import Silmaril.Proofs.Cerberus.Bmc.ScalarRfScript.Codec

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.ScalarRfScript

open Silmaril.Cerberus.Bmc
open CoreVariadic CoreCopySmt Preexec PreexecCat ScalarRfSmt ScalarRfScript Silmaril.Logic.Smt

private theorem cat_decls (Γ : List (String × Ty)) (ts : List Term) : (CatSmt.script Γ ts).decls = Γ := by
  simp [CatSmt.script, Script.decls, List.filterMap_append, List.filterMap_map]

private theorem cat_asserts (Γ : List (String × Ty)) (ts : List Term) : (CatSmt.script Γ ts).asserts = ts := by
  simp [CatSmt.script, Script.asserts, List.filterMap_append, List.filterMap_map]

private theorem nodup_check (xs : List String) (h : xs.Nodup) : Script.wellFormed.nodup xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    simp [Script.wellFormed.nodup, ha, ih hs]

private theorem assert_order (ts : List Term) : Script.wellFormed.go false (ts.map Cmd.assert ++ [.checkSat]) = true := by
  induction ts with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem command_order (Γ : List (String × Ty)) (ts : List Term) :
    Script.wellFormed.go false ((CatSmt.script Γ ts).cmds) = true := by
  induction Γ with
  | nil => exact assert_order ts
  | cons _ _ ih => exact ih

theorem context_wellFormed (n : Nat) (ts : List Term) :
    (CatSmt.script (declarations n) ts).wellFormed = true := by
  unfold Script.wellFormed
  rw [cat_decls, nodup_check _ (declarations_nodup _), command_order]
  rfl

theorem script_wellFormed {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length) :
    (script table sites x).wellFormed = true := context_wellFormed _ _

private theorem holds_cat_script (Γ : List (String × Ty)) (ts : List Term) (ρ : Model) :
    (CatSmt.script Γ ts).Holds ρ ↔ (Γ.all fun d => (ρ d.1).hasSort d.2) = true ∧ Holds Γ ρ ts := by
  simp [CatSmt.script, Script.Holds, Script.decls, Script.asserts, Holds,
    List.filterMap_map, List.filterMap_append, List.all_eq_true, beq_iff_eq]

private theorem lookup_of_mem {Γ : List (String × Ty)} (h : (Γ.map Prod.fst).Nodup) {d : String × Ty}
    (hm : d ∈ Γ) : Γ.lookup d.1 = some d.2 := by
  induction Γ with
  | nil => contradiction
  | cons p Γ ih =>
    obtain ⟨hn, hs⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [List.lookup]
    · have he : d.1 ≠ p.1 := by
        intro he
        exact hn (he ▸ List.mem_map_of_mem hm)
      have hb : (d.1 == p.1) = false := by simp [Bool.eq_false_iff, he]
      simp [List.lookup, hb, ih hs hm]

theorem lookup_decl {n : Nat} {d : String × Ty} (h : d ∈ declarations n) :
    (declarations n).lookup d.1 = some d.2 :=
  lookup_of_mem (declarations_nodup n) h

private theorem defaults {n : Nat} {d : String × Ty} (hm : d ∈ declarations n) :
    ((CatSmt.script (declarations n) []).defaultModel d.1) = d.2.default := by
  simp [Script.defaultModel, cat_decls, lookup_decl hm]

theorem context_default_sorted (n : Nat) (ts : List Term) :
    Sorted n (CatSmt.script (declarations n) ts).defaultModel := by
  have hm : (CatSmt.script (declarations n) ts).defaultModel = (CatSmt.script (declarations n) []).defaultModel := by
    funext s
    simp [Script.defaultModel, cat_decls]
  rw [hm]
  apply List.all_eq_true.mpr
  intro d hd
  rw [defaults hd]
  rcases d with ⟨_, ty⟩
  cases ty <;> simp [Ty.default, Val.hasSort]
  exact Nat.pow_pos (by decide)

theorem script_wellSorted {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length) :
    (script table sites x).wellSorted = true := by
  let n := (ids m.preexec).length
  let ρ := (CatSmt.script (declarations n) []).defaultModel
  have ht : Sorted n ρ := context_default_sorted n []
  have hbase : WitnessSmt.WellTyped n ρ := List.all_eq_true.mpr (fun d h => List.all_eq_true.mp ht d (old_decl h))
  have hzero (k : Nat) (hk : k < n+n) : ρ (WitnessSmt.name k) = .int 0 :=
    defaults (old_decl (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩))
  let w : WitnessSmt.Choices n := ⟨fun i => ⟨0, Nat.zero_lt_of_lt i.isLt⟩, fun _ => 0⟩
  have hw : WitnessSmt.Represents ρ w :=
    ⟨fun i => hzero i.val (by omega), fun i => hzero (n+i.val) (by omega)⟩
  have hvalues := decode_agrees ht x.active
  unfold Script.wellSorted script
  rw [cat_asserts, cat_decls]
  apply List.all_eq_true.mpr
  intro t hmem
  have hm : ∃ b, t.eval (declarations n) ρ = some (.bool b) := by
    rcases List.mem_append.mp hmem with hb | hrest
    · obtain ⟨b, hb'⟩ := WitnessSmt.eval_assertion_bool _ hbase hw hb
      exact ⟨b, (WitnessSmt.eval_assertion_append _ hb _ ρ).trans hb'⟩
    · rcases List.mem_append.mp hrest with hr | hc
      · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hr
        obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
        exact ⟨_, eval_selected sites x (fun _ => old_decl) hw hvalues r s⟩
      · obtain ⟨⟨l, r⟩, _, rfl⟩ := List.mem_map.mp hc
        exact ⟨_, eval_copy hvalues l r⟩
  obtain ⟨b, hb⟩ := hm
  have hmodel (ts : List Term) : (CatSmt.script (declarations n) ts).defaultModel = ρ := by
    funext s
    simp [ρ, Script.defaultModel, cat_decls]
  rw [hmodel]
  change (match t.eval (declarations n) ρ with | some (.bool _) => true | _ => false) = true
  rw [hb]

theorem holds_iff_joint {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length)
    (ρ : Model) : (script table sites x).Holds ρ ↔
      JointHolds table sites x (inputs x.active) (declarations (ids m.preexec).length) ρ := by
  rw [script, holds_cat_script, JointHolds, WitnessSmt.script, holds_cat_script]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, ⟨List.all_eq_true.mpr (fun d hd => List.all_eq_true.mp hs d (old_decl hd)), ?_⟩, ?_⟩
    · intro t ht
      rw [← WitnessSmt.eval_assertion_append _ ht (valueDecls _) ρ]
      exact h t (List.mem_append_left _ ht)
    · exact fun t ht => h t (List.mem_append_right _ ht)
  · rintro ⟨hs, ⟨_, hw⟩, hv⟩
    refine ⟨hs, ?_⟩
    intro t ht
    rcases List.mem_append.mp ht with hl | hr
    · rw [declarations, WitnessSmt.eval_assertion_append _ hl]
      exact hw t hl
    · exact hv t hr

theorem holds_iff {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (v : σ) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length)
    (ha : x.active = fun i => activeB m.preexec v (actionId m.preexec i)) (ρ : Model) :
    (script table sites x).Holds ρ ↔ Sorted (ids m.preexec).length ρ ∧
      ∃ hr : @WitnessSmt.InRange (ids m.preexec).length ρ,
        WitnessSmt.Passes (decodedFixed sites x (decodeValues _ ρ)) (WitnessSmt.decode ρ hr) ∧
          (decodeValues _ ρ).Copies x.active table.pairs := by
  rw [holds_iff_joint]
  constructor
  · intro h
    obtain ⟨hr, hw, _⟩ := WitnessSmt.decode_of_holds h.2.1
    exact ⟨h.1, hr, (joint_holds_iff table v sites x (fun _ => old_decl) h.1 hw ha (decode_agrees h.1 _)).mp h⟩
  · rintro ⟨ht, hr, hw⟩
    have base : WitnessSmt.WellTyped (ids m.preexec).length ρ :=
      List.all_eq_true.mpr (fun d hd => List.all_eq_true.mp ht _ (old_decl hd))
    exact (joint_holds_iff table v sites x (fun _ => old_decl) ht (WitnessSmt.decode_represents base hr) ha
      (decode_agrees ht _)).mpr hw

theorem sat_iff {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (v : σ) (sites : Sites (ids m.preexec).length) (x : WitnessSmt.Fixed (ids m.preexec).length)
    (ha : x.active = fun i => activeB m.preexec v (actionId m.preexec i)) : (script table sites x).Sat ↔
      ∃ (w : WitnessSmt.Choices (ids m.preexec).length) (values : ScalarValues (ids m.preexec).length),
        WitnessSmt.Passes (decodedFixed sites x values) w ∧ values.Copies x.active table.pairs := by
  constructor
  · rintro ⟨ρ, h⟩
    obtain ⟨_, hr, hp⟩ := (holds_iff table v sites x ha ρ).mp h
    exact ⟨WitnessSmt.decode ρ hr, decodeValues _ ρ, hp⟩
  · rintro ⟨w, values, h⟩
    let ρ := encode w values
    have ht : Sorted (ids m.preexec).length ρ := encode_sorted w values
    have hvalues : (inputs x.active).Agrees (declarations (ids m.preexec).length) ρ x.active values := by
      simpa only [ρ, decode_encode] using decode_agrees ht x.active
    exact ⟨ρ, (holds_iff_joint table sites x ρ).mpr
      ((joint_holds_iff table v sites x (fun _ => old_decl) ht (encode_represents w values) ha hvalues).mpr h)⟩

end Silmaril.Proofs.Cerberus.Bmc.ScalarRfScript
