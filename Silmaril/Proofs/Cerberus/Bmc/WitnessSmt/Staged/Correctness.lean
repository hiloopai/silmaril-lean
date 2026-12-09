module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Defs
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.Script
import Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary.Thms
import Silmaril.Logic.Smt.FiniteGuarded.Staged.Thms

public section
namespace Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Proof

open Silmaril.Logic.Smt
open FiniteGuarded.Staged (Agrees Sorted eval_append)

private theorem holds_cat (Γ : List (String × Ty)) (ts : List Term) (ρ : Model) :
    (CatSmt.script Γ ts).Holds ρ ↔ Sorted Γ ρ ∧ ∀ t ∈ ts, t.eval Γ ρ = some (.bool true) := by
  have hn : ts.filterMap (fun _ => (none : Option (String × Ty))) = [] := by
    simp [List.filterMap_eq_nil_iff]
  simp [CatSmt.script, Script.Holds, Script.decls, Script.asserts, Sorted,
    List.filterMap_map, List.filterMap_append, List.all_eq_true, beq_iff_eq, Function.comp_def, hn]

private theorem scope {n : Nat} {x : Fixed n} (c : Compiled x) :
    ∃ Δ, c.trace.final.decls = declarations n ++ Δ :=
  (CatSmt.Staged.Ordinary.declarations_prefix c).elim fun Δ h => ⟨Δ, h.symm⟩

private theorem eval_local {n : Nat} (x : Fixed n) {t : Term} (h : t ∈ localTerms x)
    (Δ : List (String × Ty)) (ρ : Model) : t.eval (declarations n ++ Δ) ρ = t.eval (declarations n) ρ :=
  eval_assertion_append x (List.mem_append_left (catTerms x) h) Δ ρ

theorem decode {n : Nat} {x : Fixed n} (c : Compiled x) {ρ : Model} (h : (script x c).Holds ρ) :
    ∃ hr : @InRange n ρ, Represents ρ (WitnessSmt.decode ρ hr) ∧ Passes x (WitnessSmt.decode ρ hr) := by
  obtain ⟨Δ, hΔ⟩ := scope c
  obtain ⟨hs, ha⟩ := (holds_cat ..).mp h
  have ht : WellTyped n ρ := List.all_eq_true.mpr fun d hd => hs d (hΔ ▸ List.mem_append_left Δ hd)
  have hl : ∀ t ∈ localTerms x, t.eval (declarations n) ρ = some (.bool true) := fun t hm =>
    (eval_local x hm Δ ρ).symm ▸ (hΔ ▸ ha t (List.mem_append_left _ hm))
  have hr : @InRange n ρ := (ranges_holds_iff ht).mp fun t hm => hl t (List.mem_append_left _ hm)
  have hw := decode_represents ht hr
  have hc : c.script.Holds ρ := (holds_cat ..).mpr ⟨hs, fun t hm => ha t (List.mem_append_right _ hm)⟩
  have hi := interprets_append hw x []
  rw [List.append_nil] at hi
  exact ⟨hr, hw, (Proofs.base_iff hw x).mp (fun t hm => hl t (List.mem_append_right _ hm)),
    ((CatSmt.Staged.Ordinary.script_holds_iff c hi).mp hc).2⟩

theorem extend {n : Nat} {x : Fixed n} (c : Compiled x) (w : Choices n) (h : Passes x w) :
    ∃ τ, (script x c).Holds τ ∧ Agrees (declarations n) (encode w) τ := by
  have ht : Sorted (declarations n) (encode w) := List.all_eq_true.mp (encode_wellTyped w)
  have hi := interprets_append (encode_represents w) x []
  rw [List.append_nil] at hi
  obtain ⟨hc, ha⟩ := CatSmt.Staged.Ordinary.script_extension c ht hi h.2
  obtain ⟨hs, hc⟩ := (holds_cat ..).mp hc
  obtain ⟨Δ, hΔ⟩ := scope c
  refine ⟨_, (holds_cat ..).mpr ⟨hs, ?_⟩, ha⟩
  intro t hm
  rcases List.mem_append.mp hm with hl | hm
  · rw [hΔ]
    apply eval_append ha
    rcases List.mem_append.mp hl with hr | hb
    · exact (ranges_holds_iff (encode_wellTyped w)).mpr (encode_inRange w) t hr
    · exact (Proofs.base_iff (encode_represents w) x).mpr h.1 t hb
  · exact hc t hm

end Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Proof
