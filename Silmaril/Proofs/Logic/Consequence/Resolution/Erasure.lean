module

public import Silmaril.Logic.Consequence.Resolution.Erasure.Defs
public import Silmaril.Logic.Consequence.Gentzen.Clausal.Dimacs.Thms
public import Silmaril.Logic.Consequence.Gentzen.Core.Thms
public import Silmaril.Logic.Consequence.Refutation.Defs
import Silmaril.Proofs.Logic.Consequence.Resolution
import Mathlib.Data.List.Basic

/-! # Proofs for the theory erasure of SMT assertions -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.Resolution.Erasure

open Silmaril.Consequence (Signed)
open Silmaril.Consequence.Resolution
open Silmaril.Consequence.Resolution.Erasure
open Silmaril.Consequence.Gentzen (signedSat)
open Silmaril.Consequence.Gentzen.Clausal
open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.SAT (CNF Assignment Lit)
open Silmaril.Proofs.Logic.Consequence.Resolution (holds_neg holds_mkOr holds_mkAnd)

/-! ## The shape agrees with `Holds` -/

/-- What `Holds` says about a term with the given head. -/
def ShapeHolds (m : SE → Prop) (t : SE) : Shape → Prop
  | .top => Holds m t
  | .bot => ¬ Holds m t
  | .not a => Holds m t ↔ ¬ Holds m a
  | .or as => Holds m t ↔ ∃ a ∈ as, Holds m a
  | .and as => Holds m t ↔ ∀ a ∈ as, Holds m a
  | .atom => True

theorem shapeHolds (m : SE → Prop) : ∀ t : SE, ShapeHolds m t (shape t)
  | .atom s => by
    by_cases h₁ : s = "true"
    · subst h₁; simp [shape, ShapeHolds, Holds]
    by_cases h₂ : s = "false"
    · subst h₂; simp [shape, ShapeHolds, Holds]
    simp [shape, h₁, h₂, ShapeHolds]
  | .list [] => by simp [shape, ShapeHolds]
  | .list (.list _ :: _) => by simp [shape, ShapeHolds]
  | .list (.atom h :: as) => by
    by_cases h₁ : h = "or"
    · subst h₁
      rw [show shape (.list (.atom "or" :: as)) = .or as by simp [shape]]
      exact holds_mkOr m as
    by_cases h₂ : h = "and"
    · subst h₂
      rw [show shape (.list (.atom "and" :: as)) = .and as by simp [shape]]
      exact holds_mkAnd m as
    by_cases h₃ : h = "not"
    · subst h₃
      match as with
      | [a] =>
        rw [show shape (.list [.atom "not", a]) = .not a by simp [shape]]
        exact holds_neg m a
      | [] => simp [shape, ShapeHolds]
      | _ :: _ :: _ => simp [shape, ShapeHolds]
    simp [shape, h₁, h₂, h₃, ShapeHolds]

/-- A term read as an atom is interpreted by the valuation itself. -/
theorem holds_atom (m : SE → Prop) {t : SE} (h : shape t = .atom) : Holds m t ↔ m t := by
  unfold Holds
  split <;> simp_all [shape]

/-! ## Nodes and their closure -/

theorem nodesList_eq : ∀ as : List SE, nodesList as = as.flatMap nodes
  | [] => by simp [nodesList]
  | a :: as => by simp [nodesList, nodesList_eq as]

theorem nodes_eq : ∀ t : SE, nodes t = (shape t).children.flatMap nodes ++ [t]
  | .atom s => by
    simp only [nodes, shape]
    split_ifs <;> rfl
  | .list [] => rfl
  | .list (.list _ :: _) => rfl
  | .list (.atom h :: as) => by
    simp only [nodes, nodesList_eq, connective, shape]
    by_cases h₁ : h = "or"
    · subst h₁; simp [Shape.children]
    by_cases h₂ : h = "and"
    · subst h₂; simp [Shape.children]
    by_cases h₃ : h = "not"
    · subst h₃
      match as with
      | [a] => simp [Shape.children]
      | [] => simp [Shape.children]
      | _ :: _ :: _ => simp [Shape.children]
    simp [h₁, h₂, h₃, Shape.children]

theorem self_mem_nodes (t : SE) : t ∈ nodes t := by
  rw [nodes_eq]; simp

theorem sizeOf_child_lt : ∀ {t c : SE}, c ∈ (shape t).children → sizeOf c < sizeOf t
  | .atom s, c, h => by
    simp only [shape] at h
    split_ifs at h <;> simp [Shape.children] at h
  | .list [], c, h => by simp [shape, Shape.children] at h
  | .list (.list _ :: _), c, h => by simp [shape, Shape.children] at h
  | .list (.atom hd :: as), c, h => by
    have hc : c ∈ as := by
      simp only [shape] at h
      split_ifs at h
      · simpa [Shape.children] using h
      · simpa [Shape.children] using h
      · match as, h with
        | [a], h => simpa [Shape.children] using h
        | [], h => simp [Shape.children] at h
        | _ :: _ :: _, h => simp [Shape.children] at h
      · simp [Shape.children] at h
    have := List.sizeOf_lt_of_mem hc
    simp only [SE.list.sizeOf_spec, List.cons.sizeOf_spec]
    omega

theorem nodes_trans (s : SE) : ∀ {t : SE}, t ∈ nodes s → ∀ u ∈ nodes t, u ∈ nodes s := by
  intro t ht u hu
  rw [nodes_eq s, List.mem_append, List.mem_flatMap, List.mem_singleton] at ht
  rcases ht with ⟨c, hc, htc⟩ | rfl
  · have := sizeOf_child_lt hc
    rw [nodes_eq s]
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, nodes_trans c htc u hu⟩)
  · exact hu
termination_by sizeOf s

theorem mem_table {Γ : List SE} {t : SE} : t ∈ table Γ ↔ ∃ s ∈ Γ, t ∈ nodes s := by
  simp [table, List.mem_eraseDups, List.mem_flatMap]

theorem assertion_mem_table {Γ : List SE} {a : SE} (h : a ∈ Γ) : a ∈ table Γ :=
  mem_table.2 ⟨a, h, self_mem_nodes a⟩

theorem child_mem_table {Γ : List SE} {t c : SE} (ht : t ∈ table Γ)
    (hc : c ∈ (shape t).children) : c ∈ table Γ := by
  obtain ⟨s, hs, hts⟩ := mem_table.1 ht
  refine mem_table.2 ⟨s, hs, nodes_trans s hts c ?_⟩
  rw [nodes_eq t]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, self_mem_nodes c⟩)

/-- Every signed node in a definition is the node itself or one of its children. -/
theorem definition_atoms {t : SE} {K : List (Signed SE)} {x : Signed SE}
    (hK : K ∈ definition t) (hx : x ∈ K) : x.atom = t ∨ x.atom ∈ (shape t).children := by
  unfold definition at hK
  cases h : shape t <;> rw [h] at hK <;> simp only [Shape.children]
  · simp at hK; subst hK; simp at hx; subst hx; simp [Signed.atom]
  · simp at hK; subst hK; simp at hx; subst hx; simp [Signed.atom]
  · simp at hK; rcases hK with rfl | rfl <;> simp at hx <;> rcases hx with rfl | rfl <;>
      simp [Signed.atom]
  · simp at hK
    rcases hK with rfl | ⟨a, ha, rfl⟩
    · simp at hx; rcases hx with rfl | ⟨a, ha, rfl⟩ <;> simp [Signed.atom, *]
    · simp at hx; rcases hx with rfl | rfl <;> simp [Signed.atom, *]
  · simp at hK
    rcases hK with rfl | ⟨a, ha, rfl⟩
    · simp at hx; rcases hx with rfl | ⟨a, ha, rfl⟩ <;> simp [Signed.atom, *]
    · simp at hx; rcases hx with rfl | rfl <;> simp [Signed.atom, *]
  · simp at hK

theorem atoms_clauses_mem_table {Γ : List SE} {a : SE} (h : a ∈ Silmaril.Consequence.Gentzen.Clausal.atoms (clauses Γ)) :
    a ∈ table Γ := by
  obtain ⟨K, hK, hmem⟩ := List.mem_flatMap.1 h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hmem
  rcases List.mem_append.1 hK with hK | hK
  · obtain ⟨t, ht, hK⟩ := List.mem_flatMap.1 hK
    rcases definition_atoms hK hx with h | h
    · exact h ▸ ht
    · exact child_mem_table ht h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hK
    simp at hx; subst hx
    exact assertion_mem_table hb

/-- The table numbering is nonzero and injective on every signed node of the clauses. -/
theorem coherent (Γ : List SE) : Coherent (var Γ) (clauses Γ) where
  nonzero _ _ := Nat.succ_ne_zero _
  injOn _ ha _ _ h :=
    (List.idxOf_inj (atoms_clauses_mem_table ha)).1 (Nat.succ_injective h)

/-! ## Satisfaction maps into the clauses -/

theorem definition_sat (m : SE → Prop) (t : SE) :
    CnfSat (signedSat interpret) m (definition t) := by
  have hs := shapeHolds m t
  unfold definition
  intro K hK
  cases h : shape t <;> rw [h] at hK hs <;> simp only [ShapeHolds] at hs
  · simp at hK; subst hK; exact ⟨.pos t, by simp, hs⟩
  · simp at hK; subst hK; exact ⟨.neg t, by simp, hs⟩
  · rename_i a
    simp at hK
    rcases hK with rfl | rfl
    · by_cases ht : Holds m t
      · exact ⟨.neg a, by simp, hs.1 ht⟩
      · exact ⟨.neg t, by simp, ht⟩
    · by_cases ha : Holds m a
      · exact ⟨.pos a, by simp, ha⟩
      · exact ⟨.pos t, by simp, hs.2 ha⟩
  · rename_i as
    simp at hK
    rcases hK with rfl | ⟨a, ha, rfl⟩
    · by_cases ht : Holds m t
      · obtain ⟨a, ha, hma⟩ := hs.1 ht
        exact ⟨.pos a, by simp [ha], hma⟩
      · exact ⟨.neg t, by simp, ht⟩
    · by_cases hma : Holds m a
      · exact ⟨.pos t, by simp, hs.2 ⟨a, ha, hma⟩⟩
      · exact ⟨.neg a, by simp, hma⟩
  · rename_i as
    simp at hK
    rcases hK with rfl | ⟨a, ha, rfl⟩
    · by_cases ht : Holds m t
      · exact ⟨.pos t, by simp, ht⟩
      · have : ∃ a ∈ as, ¬ Holds m a := by
          by_contra hn; push Not at hn; exact ht (hs.2 hn)
        obtain ⟨a, ha, hma⟩ := this
        exact ⟨.neg a, by simp [ha], hma⟩
    · by_cases ht : Holds m t
      · exact ⟨.pos a, by simp, hs.1 ht a ha⟩
      · exact ⟨.neg t, by simp, ht⟩
  · simp at hK

theorem clauses_sat {Γ : List SE} {m : SE → Prop} (h : ∀ a ∈ Γ, Holds m a) :
    CnfSat (signedSat interpret) m (clauses Γ) := by
  intro K hK
  rcases List.mem_append.1 hK with hK | hK
  · obtain ⟨t, _, hK⟩ := List.mem_flatMap.1 hK
    exact definition_sat m t K hK
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hK
    exact ⟨.pos a, by simp, h a ha⟩

/-! ## The induced assignment -/

theorem assignment_var {Γ : List SE} {m : SE → Prop} {t : SE} (ht : t ∈ table Γ) :
    assignment Γ m (var Γ t) = true ↔ Holds m t := by
  classical
  simp only [assignment, decide_eq_true_eq]
  refine ⟨fun ⟨s, hs, hv, hm⟩ => ?_, fun hm => ⟨t, ht, rfl, hm⟩⟩
  have : s = t := (List.idxOf_inj hs).1 (Nat.succ_injective hv)
  exact this ▸ hm

theorem eval_assignment {Γ : List SE} {m : SE → Prop} (h : ∀ a ∈ Γ, Holds m a) :
    (cnf Γ).eval (assignment Γ m) = true := by
  rw [← cnfSat_litSat_iff]
  intro K' hK'
  obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hK'
  obtain ⟨x, hx, hsx⟩ := clauses_sat h K hK
  refine ⟨encLit (var Γ) x, List.mem_map_of_mem hx, ?_⟩
  have ha := atoms_clauses_mem_table (List.mem_flatMap.2 ⟨K, hK, List.mem_map_of_mem hx⟩)
  cases x with
  | pos a =>
    have ha' : a ∈ table Γ := ha
    have hv := (assignment_var ha').2 hsx
    have hpos : (0 : Int) < ((var Γ a : Nat) : Int) := by simp [var]
    simp only [litSat, Lit.eval, Lit.var, Lit.pos, encLit, Int.natAbs_natCast, hv, hpos,
      decide_true, beq_self_eq_true]
  | neg a =>
    have ha' : a ∈ table Γ := ha
    have hv : assignment Γ m (var Γ a) = false := by
      cases e : assignment Γ m (var Γ a)
      · rfl
      · exact absurd ((assignment_var ha').1 e) hsx
    have hneg : ¬ (0 : Int) < -((var Γ a : Nat) : Int) := by simp
    simp only [litSat, Lit.eval, Lit.var, Lit.pos, encLit, Int.natAbs_neg, Int.natAbs_natCast, hv,
      hneg, decide_false, beq_self_eq_true]

end Silmaril.Proofs.Logic.Consequence.Resolution.Erasure
