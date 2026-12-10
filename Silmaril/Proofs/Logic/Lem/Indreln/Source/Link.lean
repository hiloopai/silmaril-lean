module

public import Silmaril.Logic.Lem.Indreln.Source.Defs
import Mathlib.Data.List.FinRange

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Proofs

open Core
open Elaboration (World Scope Key Entry)
open Generation (conjunctive)

variable {E : Environment} {w : World} {s : Scope} {rs : List Surface.Relation}
  {rules : List Surface.Rule} {ps ls : List String} {m : Nat} {σ : Signature ps.length m}
  {c : Context w ps σ} {Γ : Ctx ps.length ls.length}

theorem saturated {x xs a} (h : AtomLinks c ls Γ x xs a) :
    Saturated c.names (fun i => (σ i).arity) x xs := by
  obtain ⟨hn, ha, ht⟩ := h
  refine ⟨a.rel, hn, ha, ?_⟩
  intro t hm
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
  exact (ht (j.cast ha)).1

theorem positive {e p} (h : PremiseLinks c ls Γ e p) :
    Positive c.names (fun i => (σ i).arity) e ∧ conjunctive p = true := by
  induction h with
  | test ht => exact ⟨.test ht.1, rfl⟩
  | call hs ha => exact ⟨.call hs (saturated ha), rfl⟩
  | both ho _ _ _ l r => exact ⟨.both ho l.1 r.1, by simp [conjunctive, l.2, r.2]⟩
  | paren _ ih => exact ⟨.paren ih.1, ih.2⟩
  | block _ ih => exact ⟨.block ih.1, ih.2⟩

theorem restricted {types r v} (h : RuleLinks c types r v) :
    LocalScope c (localNames r) ∧ r.name.val = v.name ∧
      Saturated c.names (fun i => (σ i).arity) r.relation.val r.args ∧
      Positive c.names (fun i => (σ i).arity) r.premise.val ∧ conjunctive v.premise = true := by
  cases h with
  | mk _ hs _ hp ha => exact ⟨hs, rfl, saturated ha, positive hp⟩

variable (b : Linked E w s rs rules)

theorem lookup_rel (i : Fin rs.length) :
    b.lookup (b.key i) = some ⟨_, .inr (Symbol.rel i)⟩ := by
  simp only [Linked.lookup, Linked.worldWith, World.batch, Linked.relationAt]
  cases he : (List.finRange rs.length).find? (fun j => b.key j == b.key i) with
  | none => exact False.elim (List.find?_eq_none.mp he i (List.mem_finRange i) (by simp))
  | some j =>
      have hk := List.find?_some he
      have eq : b.key j = b.key i := beq_iff_eq.mp hk
      have hn : b.block.names j = b.block.names i := List.singleton_inj.mp (List.append_cancel_left eq)
      have : j = i := List.nodup_ofFn.mp b.wf.2.1 hn
      subst j
      rfl

theorem lookup_old {k : Key} {e : Entry w.frag} (h : w.lookup k = some e) :
    b.lookup k = some (Entry.map Hom.left e) := by
  simp only [Linked.lookup, Linked.worldWith, World.batch, Linked.relationAt]
  cases he : (List.finRange rs.length).find? (fun j => b.key j == k) with
  | none => simp [h]
  | some j =>
      have hk := List.find?_some he
      have eq : b.key j = k := beq_iff_eq.mp hk
      have hf : (w.lookup (b.key j)).isNone :=
        b.fresh.2.2.1 _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
      rw [eq, h] at hf
      cases hf

end Silmaril.Logic.Lem.Indreln.Source.Proofs
