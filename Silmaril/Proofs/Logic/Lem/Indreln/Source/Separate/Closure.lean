module

public import Silmaril.Logic.Lem.Indreln.Source.Separate.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs

open Core Generation
open Elaboration (Scope World Namespace Key)

private theorem mem {A : Type} {entries : List (String × A)} {x y}
    (found : entries.lookup x = some y) : (x,y) ∈ entries := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  simp

theorem protectedRoot {ns : Namespace} {x xs k} (r : ns.Resolves (x :: xs) k)
    {keys : List Key} {ban n} (cov : covered keys n ns ban) (hk : k ∈ keys) : x ∈ ban := by
  induction n generalizing ns x xs ban with
  | zero => cases cov
  | succ n ih =>
    obtain ⟨hv, hm⟩ := Bool.and_eq_true_iff.mp cov
    cases r with
    | value h =>
      have ok := List.all_eq_true.mp hv _ (mem h)
      simpa [hk] using ok
    | child _ h r =>
      have ok := List.all_eq_true.mp hm _ (mem h)
      cases xs with
      | nil => cases r
      | cons _ _ => exact (List.not_mem_nil (ih r ok)).elim

variable {w : World} {m : Nat} {σ : Signature 0 m}
  {ctx : Context w [] σ} {ls : List String} {Γ : Ctx 0 ls.length}

private theorem empty {e} (p : Mapped.Body ctx ls Γ e) (ρ : @Env 0 _ w.types Fin.elim0 Γ)
    (h : usesLists p ≠ true) : p.demands ρ = [] := by
  induction p with
  | ordinary => rfl
  | each => exact (h rfl).elim
  | paren _ ih | block _ ih => exact ih h
  | both _ _ _ _ ih jh =>
    simp only [usesLists, Bool.or_eq_true, ne_eq, not_or] at h
    simp only [Mapped.Body.demands, ih h.1, jh h.2, List.nil_append]

variable {f : Family} {s : Scope} {rs : List Surface.Relation} {cs : List Surface.Rule}
  (g : Group f w s rs cs) (C : f.Codec w.types)

theorem at_slot (k) : (g.site C).row (g.slot k) = some (g.row k) := by
  simp [Group.site, Group.atSlot, (g.aligns k).2.2.1]

theorem local_head (k) : (g.site C).input (g.ctor k).head = none := by
  obtain ⟨j, eq⟩ := List.mem_ofFn.mp (g.aligns k).1
  have head : (g.clause k).head.rel = (g.ctor k).head := congrArg Constructor.head (g.aligns k).2.1
  rw [← head, ← eq]
  simp only [Group.site, Option.isNone_iff_eq_none.mp (g.fits j).2.2.2.2.1, Option.map_none]

variable (X : Relations w.types f.sig Fin.elim0)

private theorem enabled (k) (ρ : @Env 0 _ w.types Fin.elim0 (g.clause k).locals) :
    (instantiate (g.clause k) ρ).holds X ↔
    if h : usesLists (g.clause k).body = true then
      (g.clause k).body.holds ρ (g.library ⟨k, h⟩) X
    else (g.clause k).body.direct.holds w.runtime Fin.elim0 X ρ := by
  have a := Generation.rule_iff w.runtime Fin.elim0 (g.clause k).direct ρ X
  have hc : conjunctive (g.clause k).direct.premise = true := (g.clause k).body.conjunctive
  simp only [hc, true_and] at a
  unfold Step.holds
  rw [← and_assoc]
  change (_ ∧ _) ∧ (∀ z ∈ (g.clause k).body.demands ρ, z.holds X) ↔ _
  erw [a]
  split
  · exact (Mapped.Body.holds_iff _ _ ρ X).symm
  · rename_i h
    rw [empty _ ρ h]
    simp [Mapped.Clause.direct]

private def closedRow {c : Constructor 0 f.members.length} (r : Row w.types f.sig c) : Prop :=
  ∀ ρ, (r ρ).holds X → (r ρ).head ∈ X c.head

private theorem transport {c d : Constructor 0 f.members.length} (e : c = d) (r : Row w.types f.sig c) :
    closedRow X (e ▸ r) ↔ closedRow X r := by cases e; rfl

theorem closed : (g.site C).Closed X ↔ g.Closed C X := by
  constructor
  · rintro ⟨inputs, clauses⟩
    refine ⟨inputs, fun k ρ h => ?_⟩
    have ok := clauses _ _ (at_slot g C k) (local_head g C k)
    exact (transport X (g.aligns k).2.1 _).mp ok ρ ((enabled g X k ρ).mpr h)
  · rintro ⟨inputs, clauses⟩
    refine ⟨inputs, ?_⟩
    intro j r hit _
    change g.atSlot j = some r at hit
    obtain ⟨k, _, eq⟩ := Option.bind_eq_some_iff.mp hit
    split at eq
    · rename_i h
      subst j
      cases Option.some.inj eq
      exact (transport X (g.aligns k).2.1 _).mpr (fun ρ h => clauses k ρ ((enabled g X k ρ).mp h))
    · cases eq

end Silmaril.Logic.Lem.Indreln.Source.Separate.Proofs
