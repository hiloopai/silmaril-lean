module

public import Silmaril.Logic.Lem.Indreln.Source.Defs
public import Silmaril.Logic.Lem.Indreln.Thms
import Silmaril.Logic.Lem.Indreln.Source.Expression.Thms
import Silmaril.Logic.Lem.Indreln.Generation.Thms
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

private theorem spineRef {e x xs} (h : Spine e x xs) : Refers x e := by
  induction h with
  | ident => exact .ident rfl
  | app _ ih => exact .fn ih
  | paren _ ih => exact .paren ih
  | block _ ih => exact .block ih

private theorem noCalls {e p} (h : PremiseLinks c ls Γ e p)
    (free : ∀ x, Refers x e → x ∉ List.ofFn c.names) : Generation.calls p = [] := by
  induction h with
  | test => rfl
  | call hs ha =>
    exact (free _ (spineRef hs) (List.mem_ofFn.mpr ⟨_, ha.1.symm⟩)).elim
  | both _ _ _ _ l r =>
    rw [Generation.calls, l (fun x hx => free x (.binop (.fn (.arg hx)))),
      r (fun x hx => free x (.binop (.arg hx)))]
    rfl
  | paren _ ih => exact ih fun x hx => free x (.paren hx)
  | block _ ih => exact ih fun x hx => free x (.block hx)

theorem rule_noCalls {types r v} (h : RuleLinks c types r v)
    (ho : Ordinary (List.ofFn c.names) r.premise.val) : Generation.calls v.premise = [] := by
  cases h with
  | mk _ _ _ hp _ => exact noCalls hp fun _ ref => ho.excludes ref

variable (b : Linked E w s rs rules)

theorem guards_iff {T : TypeModel} (M : Model w.frag) (δ : TyEnv b.ps.length)
    (h : GuardsOnly rs rules) (i : Fin rs.length) (xs : Args T b.sig δ i) :
    xs ∈ b.block.denotes M δ i ↔ ∃ k ρ,
      Generation.guards M δ ρ (b.clauses k).premise = true ∧ (b.clauses k).head.fact M δ ρ = ⟨i, xs⟩ := by
  let X := b.block.denotes M δ
  have inst (k) (ρ : Env δ (b.clauses k).locals.types) :
      (b.clauses k).premise.holds M δ X ρ ↔ Generation.guards M δ ρ (b.clauses k).premise = true := by
    have hc := (restricted (b.links k)).2.2.2.2
    have hn := rule_noCalls (b.links k) (h k)
    have iff := Generation.rule_iff M δ (b.clauses k) ρ X
    exact ⟨fun hp => (iff.mpr ⟨hc, hp⟩).1, fun hg =>
      (iff.mp ⟨hg, fun j => (j.cast (congrArg List.length hn)).elim0⟩).2⟩
  rw [← b.block.unfold M δ]
  constructor
  · rintro ⟨r, hr, ρ, hp, eq⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨k, ρ, (inst k ρ).mp hp, eq⟩
  · rintro ⟨k, ρ, hg, eq⟩
    exact ⟨b.clauses k, List.mem_ofFn.mpr ⟨k, rfl⟩, ρ, (inst k ρ).mpr hg, eq⟩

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
