module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Indreln.Source.Syntax.Tree.Thms
import Silmaril.Logic.Lem.Standard.Thms
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Lean.Util.CollectAxioms

/-! # A mutual group with a repeated premise and a missing seed -/

namespace Silmaril.Logic.Lem.Indreln.Source.Syntax.Tests
open Core Silmaril.Semantics
open scoped Shallow

private def files := lem_files% ["branch.lem" => "
indreln [P : bool -> bool] and [Q : bool -> bool]
  seed : forall. true ==> P true
  and branch : forall. P true && P true ==> Q true
  and back : forall. Q false ==> Q false
", "client.lem" => "open import Branch
assert step : Q true
assert absent : Q false
"]

private def decl := (files.val.head?.get (by lem_rfl)).decls.head?.get (by lem_rfl)
private def w := Elaboration.World.start (Adapter.policy .isabelle) .unit
private def s : Elaboration.Scope := {path := ["Branch"], visible := .mk [] [] []}
private def group := (linkDecl {} w s .isabelle decl).toOption.get (by lem_rfl)
private def b := group.linked

local instance : TypeModel := w.types
private def δ : TyEnv b.ps.length := fun _ => ⟨Bool, false⟩
private def k0 : Fin group.rules.length := ⟨0, of_decide_eq_true (by lem_rfl)⟩
private def k1 : Fin group.rules.length := ⟨1, of_decide_eq_true (by lem_rfl)⟩
private def k2 : Fin group.rules.length := ⟨2, of_decide_eq_true (by lem_rfl)⟩
private def ρ (k : Fin group.rules.length) : Env δ (b.clauses k).locals.types :=
  fun i => (((b.clauses k).locals.types i).denote δ).point
private def head (k : Fin group.rules.length) := (b.clauses k).head.fact w.runtime δ (ρ k)
private def children (k : Fin group.rules.length) :=
  (Generation.calls (b.clauses k).premise).map (fun a => a.fact w.runtime δ (ρ k))
private theorem checked (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t files.val).toOption.isSome = true := by
  rcases h with rfl | rfl <;> lem_rfl
private theorem arity : ∀ i, (b.sig i).arity = 1 :=
  of_decide_eq_true (by lem_rfl)

private def arg (i) : Fin (b.sig i).arity := ⟨0, by rw [arity]; decide⟩

private theorem slot : ∀ i, (b.sig i).types (arg i) = .bool :=
  of_decide_eq_true (by lem_rfl)

private def obs (f : Fact w.types b.sig δ) : Nat × Bool :=
  (f.1.val, show Val δ .bool from slot f.1 ▸ f.2 (arg f.1))

private theorem obs_inj : Function.Injective obs := by
  rintro ⟨i, xs⟩ ⟨j, ys⟩ e
  have h : i = j := Fin.ext (congrArg Prod.fst e)
  subst j
  have hv : (slot i ▸ xs (arg i) : Val δ .bool) = slot i ▸ ys (arg i) := congrArg Prod.snd e
  congr 1
  funext k
  have he : k = arg i := Fin.ext (by have := k.isLt; have := arity i; change k.val = 0; omega)
  subst k
  exact eq_of_heq (by simpa using heq_of_eq hv)

private theorem names : [k0, k1, k2].map (obs ∘ head) = [(0, true), (1, true), (1, false)] := by lem_rfl

private theorem branch : children k1 = [head k0, head k0] := by
  apply obs_inj.list_map
  exact (show (children k1).map obs = [(0, true), (0, true)] by lem_rfl).trans (by lem_rfl)

open Reconstruction.Expression
private noncomputable def rules :=
  ground w.runtime δ (Installed.interpret w.runtime δ) (read b).clauses

private theorem mem (q) : q ∈ rules ↔ b.Produces w.runtime δ q.premises q.conclusion :=
  (read b).ground_iff ⟨w.dataLaw rfl, w.listsLaw rfl, Installed.realizes _ _⟩ q

/-- Before taking the least solution, the branch tests the same
seed twice. Changing its candidate value changes the premise. -/
private theorem candidate (v : Reading b) :
    ∃ η, ∀ (X : Fact w.types b.sig δ → Bool),
      (v.clauses k1).premise.tree.denote w.runtime δ
        (interpret δ (Installed.interpret w.runtime δ) X) η = true ↔ X (head k0) = true := by
  have raw : ∃ η, Generation.guards w.runtime δ η (b.clauses k1).premise = true ∧
      (Generation.calls (b.clauses k1).premise).map (fun a => a.fact w.runtime δ η) = [head k0, head k0] :=
    ⟨ρ k1, by lem_rfl, branch⟩
  rw [← v.emits k1] at raw
  obtain ⟨η, hg, hc⟩ := raw
  change Env δ (v.clauses k1).ctx at η
  refine ⟨η, fun X => ?_⟩
  have law : Laws (c := context {} w s group.members b.ps b.sig)
      w.runtime δ (Installed.interpret w.runtime δ) :=
    ⟨w.dataLaw rfl, w.listsLaw rfl, Installed.realizes _ _⟩
  obtain ⟨guards, calls⟩ := (v.clauses k1).premise.eval_emit law η
  rw [Premise.tree_iff, guards.symm.trans hg, calls.symm.trans hc]
  simp

private theorem step : SOS.Derives rules (head k1) := by
  have seed : SOS.Derives rules (head k0) := SOS.Derives.apply (r := ⟨[], head k0⟩)
    ((mem _).mpr ⟨k0, ρ k0, by lem_rfl, by lem_rfl, rfl⟩) (by simp)
  exact SOS.Derives.apply (r := ⟨[head k0, head k0], head k1⟩)
    ((mem _).mpr ⟨k1, ρ k1, by lem_rfl, branch, rfl⟩) (by simp [seed])

private theorem noFalse : ¬ SOS.Derives rules (head k2) := by
  have empty : ∀ k, (b.clauses k).locals.arity = 0 := of_decide_eq_true (by lem_rfl)
  have needs : ∀ k, (obs (head k)).2 = true ∨ (1, false) ∈ (children k).map obs :=
    of_decide_eq_true (by lem_rfl)
  have inv : SOS.Closed rules (fun x => (obs x).2 = true) := by
    intro q hq all
    obtain ⟨k, η, _, hl, he⟩ := (mem q).mp hq
    have e : η = ρ k := funext fun i => (i.cast (empty k)).elim0
    subst η
    rcases needs k with hz | hz
    · exact he ▸ hz
    · obtain ⟨x, hx, hv⟩ := List.mem_map.mp hz
      have eq : (obs x).2 = true := all x (hl ▸ hx)
      rw [hv] at eq
      cases eq
  intro h
  exact Bool.false_ne_true ((show false = (obs (head k2)).2 by lem_rfl).trans (h.least inv))

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (Standard.linkFiles t files.val).toOption.map (fun d => d.2.claims.map Elaboration.Claim.run) ==
    some [true, false]

private theorem imported (t : Surface.Target) (h : t = .hol ∨ t = .isabelle) :
    let d := files.standard t (checked t h)
    Nonempty (Group d.prepared.rules d.development.world ["Branch"] group.members group.rules) := by
  let d := files.standard t (checked t h)
  apply source_relations d.prepared.ownsRelations d.development (ts := group.targets)
  · refine ⟨files.val.head?.get (by lem_rfl), List.mem_cons_self, "Branch", by lem_rfl, ?_⟩
    rw [← group.original]
    exact .head
  · change Elaboration.selected t group.targets = true
    rcases h with rfl | rfl <;> lem_rfl

run_elab do
  for n in [``names, ``branch, ``candidate, ``Premise.holds_iff, ``step, ``noFalse, ``imported, ``Group.accepts_iff, ``Group.witness_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Syntax.Tests
