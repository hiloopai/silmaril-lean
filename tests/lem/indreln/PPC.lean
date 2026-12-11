module

public import tests.lem.standard.Supplements
public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Thms
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter

/-! # Source and policy evidence shared by the pinned PPC rule checks -/

@[expose] public section
namespace PPCRules
open Silmaril.Logic.Lem Core Indreln Indreln.Source Elaboration

theorem unfoldr_owns : Source.Adapter.OwnsRelations (Library.Lists.Unfoldr.rules .isabelle) := by
  intro w s span ts rs rules pub v _ h
  cases h with
  | inl h => exact (Bool.false_ne_true h.2.1).elim
  | inr h => exact h.choose_spec.elim

theorem types_owns : Source.Adapter.OwnsRelations (Unavailable.Signatures.rules .isabelle ["MachineDefTypes"]) := by
  intro w s span ts rs rules pub v _ h
  cases h with
  | inl h => cases h.1
  | inr h => exact h.choose_spec.elim

private theorem partialOwn {p q} (h : Source.Adapter.OwnsRelations q) :
    Source.Adapter.OwnsRelations (Pattern.Partial.rules p q) := h

theorem partial_owns (p : Standard.Prepared .isabelle) : Source.Adapter.OwnsRelations
    (Pattern.Partial.rules p.patterns ((Library.Lists.Unfoldr.rules .isabelle).union p.rules rfl)) :=
  partialOwn (unfoldr_owns.union p.ownsRelations rfl)

/-- A canonical final predicate and the exact graph of its truth set.
Earlier terms are interpreted by the preserved runtime. -/
def Enabled (v : World) (path : Key) (rs : List Surface.Relation) (rules : List Surface.Rule) : Prop :=
  ∃ (w : World) (s : Scope) (b : Source.Linked (Source.Adapter.environment s) w s rs rules)
    (e : v.types = w.types) (f : Hom (w.frag.sum (Source.Adapter.fragment b)) v.frag),
    s.path = path ∧
    letI := w.types
    let Y := (v.frame.runtimeAt e).reduct (Hom.right.comp f)
    (v.frame.runtimeAt e).reduct (Hom.left.comp f) = w.runtime ∧
    (∀ i, v.lookup (s.key (Source.memberNames rs i)) =
      some (Entry.map (Hom.right.comp f) ⟨_, .rel i⟩)) ∧
    ∀ δ (i : Fin rs.length) (xs : Args w.types b.sig δ i),
      Binders.applyPred (b.sig i).types (Y _ (.rel i) δ) xs = true ↔ ∃ k ρ,
        Generation.guards w.runtime δ ρ (b.clauses k).premise = true ∧
        (b.clauses k).head.fact w.runtime δ ρ = ⟨i, xs⟩

theorem enabled {v path rs rules} (real : Source.Adapter.Realized v path rs rules)
    (no : GuardsOnly rs rules) : Enabled v path rs rules := by
  obtain ⟨w, s, b, hp, ha, e, f, hold, hi, hk⟩ := real
  exact ⟨w, s, b, e, f, hp, hold, fun i => hk ⟨_, .rel i⟩, hi.guards_iff no⟩

theorem occurs {ds : List Surface.Decl} {d path} (h : d ∈ ds) :
    Occurs d.val path ds path := by
  induction h with
  | head => exact .head
  | tail _ _ ih => exact .tail ih

section
variable {src : String × String} {f : Surface.File}

theorem contains_file {ss inputs} (hs : src ∈ ss) (hf : Surface.parseFileNamed src.1 src.2 = .ok f)
    (h : parseSources ss = .ok inputs) : f ∈ inputs := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hs
  obtain ⟨n, t⟩ := src
  rw [parseSources, List.mapM_append, List.mapM_cons, ← parseSources.eq_1, ← parseSources.eq_1] at h
  dsimp only at h hf
  rw [hf] at h
  cases hl : parseSources l <;> cases hr : parseSources r <;> rw [hl, hr] at h
  all_goals cases h
  simp

end

/-- For each clause, the ordered context is shared with the premise.
Every display in the conclusion has a Standard source interpretation
for the corresponding typed argument of the very same clause. -/
def DisplayMeaning {w : World} {s : Scope} {members rules}
    (p : Standard.Prepared .isabelle) (b : Linked (Source.Adapter.environment s) w s members rules)
    (k : Fin rules.length) : Prop :=
    let r := rules.get k
    let c := context (Source.Adapter.environment s) w s members b.ps b.sig
    ∃ Γ premise a, b.clauses k = ⟨r.name.val, ⟨(localNames r).length, Γ⟩, premise, a⟩ ∧
      LocalScope c (localNames r) ∧ PremiseLinks c (localNames r) Γ r.premise.val premise ∧
      ∃ h : r.args.length = (b.sig a.rel).arity,
        ∀ j xs, (r.args.get (j.cast h.symm)).val = .set xs →
          Sugar.Adapter.Origin p.sugar w s.visible b.ps (localNames r) Γ
            (.set xs) ((b.sig a.rel).types j) (a.args j).erase

theorem display_meaning {w : World} {s : Scope} {members rules} (p : Standard.Prepared .isabelle)
    (b : Linked (Source.Adapter.environment s) w s members rules) {policy}
    (hr : w.rules = some policy) (governs : Sugar.Adapter.Governed p.sugar policy)
    (k : Fin rules.length) : DisplayMeaning p b k := by
  obtain ⟨Γ, prem, a, eq, hs, _, hp, _, ar, args⟩ := (b.links k).scoped
  refine ⟨Γ, prem, a, eq, hs, hp, ar, fun j xs shape => ?_⟩
  have low := (args j).lowers
  rw [shape] at low
  exact Sugar.Adapter.origin_of_governed governs low hr rfl

end PPCRules
