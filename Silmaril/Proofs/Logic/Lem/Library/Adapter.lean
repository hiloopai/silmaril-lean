module

public import Silmaril.Logic.Lem.Library.Adapter.Defs

public section
namespace Silmaril.Logic.Lem.Library.Adapter.Proofs
open Core Elaboration

variable {w v : World} {base : TypeModel} {e : Symbol}

theorem realized (f : Extension w v) (h : e.Realized base w.frame) :
    e.Realized base v.frame := by
  obtain ⟨hd, c, lookup, val⟩ := h
  refine ⟨f.types_eq.trans hd, f.hom _ c, f.lookup lookup, fun δ => ?_⟩
  exact (congrFun (congrFun (congrFun (f.runtimeAt_reduct hd) e.scheme) c) δ).trans (val δ)

theorem imports_iff {t s span ts names p before after} :
    Declaration t base before s ⟨span, .backendModules .openImport ts names⟩ p after ↔
      selected t ts = true ∧ theoryImports t s.path = some names ∧ p = importSite ∧ after = before := by
  constructor
  · intro h
    cases h with
    | imports on site => exact ⟨on, site, rfl, rfl⟩
    | symbol h _ _ =>
      cases h with
      | external bad _ => cases bad
      | boolean bad => cases bad
  · rintro ⟨on, site, rfl, rfl⟩
    exact .imports on site

theorem named {t before after s d p} (h : Declaration t base before s d p after)
    (named : p.values ≠ []) :
    ∃ e, Origin t before s d e ∧ p = e.publication ∧ e.Realized base after := by
  cases h with
  | symbol source _ value => exact ⟨_, source, rfl, value⟩
  | opaqueType | imports | rename | representation => exact (named rfl).elim

theorem governedUnion {a b : Rules} {s d p} (same : a.target = b.target)
    (ha : Governed a base s d p) (hb : Governed b base s d p) :
    Governed (a.union b same) base s d p := by
  intro w v h
  rcases h with (l | r) | ⟨cs, l | r⟩
  · exact ha w v (.inl l)
  · exact same.symm ▸ hb w v (.inl r)
  · exact ha w v (.inr ⟨cs, l⟩)
  · exact same.symm ▸ hb w v (.inr ⟨cs, r⟩)

theorem literalUnion {a b : Rules} {node} (same : a.target = b.target)
    (ha : GovernedLiteral a base node) (hb : GovernedLiteral b base node) :
    GovernedLiteral (a.union b same) base node := by
  intro w ns ps ls Γ ty u h
  rcases h with (l | r) | ⟨cs, l | r⟩
  · exact ha w ns ps ls Γ ty u (.inl l)
  · exact hb w ns ps ls Γ ty u (.inl r)
  · exact ha w ns ps ls Γ ty u (.inr ⟨cs, l⟩)
  · exact hb w ns ps ls Γ ty u (.inr ⟨cs, r⟩)

theorem installedIn {r D inputs s d p} (b : DevelopmentWith r D inputs)
    (only : Governed r base s d p)
    (job : Job.install s d p ∈ b.files.jobs) (namedValue : p.values ≠ []) :
    ∃ before e, Origin r.target before s d e ∧ p = e.publication ∧ e.Realized base b.world.frame := by
  obtain ⟨w, i, tail, _⟩ := b.installed job
  have hr : w.rules = some r :=
    (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨_, reg, h⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  have proof := only _ _ (h.imp_right fun ⟨cs, step, _⟩ => ⟨cs, step⟩)
  obtain ⟨e, source, pub, value⟩ := named proof.2 namedValue
  exact ⟨_, e, source, pub, realized tail value⟩

private theorem injectiveOn {xs : List Symbol} {a b : Symbol} (h : (xs.map Symbol.key).Nodup)
    (ha : a ∈ xs) (hb : b ∈ xs) (same : a.key = b.key) : a = b := by
  induction xs with
  | nil => cases ha
  | cons c xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map] at *
    grind

private theorem catalogKeys : (symbols.map Symbol.key).Nodup := by decide +kernel

private theorem catalog (e : Symbol) : e ∈ symbols := by
  cases e with
  | failwith => exact List.mem_append_left _ (List.mem_cons_self ..)
  | scalar e =>
    have mem : e ∈ Scalar.externals := by
      cases e with
      | fromNumeral k => cases k <;> decide
      | arithmetic k op | comparison k op => cases k <;> cases op <;> decide
      | _ => decide
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))
  | boolean o =>
    have mem : o ∈ Boolean.ops := by
      cases o with
      | neg => decide
      | bin b => cases b <;> decide
    exact List.mem_append_right _ (List.mem_map_of_mem mem)

private theorem canonical {t before s d} (h : Origin t before s d e) :
    s.key e.name = e.key := by
  cases h with
  | external spec _ =>
    generalize d.val = node at spec
    cases spec with
    | intro _ key _ _ => simp [Symbol.name, ← key, Scope.key]
  | boolean _ key _ _ _ => simp [Symbol.name, Symbol.key, ← key, Scope.key]

theorem installedSymbol {r D inputs s d} (b : DevelopmentWith r D inputs)
    (only : Governed r base s d e.publication)
    (job : Job.install s d e.publication ∈ b.files.jobs)
    (owner : s.key e.name = e.key) :
    (∃ before, Origin r.target before s d e) ∧ e.Realized base b.world.frame := by
  obtain ⟨w, a, source, pub, h⟩ := installedIn b only job (List.cons_ne_nil _ _)
  have spelling : e.name = a.name := (List.cons.inj (congrArg Publication.values pub)).1
  have key := owner.symm.trans ((congrArg s.key spelling).trans (canonical source))
  cases injectiveOn catalogKeys (catalog e) (catalog a) key
  exact ⟨⟨w, source⟩, h⟩

theorem literal {n d : Nat} {Γ : Ctx n d} {node a} {u : Term w.frag Γ a} (f : Extension w v)
    (hd : w.types = Scalar.types base) (h : Literal (w.runtimeAt hd) Γ node a u) :
    Literal (v.runtimeAt (f.types_eq.trans hd)) Γ node a (u.map f.hom) := by
  cases h <;> constructor <;> intro δ ρ <;>
    simp only [Term.eval_map, f.runtimeAt_reduct hd] <;> apply_assumption

theorem checkedLiteralIn {w : World} {base : TypeModel} {r} (hr : w.rules = some r)
    (hd : w.types = Scalar.types base) {ns ps ls Γ node a}
    (u : Checked w ns ps ls Γ node a) (h : reserved node = true) (only : GovernedLiteral r base node) :
    Literal (w.runtimeAt hd) Γ node a u.term := by
  obtain ⟨u, hu⟩ := u
  change Literal (w.runtimeAt hd) Γ node a u
  generalize he : u.erase = l at hu
  cases hu with
  | adapter v f r b hr' proof =>
    cases Option.some.inj (hr'.symm.trans (f.rules_eq.symm.trans hr))
    obtain ⟨_, law⟩ := only _ _ _ _ _ _ _ (.inl proof)
    cases Term.erase_injective he
    exact literal f _ law
  | step v f r b cs hr' proof _ =>
    cases Option.some.inj (hr'.symm.trans (f.rules_eq.symm.trans hr))
    obtain ⟨_, law⟩ := only v.frame ns ps ls Γ a b (.inr ⟨cs, proof⟩)
    cases Term.erase_injective he
    exact literal f _ law
  | _ => cases h

end Silmaril.Logic.Lem.Library.Adapter.Proofs
