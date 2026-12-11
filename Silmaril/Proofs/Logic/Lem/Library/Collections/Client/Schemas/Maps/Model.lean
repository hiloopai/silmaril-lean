module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Defs

/-! # Evaluating dictionary-prefixed symbols at arbitrary type assignments -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
open Core Elaboration Literals Directives

private theorem retained (D : TypeModel) (c : TypeCtor) (m : c.Meaning) (hm : D.interpret c = m) :
    D = D.bind c m := by
  refine congrArg TypeModel.mk (funext fun k => ?_)
  by_cases same : c = k
  · subst k; exact hm.trans (D.bind_self c m).symm
  · exact (D.bind_other same m).symm

theorem transparent {D : TypeModel} (h : Carriers D) : D = types D :=
  (retained D _ _ h.sets).trans (congrArg (fun d => d.bind Sugar.Sets.head Sugar.Sets.meaning) (retained D _ _ h.maps))

variable {w : World} (i : Input w) {n d : Nat} {Γ : Ctx n d} {a : Ty n}

theorem transfer {D : TypeModel} (h : w.types = D) (s : Sentence w.frag) :
    s.holds (Development.runtime w) ↔ s.holds ⟨D, w.runtimeAt h⟩ := by cases h; rfl

theorem closed {D : TypeModel} (M : @Model D w.frag) (x : Closed w .bool) :
    (formula x).holds ⟨D, M⟩ ↔ @Term.value _ D _ _ M x Fin.elim0 = true := by
  constructor
  · exact fun h => h _ _
  · intro h δ ρ
    change TyEnv 0 at δ
    cases Subsingleton.elim δ Fin.elim0
    change @Env 0 0 D Fin.elim0 Fin.elim0 at ρ
    cases show ρ = (fun j => j.elim0) from funext fun j => j.elim0
    exact h

private theorem agrees (w : World) (t : Surface.Target) : @Inline.Rules.Agrees _ w.types (rules w t) w.runtime := by
  intro s c u h
  unfold rules at h
  split at h
  · split at h
    · exact Recursion.Ranked.saved_agrees w s c u h
    · cases h
  · cases h

theorem expand_eval {D : TypeModel} (eq : w.types = D) (t : Surface.Target) (v : Term w.frag Γ a)
    (δ : TyEnv n) (ρ : @Env _ _ D δ Γ) :
    (expand w t v).eval (w.runtimeAt eq) δ ρ = v.eval (w.runtimeAt eq) δ ρ := by
  cases eq
  let _ := w.types
  change (expand w t v).eval w.runtime δ ρ = v.eval w.runtime δ ρ
  simp only [expand, Linker.eval_beta, Inline.eval_rules _ _ _ (agrees w t)]

theorem expanded (t : Surface.Target) (s : Sentence w.frag) :
    ({s with body := expand w t s.body} : Sentence _).holds (Development.runtime w) ↔
      s.holds (Development.runtime w) := by
  let _ := w.types
  exact forall_congr' fun δ => forall_congr' fun ρ =>
    (congrArg (· = true) (expand_eval rfl t s.body δ ρ)).to_iff

open Library.Standard.Numeral (op publishes) in
theorem numeral {t ss} (d : Standard.Linked t ss)
    (s : Shallow.Value d.development op.key op.scheme) (name : s.key = op.key)
    (live : d.development.files.jobs.any publishes)
    (hd : d.development.world.types = Scalar.types d.prepared.types)
    (lib : Library.Adapter.Imports d.prepared.types d.development.world hd) (k : Nat) :
    letI := Scalar.types d.prepared.types
    Equations.value (.app ((Ref.mk _ s.symbol Fin.elim0).term rfl) ((Scalar.payload k).map lib.scalar.hom)) = k := by
  have inst : op.Realized d.prepared.types d.development.world.frame := by
    obtain ⟨⟨u, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp live <;> try cases hit
    cases n <;> try cases hit
    obtain ⟨scope, rfl⟩ := of_decide_eq_true hit
    exact (d.external (e := op) mem scope).2
  obtain ⟨_, c, hc, law⟩ := inst
  have lookup := s.found
  rw [name] at lookup
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (lookup.symm.trans hc))).2
  let _ := Scalar.types d.prepared.types
  let f : Ref d.development.world.frag 0 := ⟨_, s.symbol, Fin.elim0⟩
  have same {D' : TypeModel} (eq : d.development.world.types = D')
      (u : Closed d.development.world .nat) :
      Equations.value u = @Term.value _ D' _ _ (d.development.world.runtimeAt eq) u Fin.elim0 := by cases eq; rfl
  erw [same hd]
  simp only [Term.value, Term.eval]
  erw [lib.scalar.eval]
  erw [eq_of_heq (f.eval_term rfl (d.development.world.runtimeAt hd) Fin.elim0 (Recursion.emptyEnv _))]
  exact congrFun (law _) k

theorem transported {D E : TypeModel} (e : D = E) (c : Carriers D) (z : Carriers E)
    (t : Surface.Target) (r : Option (Indreln.Source.Adapter.Results D)) (off : Supply D) (o : Op)
    (h : ∃ f, c.mathematical t r off o = some f ∧ Realized o f w.frame) :
    ∃ f, z.mathematical t (e ▸ r) (e ▸ off) o = some f ∧ Realized o f w.frame := by cases e; exact h

variable {i} {o : Op}

theorem imported (u : Slot i o) {f : o.Value (types i.base)}
    (eq : (carriers i.base).mathematical i.target i.codec i.off o = some f)
    (δ : TyEnv o.profile.plain.arity) : i.model o.profile.lower u.val.sym δ = lift o f δ := by
  obtain ⟨g, h, hd, c, hc, law⟩ := i.installed o u.property
  cases Option.some.inj (eq.symm.trans h)
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (u.val.named.symm.trans hc))).2
  exact law δ

variable (δ : TyEnv n) (ρ : @Env _ _ (types i.base) δ Γ) (x y : Ty n)

theorem specialize (u : Slot i o) {f : o.Value (types i.base)}
    (ok : (carriers i.base).mathematical i.target i.codec i.off o = some f)
    (ty : (ref₂ u.val x y).type = a) :
    letI := types i.base
    HEq (((ref₂ u.val x y).term ty).eval i.model δ ρ)
      (lift o f (fun j => ((ref₂ u.val x y).args j).denote δ)) := by
  let _ := types i.base
  exact ((ref₂ u.val x y).eval_term ty i.model δ ρ).trans (heq_of_eq (imported u ok _))

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Proofs
