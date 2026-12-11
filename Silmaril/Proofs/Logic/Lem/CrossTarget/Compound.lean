module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Defs
import Mathlib.Data.List.Nodup

namespace Silmaril.Logic.Lem.CrossTarget.Compound.Proofs
open Core Elaboration
variable {l r w : World} {D : TypeModel} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

private theorem at_heq (e : w.types = D) (s) (c : w.frag.Const s) :
    HEq (w.runtimeAt e s c) (w.runtime s c) := by cases e; rfl

public theorem rename_eq (pairs : List (Pair l r)) (types : l.types = r.types) :
    letI := l.types
    (l.runtime.sum (r.runtimeAt types.symm)).reduct (rename pairs) = l.runtime := by
  let _ := l.types
  funext s c
  unfold Model.reduct rename
  cases pairs.findSome? (fun p => p.image? s c) with
  | none => rfl
  | some b => exact eq_of_heq ((at_heq types.symm s b.val).trans b.property.symm)

private theorem savedExcept_agrees (keep : List Key) :
    @Directives.Inline.Rules.Agrees _ w.types (savedExcept w keep) w.runtime := by
  intro s c t h
  unfold savedExcept at h
  dsimp only at h
  split_ifs at h
  exact Recursion.Ranked.saved_agrees w s c t h

private theorem expand_eq (e : w.types = D) (k : Nat) (keep : List Key) (t : Term w.frag Γ a)
    (δ : TyEnv n) (ρ : @Env _ _ D δ Γ) :
    letI := D
    (expand w t k keep).eval (w.runtimeAt e) δ ρ = t.eval (w.runtimeAt e) δ ρ := by
  subst D
  let _ := w.types
  induction k generalizing t with
  | zero => exact Directives.Linker.eval_beta _ _ _ _
  | succ k ih =>
    rw [expand, ih]
    exact Directives.Inline.eval_rules _ _ _ (savedExcept_agrees keep) _ _

public theorem expand_value {s : Scheme} (b : Body w.frag s) (passes : Nat) (keep : List Key) :
    letI := w.types
    (expand w b passes keep).value w.runtime = b.value w.runtime :=
  funext fun δ => expand_eq rfl passes keep b δ (fun i => i.elim0)

public theorem agree (pairs : List (Pair l r)) (types : l.types = r.types)
    (x : Term l.frag Γ a) (y : Term r.frag Γ a) (k : Nat) {keep : List Key}
    (h : (expand l x k keep).map (rename pairs) = (expand r y k keep).map Hom.right) :
    Agree types x y := by
  let _ := l.types
  intro δ ρ
  let M := l.runtime.sum (r.runtimeAt types.symm)
  have e := congrArg (fun t : Term _ Γ a => t.eval M δ ρ) h
  rw [Term.eval_map, Term.eval_map, rename_eq pairs types] at e
  exact (expand_eq rfl k keep x δ ρ).symm.trans (e.trans (expand_eq types.symm k keep y δ ρ))

public theorem aligned (pairs : List (Pair l r)) (types : l.types = r.types)
    (p : Sentence l.frag) (q : Sentence r.frag) (k : Nat) {keep : List Key}
    (h : ((expand l p.body k keep).map (rename pairs)).close = ((expand r q.body k keep).map Hom.right).close) :
    Aligned types p q := by
  rcases p with ⟨n, d, Γ, x⟩
  rcases q with ⟨m, c, Δ, y⟩
  obtain ⟨rfl, rfl, ctx, terms⟩ := Sentence.mk.inj h
  cases eq_of_heq ctx
  exact .intro (agree pairs types x y k (eq_of_heq terms))

private theorem runtime_eq (e : w.types = D) :
    Development.runtime w = ⟨D, w.runtimeAt e⟩ := by cases e; rfl

public theorem holds_iff {types : l.types = r.types} {p q} (ok : Aligned types p q) :
    p.holds (Development.runtime l) ↔ q.holds (Development.runtime r) := by
  cases ok with
  | intro h =>
    rw [runtime_eq types.symm]
    exact forall_congr' fun δ => forall_congr' fun ρ => iff_of_eq (congrArg (· = true) (h δ ρ))

public theorem binding {u : World} (ok : AgreesOn u l r) {key s} {x : l.frag.Const s} {y : r.frag.Const s}
    {c : u.frag.Const s} (found : u.lookup key = some ⟨s, c⟩)
    (left : l.lookup key = some ⟨s, x⟩) (right : r.lookup key = some ⟨s, y⟩) :
    HEq (l.runtime s x) (r.runtime s y) := by
  obtain ⟨f, g, eq⟩ := ok
  have hl : f.hom s c = x := eq_of_heq (Sigma.mk.inj (Option.some.inj ((f.names _ _ found).symm.trans left))).2
  have hr : g.hom s c = y := eq_of_heq (Sigma.mk.inj (Option.some.inj ((g.names _ _ found).symm.trans right))).2
  rw [← hl, ← hr]
  change HEq (((Development.runtime l).reduct f.hom).terms s c) (((Development.runtime r).reduct g.hom).terms s c)
  rw [eq]

public theorem symbols_agree {types : l.types = r.types} {s}
    {x : Body l.frag s} {y : Body r.frag s} {a : l.frag.Const s} {b : r.frag.Const s}
    (left : l.runtime s a = @Term.value _ l.types _ _ l.runtime x)
    (right : r.runtime s b = @Term.value _ r.types _ _ r.runtime y) (ok : Agree types x y) :
    HEq (l.runtime s a) (r.runtime s b) := by
  have atD {D : TypeModel} (e : r.types = D) : r.runtimeAt e s b = @Term.value _ D _ _ (r.runtimeAt e) y := by
    cases e; exact right
  have eq : l.runtime s a = r.runtimeAt types.symm s b :=
    left.trans ((funext fun δ => ok δ _).trans (atD types.symm).symm)
  exact (heq_of_eq eq).trans (at_heq types.symm s b)

variable {ss : Sources} {manual : Bool} {b : Linked ss manual}
  {types : (world b.hol).types = (world b.isa).types} {k : Key}

public theorem atSource {kind ts path n e} (src : InSources b.hol.source.inputs path (.claim kind ts n e))
    (h : selected .hol (claimTargets kind ts)) (i : selected .isabelle (claimTargets kind ts))
    (l : (b.hol.development.obligations.map (·.key)).Nodup)
    (r : (b.isa.development.obligations.map (·.key)).Nodup)
    (q : Named b types (path ++ [n.val])) :
    q.hol.claim.source = e ∧ q.isa.claim.source = e ∧ q.hol.claim.kind = kind ∧ q.isa.claim.kind = kind ∧
      sameScope q.hol.claim.scope q.isa.claim.scope := by
  obtain ⟨a, ha, c, hc, ka, kc, same⟩ := b.claimed src h i
  have left := List.inj_on_of_nodup_map l (List.mem_of_find?_eq_some q.hol.found) ha (q.hol.key_eq.trans ka.symm)
  have right := List.inj_on_of_nodup_map r (List.mem_of_find?_eq_some q.isa.found) hc (q.isa.key_eq.trans kc.symm)
  rw [left, right]
  exact same

variable {ι : Type*}

private theorem linkedEntails {t} (d : Standard.Linked t ss)
    (ps : ι → Sentence (world d).frag) (s : Sentence (world d).frag) :
    (Development.plain.room d.signature).Entails (Set.range ps) s ↔
      ((∀ i, (ps i).holds (Development.runtime (world d))) → s.holds (Development.runtime (world d))) := by
  constructor
  · intro e h
    apply e (Development.adaptedModel d.development)
    rintro _ ⟨i, rfl⟩
    exact h i
  · intro e M h
    have eq : M.val = Development.runtime (world d) :=
      Set.mem_singleton_iff.mp ((Set.ext_iff.mp (Development.adapted_models d.development) _).mp M.property)
    change s.holds M.val
    rw [eq]
    apply e
    intro i
    rw [← eq]
    exact h _ ⟨i, rfl⟩

public theorem entails {keys : ι → Key} (ps : (i : ι) → Named b types (keys i))
    (q : Named b types k) (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj b.hol.signature).Entails
      (HOL4.FromLem.Family.sentence V '' Set.range (fun i => (ps i).hol.claim.sentence))
      (HOL4.FromLem.Family.sentence V q.hol.claim.sentence) ↔
    (Development.isabelle.I.obj b.isa.signature).Entails
      (ToIsabelle.translate '' Set.range (fun i => (ps i).isa.claim.sentence))
      (ToIsabelle.translate q.isa.claim.sentence) := by
  have a := linkedEntails b.hol (fun i => (ps i).hol.claim.sentence) q.hol.claim.sentence
  have c := linkedEntails b.isa (fun i => (ps i).isa.claim.sentence) q.isa.claim.sentence
  have eq := imp_congr (forall_congr' fun i => holds_iff (ps i).aligned) (holds_iff q.aligned)
  exact (Development.hol4_entails b.hol.signature _ _ V).symm.trans <|
    a.trans (eq.trans (c.symm.trans (Development.isabelle_entails b.isa.signature _ _)))

end Silmaril.Logic.Lem.CrossTarget.Compound.Proofs
