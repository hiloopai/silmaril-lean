module

public import Silmaril.Logic.Lem.CrossTarget.Agreement.Defs
public import Silmaril.Logic.Lem.Scheduling.Isolation.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scope

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Core Elaboration Elaboration.Scheduling.Isolation
open Lem.Development (runtime)

variable {u v l r : World} {k : Key} {s : Scheme}
  {ns : Namespace} {e : Surface.Expr} {z : Inference.Expr u.frag 0} {a : Body u.frag s}

private def intrinsic (v : World) : ScopeMap World.initial v where
  hom s := Sum.elim (v.data s) (v.lists s)
  names _ _ h := by cases h
  data := rfl
  lists := rfl

private theorem intrinsic_eq (v : World) (hv : v.rules.isSome) :
    (runtime v).reduct (intrinsic v).hom = ⟨v.types, @World.initial.model v.types⟩ := by
  apply congrArg (Interpretation.mk v.types)
  funext s c
  cases c with
  | inl x => exact congrFun (congrFun (v.dataLaw hv) s) x
  | inr x => exact congrFun (congrFun (v.listsLaw hv) s) x

public theorem agrees_initial (hl : l.rules.isSome) (hr : r.rules.isSome) (types : l.types = r.types) :
    AgreesOn World.initial l r :=
  ⟨intrinsic l, intrinsic r, by rw [intrinsic_eq l hl, intrinsic_eq r hr, types]⟩

private theorem matched (i : ScopeMap u v) (h : Resolved u ns [] e.val z)
    (ok : Inference.check Fin.elim0 z s.body = some a) (b : Body v.frag s)
    (actual : Resolved v ns [] e.val (Inference.forget b.erase)) : b = a.map i.hom := by
  obtain ⟨eq, unique⟩ := (Inference.check_eq_some_iff _).mp (Inference.check_map i.hom ok)
  exact unique _ _ (actual.unique (i.resolve h)) eq

private def append (i : ScopeMap u v) (a : Body u.frag s) {c : v.frag.Const s}
    (found : v.lookup k = some ⟨s, c⟩) : ScopeMap (u.extend k s a) v where
  hom
    | _, .inl x => i.hom _ x
    | _, .inr .fresh => c
  names x y h := by
    change (if x = k then some (⟨s, .inr .fresh⟩ : Entry (u.frag.sum (single s)))
      else (u.lookup x).map (Entry.map Hom.left)) = some y at h
    split at h
    · subst x; cases Option.some.inj h; exact found
    · obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      exact i.names _ _ hx
  data := i.data
  lists := i.lists

private def expand (a : Body u.frag s) (M : Interpretation u.frag) :
    Interpretation (u.frag.sum (single s)) :=
  ⟨M.types, @Definitions.extend M.types _ _ (define a) M.terms⟩

-- In particular the right-hand job need not match the left-hand job.
-- Its registered symbol has an actual saved body checked at the left tree.
private theorem append_eq (i : ScopeMap u v) (hv : v.rules.isSome)
    (h : Resolved u ns [] e.val z) (ok : Inference.check Fin.elim0 z s.body = some a)
    (recorded : Recorded v k ns e s) :
    ∃ f : ScopeMap (u.extend k s a) v, (runtime v).reduct f.hom = expand a ((runtime v).reduct i.hom) := by
  obtain ⟨⟨sym, found⟩, stock | ⟨b, _, tree⟩⟩ := recorded
  · simp [stock] at hv
  cases Option.some.inj (b.found.symm.trans found)
  have body := matched i h ok b.term tree
  refine ⟨append i a b.found, ?_⟩
  apply congrArg (Interpretation.mk v.types)
  funext s' c
  cases c with
  | inl x => rfl
  | inr x =>
    cases x
    let _ := v.types
    funext δ
    change v.runtime _ b.sym δ = a.value (v.runtime.reduct i.hom) δ
    rw [b.agrees δ, body, Term.value, Term.eval_map]
    rfl

public theorem agrees_chain {base js} (hl : l.rules.isSome) (hr : r.rules.isSome)
    (start : AgreesOn base l r) (chain : Scheduling.Isolation.Shared base js l r u) : AgreesOn u l r := by
  induction chain with
  | imports => exact start
  | add _ _ _ h ok a b ih =>
    obtain ⟨f, g, eq⟩ := ih
    obtain ⟨f', hf⟩ := append_eq f hl h ok a
    obtain ⟨g', hg⟩ := append_eq g hr h ok b
    exact ⟨f', g', hf.trans ((congrArg _ eq).trans hg.symm)⟩

public theorem agrees_run (agreement : AgreesOn u l r) (x : Claim l) (y : Claim r)
    (det : Determined u x.job) (p : Ordinary x)
    (q : Resolved r x.scope [] x.source.val (Inference.forget y.term.erase)) : x.run = y.run := by
  obtain ⟨f, g, eq⟩ := agreement
  obtain ⟨z, body, h, ok⟩ := det
  unfold Claim.run
  rw [f.claim_term x h ok p, matched (s := ⟨0, .bool⟩) g h ok y.term q]
  simp only [Term.value, Term.eval_map]
  exact congrArg (fun P : Interpretation u.frag => @Term.value _ P.types _ _ P.terms body Fin.elim0) eq

private theorem app_heq {t reg w fs} {d : Build t reg w fs} {path} (x : Shallow.Value d path s)
    (f : ScopeMap u d.world) {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    HEq x.apply (((runtime d.world).reduct f.hom).terms s sym) := by
  have symbol := (f.names _ _ found).symm.trans x.found
  have name : f.hom s sym = x.symbol := eq_of_heq (Sigma.mk.inj (Option.some.inj symbol)).2
  change HEq (d.world.runtimeAt d.files.extension.types_eq s x.symbol) (d.world.runtime s (f.hom s sym))
  rw [name]
  have cast {D : TypeModel} (h : d.world.types = D) :
      HEq (d.world.runtimeAt h s x.symbol) (d.world.runtime s x.symbol) := by subst D; rfl
  exact cast _

public theorem agrees_value {t t' reg reg' w w' fs gs} {a : Build t reg w fs} {b : Build t' reg' w' gs}
    (agree : AgreesOn u a.world b.world) {p q} (x : Shallow.Value a p s) (y : Shallow.Value b q s)
    (keys : x.key = y.key) {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    HEq x.apply y.apply := by
  obtain ⟨f, g, eq⟩ := agree
  have left := app_heq x f found
  rw [eq] at left
  exact left.trans (app_heq y g (keys ▸ found)).symm

private theorem move {a b : Namespace} {ls src tree}
    (names : ∀ xs k, a.Resolves xs k → b.Resolves xs k)
    (tags : ∀ xs, b.constructorAt xs = a.constructorAt xs)
    (h : Resolved u a ls src tree) : Resolved u b ls src tree := by
  induction h with
  | var ht hi => exact .var ht hi
  | global c hv hn hc => exact .global c hv (names _ _ hn) hc
  | bool => exact .bool
  | paren _ ih => exact .paren ih
  | block _ ih => exact .block ih
  | app _ _ f x => exact .app f x
  | binop _ ih => exact .binop ih
  | cons _ ih => exact .cons ih
  | lam d s t _ ih => exact .lam d s ((tags _).trans t) ih
  | letIn d t _ _ x y => exact .letIn d ((tags _).trans t) x y
  | ite _ _ _ c x y => exact .ite c x y
  | pair _ _ x y => exact .pair x y
  | tuple _ _ x y => exact .tuple x y
  | nil => exact .nil
  | list _ _ x y => exact .list x y

public theorem resolved_iff {a b ls src tree} (scope : sameScope a b) :
    Resolved u a ls src tree ↔ Resolved u b ls src tree :=
  ⟨move (fun xs k => (resolves scope xs k).mp) (fun xs => (symbols scope xs).2.2.symm),
   move (fun xs k => (resolves scope xs k).mpr) (fun xs => (symbols scope xs).2.2)⟩

private theorem named_mem {ss t} {d : Standard.Linked t ss} (x : Shallow.NamedClaim d.development k) :
    x.claim.job ∈ jobs d := by
  have h := d.development.obligation_mem (List.mem_of_find?_eq_some x.found)
  have mem : x.claim.job ∈ d.development.obligations.map Obligation.job := List.mem_map.mpr ⟨_, h, rfl⟩
  rw [d.development.obligations_eq] at mem
  exact (List.mem_filter.mp mem).1

public theorem claim_agrees {ss m} (d : Linked ss m) (agr : AgreesOn u (world d.hol) (world d.isa))
    (x : Shallow.NamedClaim d.hol.development k) (y : Shallow.NamedClaim d.isa.development k)
    (src : x.claim.source = y.claim.source) (det : Determined u x.claim.job)
    (p : Ordinary x.claim) (q : Ordinary y.claim) : x.claim.run = y.claim.run := by
  have pos : position x.claim.job = position y.claim.job := by
    simp only [position, location, Claim.job, src]
  have sc : sameScope x.claim.scope y.claim.scope :=
    d.consistent.frozen _ (named_mem x) _ (named_mem y) pos
  rcases q with bad | q
  · rw [d.isa.development.files.extension.rules_eq] at bad; cases bad
  apply agrees_run agr x.claim y.claim det p
  rw [src]
  exact (resolved_iff sc).mpr q

end Silmaril.Logic.Lem.CrossTarget.Proofs
