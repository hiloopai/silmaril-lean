module

public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Fallback.Proofs
open Core Elaboration

variable {t : Surface.Target} {fs : List Surface.File} {k : Key} {a : Bare} {o : Override}
  {jobs : List Job} {s u : Scope} {d : Surface.DeclNode}

private theorem next_some {x} (h : o.matches t x) :
    next t x o.node = some ⟨o, rfl, h⟩ := by
  cases o with
  | mk ts b =>
    obtain ⟨on, n, e, origin, name⟩ := h
    simp only [Override.node, next]
    split <;> rename_i eq
    · cases Option.some.inj (eq.symm.trans origin)
      rw [dite_eq_left ⟨on, name⟩]
    · cases eq.symm.trans origin

theorem following_iff {ds} : (following t a ds).map Subtype.val = some o ↔ Follows t a o ds := by
  constructor
  · intro h
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact y.property
  · rintro ⟨h, m, tail, pos⟩
    cases ds with
    | nil => cases pos
    | cons d rest =>
      change rest = _ at pos
      cases pos
      simp only [following, next_some h]
      rfl

private theorem unchanged {α : Type} (op : Scope → α → Scope)
    (h : ∀ s a, (op s a).path = s.path) (xs : List α) (s : Scope) :
    (xs.foldl op s).path = s.path := by
  induction xs generalizing s with
  | nil => rfl
  | cons x _ ih => exact (ih _).trans (h s x)

private theorem path (step : Action t s d u jobs) : u.path = s.path := by
  cases step with
  | inactive => exact unchanged Scope.reserve (fun _ _ => rfl) _ s
  | @modules m _ ms _ =>
    cases m <;> first | rfl | exact unchanged Scope.publish (fun _ _ => rfl) ms s
  | _ => rfl

private def Both (owner : Key) (a : Bare) (o : Override) (js : List Job) : Prop :=
  ∃ s p q l m, s.path = owner ∧ Job.install s ⟨l, a.node⟩ p ∈ js ∧
    Job.install (s.install p a.node) ⟨m, o.node⟩ q ∈ js

private theorem widen {more} (h : Both k a o jobs) (sub : jobs ⊆ more) :
    Both k a o more := by
  obtain ⟨s, p, q, l, m, path, first, second⟩ := h
  exact ⟨s, p, q, l, m, path, sub first, sub second⟩

private theorem installed (step : Action t s d u jobs) (on : active t d) (needs : requiresAdapter d) :
    ∃ p l, u = s.install p d ∧ jobs = [Job.install s ⟨l,d⟩ p] := by
  cases step with
  | install => exact ⟨_, _, rfl, rfl⟩
  | inactive off => cases on.symm.trans off
  | _ => cases needs

private theorem at_pair {ds} (pair : Adjacent a o ds) (first : active t a.node) (second : active t o.node)
    (h : Layout t s ds u jobs) : Both s.path a o jobs := by
  induction pair generalizing s jobs with
  | here =>
    cases h with
    | step hd tail =>
      obtain ⟨_, _, rfl, rfl⟩ := installed hd first rfl
      cases tail with
      | step he _ =>
        obtain ⟨_, _, rfl, rfl⟩ := installed he second rfl
        exact ⟨s, _, _, _, _, rfl, .head _, .tail _ (.head _)⟩
  | skip _ ih =>
    cases h with
    | step h rest =>
      rw [← path h]
      exact widen (ih rest) (fun _ m => List.mem_append_right _ m)
    | nest _ _ rest =>
      have both := ih rest
      exact widen both (fun _ m => List.mem_append_right _ m)

private theorem in_file {reg w out v f n} (chain : Files t reg w fs out v) (mem : f ∈ fs)
    (named : moduleName f = some n) (pair : Adjacent a o f.decls)
    (first : active t a.node) (second : active t o.node) : Both [n] a o chain.jobs := by
  induction chain with
  | nil => cases mem
  | cons file _ ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · subst f
      cases Option.some.inj (named.symm.trans file.named)
      exact widen (at_pair pair first second file.layout) (fun _ m => List.mem_append_left _ m)
    · exact widen (ih mem) (fun _ m => List.mem_append_right _ m)

private theorem destination {x fresh} (h : Destination s x k fresh)
    (primary : x.val ∉ s.aliases) (new : x.val ∉ s.defined) :
    k = s.key x.val ∧ fresh = some x.val := by
  cases h with
  | «local» => simp [new]
  | «alias» bad | pending bad => exact (primary bad).elim

theorem fresh_values {v p} (h : Realized t s a.node p v)
    (primary : a.name.val ∉ s.aliases) (new : a.name.val ∉ s.defined) :
    p.values = [a.name.val] := by
  obtain ⟨k, fresh, _, _, site, rfl, _⟩ := h
  cases site with
  | binding h rhs dest =>
    cases h
    have bare : bindingRhs a.binding = some (a.name, ⟨a.body, .ident a.ref⟩) := rfl
    cases Option.some.inj (rhs.symm.trans bare)
    rw [(destination dest primary new).2]
    rfl

private theorem specific {x : Surface.Name} {rhs result fresh count}
    (origin : bindingRhs o.binding = some (x, rhs))
    (primary : x.val ∉ s.aliases) (new : x.val ∉ s.defined)
    (plan : Plans t s o.node (.template k fresh count result)) :
    k = s.key x.val ∧ fresh = some x.val ∧ result = rhs := by
  cases plan with
  | template atSite =>
    cases atSite with
    | binding h decl dest =>
      cases h
      cases Option.some.inj (decl.symm.trans origin)
      obtain ⟨key, mode⟩ := destination dest primary new
      exact ⟨key, mode, rfl⟩

private theorem realizes {w v z : World} {sig : Signature} {p l cs x rhs}
    (e : Extension w v) (f : Extension v z)
    (origin : bindingRhs o.binding = some (x, rhs)) (primary : x.val ∉ s.aliases)
    (new : x.val ∉ s.defined) (spec : s.pending.lookup x.val = some sig)
    (step : Installs t w.frame s ⟨l, o.node⟩ p v.frame cs)
    (ok : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c) :
    ∃ b : Body z.frag sig.scheme,
      Lowers z s.visible sig.params [] Fin.elim0 rhs.val sig.result b.erase ∧
        Denotes z.frame z.frame (s.key x.val) sig b := by
  generalize hv : v.frame = frame at step
  cases step with
  | replace b plan =>
    obtain ⟨_, bad, _⟩ := specific origin primary new plan
    cases bad
  | fresh b plan _ _ pending den =>
    obtain ⟨_, eq, rfl⟩ := specific origin primary new plan
    cases Option.some.inj eq
    rw [spec] at pending
    rcases pending with bad | good
    · cases bad
    cases Option.some.inj good
    subst frame
    refine ⟨b.map (e.comp f).hom, ?_, den.map e f⟩
    change Body w.frag _ at b
    rw [Term.erase_map]
    exact Lowers.map (e.comp f) (ok _ (.head _))

private theorem effects {r : Rules} {D : TypeModel} {inputs p l}
    (b : DevelopmentWith ((rules r.target).union r rfl) D inputs)
    (covers : Accounts r.target r d) (mark : isTemplate r.target d)
    (job : Job.install s ⟨l, d⟩ p ∈ b.files.jobs) :
    (∃ w v, Defers r.target w s d p v) ∨
    ∃ (w v : World) (_ : Extension w v) (_ : Extension v b.world) (cs : List (DeclPremise w.frag)),
      Installs r.target w.frame s ⟨l, d⟩ p v.frame cs ∧ ∀ c ∈ cs, DeclPremise.Lowered (w := w) c := by
  obtain ⟨w, i, f, _⟩ := b.installed job
  have hr := (i.extension.comp f).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨q, policy, how⟩ := i.justified
  cases Option.some.inj (policy.symm.trans hr)
  rcases how with (defer | pre) | ⟨cs, bad | step, ok⟩
  · exact .inl ⟨_, _, defer⟩
  · cases mark.symm.trans (covers.direct pre).not_template
  · contradiction
  · exact .inr ⟨_, _, i.extension, f, cs, covers.step step, ok⟩

private theorem deferred {w v p} (h : Defers t w s a.node p v) :
    ∃ sig k, Typed s a sig k ∧ p = annotateKey (s.key a.name.val) := by
  cases a
  cases h with
  | missing _ typed => exact ⟨_, _, typed, rfl⟩

private theorem override_effect {r : Rules} {D : TypeModel} {inputs p m q}
    (b : DevelopmentWith ((rules r.target).union r rfl) D inputs)
    (selected : o.matches r.target a.name.val) (right : Accounts r.target r o.node)
    (j : Job.install (s.install p a.node) ⟨m, o.node⟩ q ∈ b.files.jobs) :
    Realized r.target (s.install p a.node) o.node q b.world ∧
      ((∃ w v, Defers r.target w s a.node p v) →
        p = annotateKey (s.key a.name.val) ∧ Implements b.world s a o) := by
  obtain ⟨chosen, x, rhs, origin, name⟩ := selected
  rcases effects b right chosen j with ⟨_, _, bad⟩ | ⟨_, _, e, f, _, rule, ok⟩
  · cases bad
  refine ⟨rule.realized ok e f, ?_⟩
  rintro ⟨_, _, wait⟩
  obtain ⟨sig, missing, typed, rfl⟩ := deferred wait
  refine ⟨rfl, sig, missing, x, rhs, typed, origin, name, ?_⟩
  let after := s.install (annotateKey (s.key a.name.val)) a.node
  have primary : x.val ∉ after.aliases := name ▸ typed.primary
  have fresh : x.val ∉ after.defined := name ▸ typed.fresh
  have pending : after.pending.lookup x.val = some sig := by
    simpa [after, Scope.install, Scope.advance, annotateKey, name] using typed.pending
  obtain ⟨term, lowered, den⟩ := realizes e f origin primary fresh pending rule ok
  exact ⟨term, lowered, name ▸ den⟩

theorem linked_pair {r : Rules} {D : TypeModel} {inputs}
    (b : DevelopmentWith ((rules r.target).union r rfl) D inputs)
    (pair : Pair r.target inputs k a o) (on : selected r.target .all)
    (left : Accounts r.target r a.node) (right : Accounts r.target r o.node) :
    ∃ s p q, s.path = k ∧ Realized r.target (s.install p a.node) o.node q b.world ∧
      (Realized r.target s a.node p b.world ∨
        (p = annotateKey (s.key a.name.val) ∧ Implements b.world s a o)) := by
  obtain ⟨chosen, file, hf, n, named, rfl, adjacent⟩ := pair
  obtain ⟨s, p, q, l, m, path, j, j'⟩ := in_file b.files (b.perm.mem_iff.mp hf) named adjacent on chosen.1
  obtain ⟨eqn, promised⟩ := override_effect b chosen right j'
  refine ⟨s, p, q, path, eqn, ?_⟩
  rcases effects b left on j with wait | ⟨_, _, e, f, _, step, checked⟩
  · exact .inr (promised wait)
  · exact .inl (step.realized checked e f)

private theorem follows {w v p} (h : Defers t w s a.node p v) :
    ∃ o, Follows t a o s.remaining := by
  cases a
  cases h with
  | missing h => exact ⟨_, h⟩

private theorem head_install {l ds} (on : active t o.node)
    (head : s.remaining = ⟨l, o.node⟩ :: ds)
    (layout : Layout t s (⟨l, o.node⟩ :: ds) u jobs) :
    ∃ p, Job.install s ⟨l, o.node⟩ p ∈ jobs := by
  cases layout with
  | step action _ =>
    cases action with
    | install _ _ _ _ _ _ span =>
      simp only [head, List.head?_cons, Option.map_some, Option.getD_some] at span
      cases span
      exact ⟨_, List.mem_append_left _ (.head _)⟩
    | inactive off => cases on.symm.trans off

theorem next_job {reg w inputs p l}
    (b : Build t reg w inputs) (job : Job.install s ⟨l, a.node⟩ p ∈ b.files.jobs)
    (pair : Follows t a o s.remaining) :
    ∃ m q, Site t inputs s l a m o ∧
      Job.install (s.install p a.node) ⟨m, o.node⟩ q ∈ b.files.jobs := by
  obtain ⟨f, hf, n, name, file, src, pre, rest, out, js, block, atHead, layout, mem⟩ := b.install_site job
  obtain ⟨chosen, m, tail, pos⟩ := pair
  have eq : rest = ⟨m, o.node⟩ :: tail := (congrArg List.tail atHead).symm.trans pos
  subst rest
  obtain ⟨q, j⟩ := head_install chosen.1 pos layout
  exact ⟨m, q, ⟨chosen, ⟨f, hf, n, name, file, src⟩, pre, tail, by rw [atHead]; exact block, atHead⟩, mem j⟩

theorem linked_site {r : Rules} {D : TypeModel} {inputs p l}
    (b : DevelopmentWith ((rules r.target).union r rfl) D inputs)
    (job : Job.install s ⟨l, a.node⟩ p ∈ b.files.jobs) (on : selected r.target .all)
    (left : Accounts r.target r a.node)
    (right : ∀ m o, Site r.target inputs s l a m o → Accounts r.target r o.node) :
    Realized r.target s a.node p b.world ∨ Discharged b s l a p := by
  rcases effects b left on job with ⟨_, _, wait⟩ | ⟨_, _, e, f, _, step, checked⟩
  · obtain ⟨o, pair⟩ := follows wait
    obtain ⟨m, q, loc, j⟩ := next_job b job pair
    obtain ⟨eqn, promised⟩ := override_effect b loc.selected (right m o loc) j
    obtain ⟨pub, actual⟩ := promised ⟨_, _, wait⟩
    exact .inr ⟨pub, m, o, q, loc, j, eqn, actual⟩
  · exact .inl (step.realized checked e f)

end Silmaril.Logic.Lem.Directives.Linker.Fallback.Proofs
