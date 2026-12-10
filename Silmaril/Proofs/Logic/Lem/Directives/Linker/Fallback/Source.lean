module

public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Fallback.Proofs
open Core Elaboration

variable {t : Surface.Target} {fs : List Surface.File} {k : Key} {a : Bare} {o : Override}
  {jobs : List Job} {s u : Scope} {d : Surface.DeclNode}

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
    (b : DevelopmentWith ((rules r.target fs).union r rfl) D inputs)
    (covers : Accounts r.target r d) (mark : isTemplate r.target d)
    (job : Job.install s ⟨l, d⟩ p ∈ b.files.jobs) :
    (∃ w v, Defers r.target fs w s d p v) ∨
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

private theorem deferred {w v p} (h : Defers t fs w s a.node p v) :
    ∃ sig k, Typed s a sig k ∧ p = annotateKey (s.key a.name.val) := by
  cases a
  cases h with
  | missing _ typed => exact ⟨_, _, typed, rfl⟩

theorem accounts {w v p} (h : Defers t fs w s o.node p v) : False := by cases h

theorem linked_pair {r : Rules} {D : TypeModel} {inputs}
    (b : DevelopmentWith ((rules r.target fs).union r rfl) D inputs)
    (pair : Pair r.target inputs k a o) (on : selected r.target .all)
    (left : Accounts r.target r a.node) (right : Accounts r.target r o.node) :
    ∃ s p q, s.path = k ∧ Realized r.target (s.install p a.node) o.node q b.world ∧
      (Realized r.target s a.node p b.world ∨
        (p = annotateKey (s.key a.name.val) ∧ Implements b.world s a o)) := by
  obtain ⟨⟨chosen, x, rhs, origin, name⟩, file, hf, n, named, rfl, adjacent⟩ := pair
  obtain ⟨s, p, q, l, m, path, j, j'⟩ := in_file b.files (b.perm.mem_iff.mp hf) named adjacent on chosen
  rcases effects b right chosen j' with ⟨_, _, bad⟩ | ⟨_, _, e, f, _, rule, ok⟩
  · exact (accounts bad).elim
  refine ⟨s, p, q, path, rule.realized ok e f, ?_⟩
  rcases effects b left on j with ⟨_, _, wait⟩ | ⟨_, _, g, h, _, step, checked⟩
  · obtain ⟨sig, missing, typed, rfl⟩ := deferred wait
    right
    refine ⟨rfl, sig, missing, x, rhs, typed, origin, name, ?_⟩
    let after := s.install (annotateKey (s.key a.name.val)) a.node
    have primary : x.val ∉ after.aliases := name ▸ typed.primary
    have fresh : x.val ∉ after.defined := name ▸ typed.fresh
    have pending : after.pending.lookup x.val = some sig := by
      simpa [after, Scope.install, annotateKey, name] using typed.pending
    obtain ⟨term, lowered, den⟩ := realizes e f origin primary fresh pending rule ok
    exact ⟨term, lowered, name ▸ den⟩
  · exact .inl (step.realized checked g h)

private theorem has_pair {w v p} (h : Defers t fs w s a.node p v) :
    ∃ o, Pair t fs s.path a o := by
  cases a
  cases h with
  | missing pair => exact ⟨_, pair⟩

theorem linked_bare {r : Rules} {D : TypeModel} {inputs}
    (b : DevelopmentWith ((rules r.target fs).union r rfl) D inputs)
    (sub : fs ⊆ inputs) (src : InSources inputs k a.node) (on : selected r.target .all)
    (left : Accounts r.target r a.node)
    (right : ∀ o, Pair r.target inputs k a o → Accounts r.target r o.node) :
    (∃ s p, s.path = k ∧ Realized r.target s a.node p b.world) ∨
      ∃ s o, s.path = k ∧ Pair r.target inputs k a o ∧ Implements b.world s a o := by
  obtain ⟨s, _, p, path, _, job⟩ := b.adaptedJob src on rfl
  rcases effects b left on job with ⟨_, _, wait⟩ | ⟨_, _, e, f, _, step, checked⟩
  · obtain ⟨o, choose, file, mem, pair⟩ := has_pair wait
    have both : Pair r.target inputs k a o := ⟨choose, file, sub mem, path ▸ pair⟩
    obtain ⟨sc, pub, _, owner, _, direct | ⟨_, actual⟩⟩ := linked_pair b both on left (right o both)
    · exact .inl ⟨sc, pub, owner, direct⟩
    · exact .inr ⟨sc, o, owner, both, actual⟩
  · exact .inl ⟨s, p, path, step.realized checked e f⟩

end Silmaril.Logic.Lem.Directives.Linker.Fallback.Proofs
