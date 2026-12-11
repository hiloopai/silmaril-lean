module

public import Silmaril.Logic.Lem.CrossTarget.Patterns.Thms
public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Resolution.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Source

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Elaboration
variable {ss : Sources} {manual : Bool}

public theorem runs {full? profile} {d : Linked ss manual} (ok : linkSources ss manual full? profile = .ok d) :
    Standard.linkSources .hol ss full? (profile := profile .hol) = .ok d.hol ∧
      Standard.linkSources .isabelle ss full? (profile := profile .isabelle) = .ok d.isa := by
  unfold CrossTarget.linkSources at ok
  cases h : Standard.linkSources .hol ss full? (profile := profile .hol) with
  | error e => rw [h] at ok; cases ok
  | ok hol =>
    cases i : Standard.linkSources .isabelle ss full? (profile := profile .isabelle) with
    | error e => rw [h, i] at ok; cases ok
    | ok isa =>
      rw [h, i] at ok
      change (match compare hol isa manual with
        | .error e => .error e
        | .ok c => .ok ⟨hol, isa, c.down⟩) = Except.ok d at ok
      split at ok <;> cases ok
      exact ⟨rfl, rfl⟩

public theorem aligned (d : Linked ss manual) {k : Key}
    {ts us : Surface.Targets} {b c : Surface.Binding Surface.Expr} {x y e f}
    (left : Spine.Named (.standard d.hol) (.standard d.isa) k (.value (.plain ts b)))
    (right : Spine.Named (.standard d.hol) (.standard d.isa) k (.value (.plain us c)))
    (hb : bindingRhs b = some (x, e)) (hc : bindingRhs c = some (y, f))
    (same : d.owner (k ++ [x.val]) = d.owner (k ++ [y.val]))
    (onH : selected .hol ts) (onI : selected .isabelle us) :
    ∃ p, profile (world d.hol) (d.owner (k ++ [x.val])) = some p ∧
      profile (world d.isa) (d.owner (k ++ [y.val])) = some p := by
  obtain ⟨l, hl⟩ := left.row hb
  obtain ⟨r, hr⟩ := right.row hc
  have a := d.consistent.typed _ (List.mem_map_of_mem hl)
  have b := d.consistent.typed _ (List.mem_map_of_mem hr)
  have lh := a.hol rfl onH
  have ri : (profile (world d.isa) (d.owner (k ++ [y.val]))).isSome := b.isa rfl onI
  rw [← same] at ri ⊢
  have eq := a.compatible lh ri
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp lh
  exact ⟨p, hp, eq.symm.trans hp⟩

public theorem value {w k s} (p : profile w k = some (.value s)) :
    ∃ c, w.lookup k = some ⟨s, c⟩ := by
  unfold profile at p
  cases h : w.lookup k with
  | none => rw [h] at p; cases f : w.familyAt k <;> simp [f] at p
  | some entry =>
    rcases entry with ⟨a, c⟩
    rw [h] at p
    cases p
    exact ⟨c, rfl⟩

public theorem definitions (d : Linked ss manual) {k a b sh si x y}
    (h : Job.definition k a sh x ∈ jobs d.hol) (i : Job.definition k b si y ∈ jobs d.isa) :
    d.owner k = k ∧ Defines (world d.hol) k a sh x ∧ Defines (world d.isa) k b si y ∧
    ∃ s, Nonempty (Binding (world d.hol) (world d.isa) (· = k) s) := by
  have hol := d.hol.development.defines h
  have isa := d.isa.development.defines i
  have hj := List.mem_append_left (jobs d.isa) h
  have owner : d.owner k = k := of_decide_eq_true (d.consistent.owners _ hj)
  refine ⟨owner, hol, isa, ?_⟩
  obtain ⟨s, _, _, _, c, _, _, _, _, hc, _⟩ := hol
  obtain ⟨r, _, _, _, _, _, _, _, _, hd, _⟩ := isa
  have ph : profile (world d.hol) k = some (.value s.scheme) := by simp [profile, hc]
  have pi : profile (world d.isa) k = some (.value r.scheme) := by simp [profile, hd]
  have eq := d.consistent.installed _ hj k (.head []) (by rw [ph]; rfl) (by rw [pi]; rfl)
  obtain ⟨e, he⟩ := value (eq.symm.trans ph)
  exact ⟨s.scheme, ⟨k, rfl, c, e, hc, he⟩⟩

public theorem family {w k s} (p : profile w k = some (.family s)) :
    w.lookup k = none ∧ ∃ f, w.familyAt k = some f ∧ f.profile = s := by
  unfold profile at p
  cases h : w.lookup k with
  | none =>
    rw [h] at p
    obtain ⟨f, eq, hsig⟩ := Option.map_eq_some_iff.mp p
    exact ⟨rfl, f, eq, Profile.family.inj hsig⟩
  | some _ => rw [h] at p; cases p

public theorem saved {D : Core.TypeModel} {F G H : Core.Fragment} {M : @Core.Model D G}
    {N : @Core.Model D H} {l r k s} (a : SavedBody M l k) (b : SavedBody N r k)
    (f : Core.Hom F G) (g : Core.Hom F H) (t : Body F s)
    (hl : a.expansion = ⟨s, t.map f⟩) (hr : b.expansion = ⟨s, t.map g⟩)
    (agree : ∀ i c δ, M i (f i c) δ = N i (g i c) δ) :
    ∃ x y, l k = some ⟨s, x⟩ ∧ r k = some ⟨s, y⟩ ∧ ∀ δ, M s x δ = N s y δ := by
  rcases a with ⟨sa, x, hx, u, ha⟩
  rcases b with ⟨sb, y, hy, v, hb⟩
  have hl₁ : sa = s := congrArg Sigma.fst hl
  subst sa
  have hl₂ : u = t.map f := eq_of_heq (Sigma.mk.inj hl).2
  subst u
  have hr₁ : sb = s := congrArg Sigma.fst hr
  subst sb
  have hr₂ : v = t.map g := eq_of_heq (Sigma.mk.inj hr).2
  subst v
  let _ := D
  refine ⟨x, y, hx, hy, fun δ => ?_⟩
  rw [ha, hb, Core.Term.value, Core.Term.value, Core.Term.eval_map g]
  exact Core.Term.eval_map_of_agree f (N.reduct g) M agree _ _ _

public theorem covered (d : Linked ss manual) {k ts b}
    (src : Spine.Named (.standard d.hol) (.standard d.isa) k (.value (.plain ts b))) :
    ∃ x rhs, bindingRhs b = some (x, rhs) ∧
      (selected .hol ts ∨ selected .isabelle ts ∨
        ∃ l, (k, ⟨l, .value (.plain ts b)⟩) ∈ declarations d.hol.source.inputs ∧
          (Nonempty (OtherPair d.hol d.isa (k ++ [x.val]) l rhs) ∨
            Nonempty (Unused.Pair (.standard d.hol) (.standard d.isa) k l ts b))) := by
  cases h : bindingRhs b with
  | none =>
    obtain ⟨l, hl, ah, ai⟩ := src
    have mem : Site.mk k l .unsupported ts ∈ Spine.jointInventory (.standard d.hol) (.standard d.isa) :=
      List.mem_flatMap.mpr ⟨_, hl, by simp [jointSites, ah, ai, sites, inactiveBindings, h]⟩
    exact False.elim (d.consistent.source.named _ (List.mem_map_of_mem mem) rfl)
  | some p =>
    obtain ⟨x, e⟩ := p
    obtain ⟨l, hl, ah, ai⟩ := src
    have c := d.consistent.coverage _ hl
    simp only [CrossTarget.covered, h, Option.any, Bool.or_eq_true] at c
    refine ⟨x, e, rfl, ?_⟩
    rcases c with ((h | i) | other) | unused
    · exact .inl h
    · exact .inr (.inl i)
    · let pair := (otherPair? d.hol d.isa (k ++ [x.val]) l e).get other
      exact .inr (.inr ⟨l, hl, .inl ⟨pair⟩⟩)
    · cases result : Unused.checkPair (.standard d.hol) (.standard d.isa) k l ts b with
      | error er => rw [result] at unused; cases unused
      | ok pair => exact .inr (.inr ⟨l, hl, .inr ⟨pair⟩⟩)

public theorem installed {t} (d : Standard.Linked t ss) {k node}
    (needs : requiresAdapter node) :
    (∃ s l p, s.path = k ∧ Job.install s ⟨l, node⟩ p ∈ jobs d ∧
      Installed (world d) s ⟨l, node⟩ p) ↔ InSources d.source.inputs k node ∧ active t node := by
  constructor
  · rintro ⟨s, l, p, rfl, mem, _⟩
    have origin := d.development.install_origin mem
    exact ⟨origin.1, origin.2.1⟩
  · rintro ⟨src, on⟩
    obtain ⟨s, l, p, eq, _, mem⟩ := d.development.adaptedJob src on needs
    exact ⟨s, l, p, eq, mem, d.development.installed mem⟩

private theorem claim_job {t} {d : Spine t ss} {c : Obligation d.world}
    (h : c ∈ d.development.obligations) : c.job ∈ d.jobs := by
  have mem := List.mem_map_of_mem (f := Obligation.job) h
  rw [d.development.obligations_eq] at mem
  exact (List.mem_filter.mp mem).1

public theorem claimed {hol : Spine .hol ss} {isa : Spine .isabelle ss}
    (ok : Spine.SelectionChecks hol isa manual) {k kind ts n e}
    (src : InSources hol.source.inputs k (.claim kind ts n e))
    (h : selected .hol (claimTargets kind ts)) (i : selected .isabelle (claimTargets kind ts)) :
    ∃ a ∈ hol.development.obligations, ∃ b ∈ isa.development.obligations,
      a.key = k ++ [n.val] ∧ b.key = k ++ [n.val] ∧ a.source = e ∧ b.source = e ∧
      a.kind = kind ∧ b.kind = kind ∧ sameScope a.scope b.scope := by
  have parsed := Except.ok.inj (hol.source.parsed.symm.trans isa.source.parsed)
  obtain ⟨a, ha, ka, ta, ea⟩ := hol.development.claimed src (hol.target_eq.symm ▸ h)
  obtain ⟨b, hb, kb, tb, eb⟩ := isa.development.claimed (parsed ▸ src) (isa.target_eq.symm ▸ i)
  have eq : position a.job = position b.job := by simp [position, location, Obligation.job, ea, eb]
  exact ⟨a, ha, b, hb, ka, kb, ea, eb, ta, tb,
    ok.frozen _ (claim_job ha) _ (claim_job hb) eq⟩

public theorem require_iff (u v : World) (a b : Namespace) (name : Key) (sp : Surface.Span) :
    (CrossTarget.require u v a b name sp).isOk ↔
    ∃ k p, a.Resolves name k ∧ b.Resolves name k ∧ profile u k = some p ∧ profile v k = some p := by
  constructor
  · intro h
    cases e : CrossTarget.require u v a b name sp with
    | error => rw [e] at h; cases h
    | ok s => exact ⟨s.key, s.sig, s.hol, s.isa, s.left, s.right⟩
  · rintro ⟨k, p, ha, hb, hu, hv⟩
    unfold CrossTarget.require
    rw [ha.resolve sp, hb.resolve sp]
    simp only [bind, Except.bind, dite_true]
    split <;> simp_all
    rfl

end Silmaril.Logic.Lem.CrossTarget.Proofs
