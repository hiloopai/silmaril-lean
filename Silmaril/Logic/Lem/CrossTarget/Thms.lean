module

public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Resolution.Thms
public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Source
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scope
import Silmaril.Proofs.Logic.Lem.CrossTarget.Compare

/-! # Source, signature and semantic guarantees of joint Lem checking -/

public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

variable {ss : Sources} {manual : Bool}

/-- No pruning or rewriting of either set of inputs. -/
theorem runs {d : Linked ss manual} (ok : linkSources ss manual = .ok d) :
    Standard.linkSources .hol ss = .ok d.hol ∧ Standard.linkSources .isabelle ss = .ok d.isa :=
  Proofs.runs ok

theorem Linked.inputs_eq (d : Linked ss manual) : d.hol.source.inputs = d.isa.source.inputs :=
  Except.ok.inj (d.hol.source.parsed.symm.trans d.isa.source.parsed)

theorem declarations_iff {fs k node} :
    InSources fs k node ↔ ∃ span, (k, ⟨span, node⟩) ∈ declarations fs := Proofs.sources

/-- All seven targets, including backends outside this run. -/
theorem Audit.exclusive {specs rows} (a : Audit manual specs rows) (t : Surface.Target) :
    ((rows.filter fun s => decide (s.kind = .ordinary) && s.on t).map Site.key).Nodup :=
  Proofs.exclusive a t

/-- Every plain source body reaches at least one checked selection. Use
`Build.defined` there to recover its lowering or adapter derivation. -/
theorem Linked.covered (d : Linked ss manual) {k ts b}
    (src : InSources d.hol.source.inputs k (.value (.plain ts b))) :
    ∃ x rhs, bindingRhs b = some (x, rhs) ∧ (selected .hol ts ∨ selected .isabelle ts) :=
  Proofs.covered d src

/-- The selected alternatives can have different right-hand sides. -/
theorem Linked.aligned (d : Linked ss manual) {k ts us b c x y e f}
    (left : InSources d.hol.source.inputs k (.value (.plain ts b)))
    (right : InSources d.hol.source.inputs k (.value (.plain us c)))
    (hb : bindingRhs b = some (x, e)) (hc : bindingRhs c = some (y, f))
    (same : d.owner (k ++ [x.val]) = d.owner (k ++ [y.val]))
    (onH : selected .hol ts) (onI : selected .isabelle us) :
    ∃ p, profile (world d.hol) (d.owner (k ++ [x.val])) = some p ∧
      profile (world d.isa) (d.owner (k ++ [y.val])) = some p :=
  Proofs.aligned d left right hb hc same onH onI

/-- In particular, a backend directive cannot leak an installation to
an inactive selection. Some directives have unrestricted lexical effects. -/
theorem installed_iff {t} (d : Standard.Linked t ss) {k node} (needs : requiresAdapter node) :
    (∃ s l p, s.path = k ∧ Job.install s ⟨l, node⟩ p ∈ jobs d ∧
      Installed (world d) s ⟨l, node⟩ p) ↔ InSources d.source.inputs k node ∧ active t node :=
  Proofs.installed d needs

theorem resolves_iff {a b} (h : sameScope a b) (xs k : Key) :
    a.Resolves xs k ↔ b.Resolves xs k := Proofs.resolves h xs k

theorem symbols_eq {a b} (h : sameScope a b) (xs : Key) :
    a.typeAt xs = b.typeAt xs ∧ a.typeBindingAt xs = b.typeBindingAt xs ∧
      a.constructorAt xs = b.constructorAt xs := Proofs.symbols h xs

theorem Linked.publicKey (d : Linked ss manual) {xs k j} (h : (exports d.hol).Resolves xs k)
    (i : (exports d.isa).Resolves xs j) : k = j :=
  ((resolves_iff d.consistent.publicScope xs k).mp h).unique i

theorem Linked.claimed (d : Linked ss manual) {k kind ts n e}
    (src : InSources d.hol.source.inputs k (.claim kind ts n e))
    (h : selected .hol (claimTargets kind ts)) (i : selected .isabelle (claimTargets kind ts)) :
    ∃ a ∈ d.hol.development.claims, ∃ b ∈ d.isa.development.claims,
      a.key = k ++ [n.val] ∧ b.key = k ++ [n.val] ∧ a.source = e ∧ b.source = e ∧
      a.kind = kind ∧ b.kind = kind ∧ sameScope a.scope b.scope :=
  Proofs.claimed d src h i

/-- Exact even for independently supplied namespaces. -/
theorem require_iff (u v : World) (a b : Namespace) (name : Key) (sp : Surface.Span) :
    (CrossTarget.require u v a b name sp).isOk ↔
    ∃ k p, a.Resolves name k ∧ b.Resolves name k ∧ profile u k = some p ∧ profile v k = some p :=
  Proofs.require_iff u v a b name sp

theorem value_iff {w k s} : profile w k = some (.value s) ↔ ∃ c, w.lookup k = some ⟨s, c⟩ :=
  ⟨Proofs.value, by rintro ⟨c, h⟩; simp [profile, h]⟩

theorem family_iff {w k s} : profile w k = some (.family s) ↔
    w.lookup k = none ∧ ∃ f, w.familyAt k = some f ∧ f.profile = s :=
  ⟨Proofs.family, by rintro ⟨h, f, e, rfl⟩; simp [profile, h, e]⟩

theorem Shared.binding {u v a b xs s keys} (r : Shared u v a b xs)
    (sig : r.sig = .value s) (ok : keys r.key) :
    ∃ c : Binding u v keys s, c.key = r.key := by
  obtain ⟨x, hx⟩ := value_iff.mp (sig ▸ r.left)
  obtain ⟨y, hy⟩ := value_iff.mp (sig ▸ r.right)
  exact ⟨⟨r.key, ok, x, y, hx, hy⟩, rfl⟩

theorem Shared.family {u v a b xs s} (r : Shared u v a b xs) (sig : r.sig = .family s) :
    ∃ f g, u.familyAt r.key = some f ∧ v.familyAt r.key = some g ∧ f.profile = s ∧ g.profile = s := by
  obtain ⟨_, f, hf, h⟩ := family_iff.mp (sig ▸ r.left)
  obtain ⟨_, g, hg, i⟩ := family_iff.mp (sig ▸ r.right)
  exact ⟨f, g, hf, hg, h, i⟩

/-- Higher-order clients may use any common fragment, including
`dependencies u v keys` with its two scheme-preserving maps. -/
theorem eval_agree {D : Core.TypeModel} {F G H n m a} {Γ : Core.Ctx n m}
    (M : @Core.Model D G) (N : @Core.Model D H) (f : Core.Hom F G) (g : Core.Hom F H)
    (agree : ∀ s c δ, M s (f s c) δ = N s (g s c) δ)
    (t : Core.Term F Γ a) (δ : Core.TyEnv n) (ρ : @Core.Env _ _ D δ Γ) :
    letI := D
    (t.map f).eval M δ ρ = (t.map g).eval N δ ρ := by
  let _ := D
  rw [Core.Term.eval_map g]
  exact Core.Term.eval_map_of_agree f (N.reduct g) M agree δ t ρ

/-- Recover equal denotations from saved definitions with a common body
and agreement on its dependencies. No equality of the defined symbols
is assumed. -/
theorem saved_agree {D : Core.TypeModel} {F G H : Core.Fragment} {M : @Core.Model D G}
    {N : @Core.Model D H} {l r k s} (a : SavedBody M l k) (b : SavedBody N r k)
    (f : Core.Hom F G) (g : Core.Hom F H) (t : Body F s)
    (hl : a.expansion = ⟨s, t.map f⟩) (hr : b.expansion = ⟨s, t.map g⟩)
    (agree : ∀ i c δ, M i (f i c) δ = N i (g i c) δ) :
    ∃ x y, l k = some ⟨s, x⟩ ∧ r k = some ⟨s, y⟩ ∧ ∀ δ, M s x δ = N s y δ :=
  Proofs.saved a b f g t hl hr agree

theorem run_agree {D : Core.TypeModel} {u v : World} {F : Core.Fragment}
    (hu : u.types = D) (hv : v.types = D) (a : Claim u) (b : Claim v)
    (f : Core.Hom F u.frag) (g : Core.Hom F v.frag) (t : ClosedBool F)
    (hl : a.term = t.map f) (hr : b.term = t.map g)
    (agree : ∀ s c δ, u.runtimeAt hu s (f s c) δ = v.runtimeAt hv s (g s c) δ) :
    a.run = b.run := by
  rw [a.run_at hu, b.run_at hv, hl, hr]
  exact @eval_agree D _ _ _ _ _ _ _ _ _ f g agree t _ _

/-- Each prover receives its own selection and its own linked contract. -/
theorem Linked.named (d : Linked ss manual) {k x y}
    (h : (observations d.hol).lookup k = some x) (i : (observations d.isa).lookup k = some y) :
    ∃ p q, Development.named d.hol.development k = some p ∧ Development.named d.isa.development k = some q ∧
      (∀ V, ((Development.hol4 V).I.obj d.hol.signature).Entails ∅
        (HOL4.FromLem.Family.sentence V p) ↔ x = true) ∧
      ((Development.isabelle.I.obj d.isa.signature).Entails ∅ (ToIsabelle.translate q) ↔ y = true) := by
  obtain ⟨p, ph, _, hol, _⟩ := d.hol.named_targets h
  obtain ⟨q, qi, _, _, isa⟩ := d.isa.named_targets i
  exact ⟨p, q, ph, qi, hol, isa⟩

end Silmaril.Logic.Lem.CrossTarget
