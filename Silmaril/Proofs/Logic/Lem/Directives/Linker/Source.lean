module

public import Silmaril.Logic.Lem.Directives.Linker.Defs
public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Proofs.Logic.Lem.Directives.Linker.Transport

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Core Elaboration
variable {w u v : World} {t : Surface.Target} {s : Scope} {d : Surface.Decl}
  {p : Publication} {cs : List (DeclPremise w.frame.frag)}

private theorem extract {a v : Frame} {cs : List (DeclPremise a.frag)}
    (h : Installs t a s d p v cs) :
    ∃ k x count rhs, TemplateAt t s d.val k x count rhs ∧ p = templatePub k x ∧
      ∃ (sig : Signature) (b : Body a.frag sig.scheme),
        count ≤ arity sig.result ∧ Denotes a v k sig b ∧
        cs = [premise a s sig rhs b] := by
  cases h with
  | fresh b plans _ count _ den | replace b plans count den =>
    generalize d.val = node at *
    cases plans with
    | template h => exact ⟨_, _, _, _, h, rfl, _, b, count, den, rfl⟩

theorem realized (e : Extension w u) (f : Extension u v)
    (h : Installs t w.frame s d p u.frame cs)
    (ok : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c) :
    Realized t s d.val p v := by
  obtain ⟨k, x, n, rhs, atSite, pub, sig, b, bound, den, rfl⟩ := extract h
  refine ⟨k, x, n, rhs, atSite, pub, sig, b.map (e.comp f).hom, bound, ?_, denotes_map e f den⟩
  change Body w.frag sig.scheme at b
  rw [Term.erase_map]
  exact Lowers.map (e.comp f) (ok _ (.head _))

theorem definesPromise {dst x id xs l e} (first : Extension w u) (rest : Extension u v)
    (h : Installs t w.frame s ⟨l, .directive (.termRep dst .function id xs (.replacement e))⟩ p u.frame cs)
    (key : p.values = [x]) (ok : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c) :
    DefinesPromise t dst s x id xs e v := by
  generalize out : u.frame = final at h
  cases h with
  | replace => cases key
  | fresh b plan free count typed den =>
    cases (List.cons.inj key).1
    cases plan with
    | template site =>
      generalize s.key x = subject at site
      cases site with
      | binding h => cases h
      | fromSpec selected addr args unlocked spec unquoted =>
        rw [spec.pending] at typed
        cases Option.some.inj (typed.resolve_left (Option.some_ne_none _))
        subst final
        refine ⟨selected, addr, args, unlocked, unquoted, _, spec, count,
          b.map (first.comp rest).hom, ?_, denotes_map first rest den⟩
        change Body w.frag _ at b
        rw [Term.erase_map]
        exact Lowers.map (first.comp rest) (ok _ (.head _))

theorem preserves_not_template {a y : Frame} (h : Preserves t a s d p y) :
    isTemplate t d.val = false := by
  cases h
  case spec plans => generalize d.val = node at *; cases plans; rfl
  case ignore plans => generalize d.val = node at *; cases plans; rfl
  case typeRep plans =>
    generalize d.val = node at *
    cases plans with
    | typeRep r => cases r; rfl
  case metadata plans _ _ =>
    generalize d.val = node at *
    cases plans with
    | admin _ m => cases m <;> rfl

theorem template_needs {node : Surface.DeclNode} (h : isTemplate t node = true) :
    requiresAdapter node = true := by
  cases node <;> try (first | rfl | contradiction)
  case value x => cases x <;> first | rfl | contradiction

theorem template_active {node : Surface.DeclNode} (h : isTemplate t node = true) :
    active t node = true := by
  cases node <;> try contradiction
  case value val =>
    cases val <;> try contradiction
    case inline => exact h
    case transform ts _ =>
      cases ts <;> first | rfl | contradiction
  case directive d =>
    cases d <;> try contradiction
    case termRep dst c p xs rhs =>
      cases c <;> try contradiction
      have chosen : (t == dst) := (Bool.and_eq_true_iff.mp h).2
      cases t <;> cases dst <;> first | rfl | contradiction

theorem linked_effect {r : Rules} {D : TypeModel} {inputs : List Surface.File} {k node}
    (b : DevelopmentWith r D inputs) (covers : Accounts r.target r node) (src : InSources inputs k node)
    (on : active r.target node) (needs : requiresAdapter node) :
    ∃ (s : Scope) (span : Surface.Span) (p : Publication), s.path = k ∧ p.valid s ∧
      ((∃ a, Preserves r.target a s ⟨span, node⟩ p a) ∨ Realized r.target s node p b.world) := by
  obtain ⟨s, span, p, path, valid, w, i, f, _⟩ := b.adapted src on needs
  refine ⟨s, span, p, path, valid, ?_⟩
  have hr : w.rules = some r :=
    (i.extension.comp f).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨q, policy, h⟩ := i.justified
  have same := Option.some.inj (policy.symm.trans hr)
  subst q
  rcases h with h | ⟨cs, rule, ok⟩
  · have self {a v : Frame} (pr : Preserves r.target a s ⟨span, node⟩ p v) :
        Preserves r.target a s ⟨span, node⟩ p a := by cases pr <;> constructor <;> assumption
    exact .inl ⟨w.frame, self (covers.direct h)⟩
  · exact .inr (realized i.extension f (covers.step rule) ok)

theorem linked_template {r : Rules} {D : TypeModel} {inputs : List Surface.File} {k node}
    (b : DevelopmentWith r D inputs) (covers : Accounts r.target r node) (src : InSources inputs k node)
    (marked : isTemplate r.target node) :
    ∃ s p, s.path = k ∧ p.valid s ∧ Realized r.target s node p b.world := by
  obtain ⟨s, _, p, path, valid, h⟩ := linked_effect b covers src (template_active marked) (template_needs marked)
  rcases h with ⟨_, h⟩ | h
  · exact Bool.noConfusion (marked.symm.trans (preserves_not_template h))
  · exact ⟨s, p, path, valid, h⟩

private theorem unfold_quote {w ns ps ls Γ text a b} (h : Unfold t w ns ps ls Γ (.backend text) a b) :
    False := by cases h

private theorem apply_quote {w ns ps ls Γ text a b cs} (h : Apply t w ns ps ls Γ (.backend text) a b cs) :
    False := by cases h

theorem no_quote {ns ps ls Γ text a b} (hr : w.rules = some (rules t))
    (bad : Lowers w ns ps ls Γ (.backend text) a b) : False := by
  cases bad with
  | adapter u f r _ ok rule | step u f r _ _ ok rule _ =>
    have same := Option.some.inj (ok.symm.trans (f.rules_eq.symm.trans hr))
    subst r
    first | exact unfold_quote rule | exact apply_quote rule

theorem no_backend_import {D : TypeModel} {inputs : List Surface.File} {k act ts xs}
    (b : DevelopmentWith (rules t) D inputs) (src : InSources inputs k (.backendModules act ts xs))
    (on : selected t ts) : False := by
  obtain ⟨s, span, p, _, _, h⟩ := linked_effect b .self src on rfl
  rcases h with ⟨a, h⟩ | ⟨_, _, _, _, origin, _⟩
  · cases h with
    | spec plans | ignore plans | metadata plans _ _ => cases plans
    | typeRep plans => cases plans with | typeRep r => cases r
  · cases origin with | binding h => cases h

end Silmaril.Logic.Lem.Directives.Linker.Proofs
