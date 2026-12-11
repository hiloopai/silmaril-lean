module

public import Silmaril.Logic.Lem.Directives.Linker.BooleanTokens.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.BooleanTokens.Proofs
open Core Elaboration

variable {t : Surface.Target} {D : TypeModel} {w v : World}

private theorem no_pattern {node ns} (mark : isTemplate t node) :
    Pattern.Linker.lhs? ns node = none := by
  cases node <;> try rfl
  case value x => cases x <;> first | rfl | contradiction

theorem accounts_pattern {node} (mark : isTemplate t node) :
    Accounts t (Pattern.Linker.rules t D) node := by
  refine ⟨fun h => False.elim h, ?_⟩
  rintro _ _ _ _ _ _ ⟨_, _, _, _, _, _, shape, _⟩
  rw [no_pattern mark] at shape
  cases shape

private theorem preserved {n d : Nat} {Γ : Ctx n d} {a : Ty n}
    (law : (T : TypeModel) → (δ : TyEnv n) → @Val n T δ a → Prop)
    (f : Extension w v) (b : Term w.frag Γ a)
    (h : letI := w.types; ∀ δ ρ, law w.types δ (b.eval w.runtime δ ρ)) :
    letI := v.types; ∀ δ ρ, law v.types δ ((b.map f.hom).eval v.runtime δ ρ) := by
  have g (T : TypeModel) (eq : w.types = T) :
      letI := T
      ∀ δ ρ, law T δ ((b.map f.hom).eval (v.runtimeAt (f.types_eq.trans eq)) δ ρ) := by
    cases eq
    let _ := w.types
    intro δ ρ
    rw [Term.eval_map, Extension.runtime_reduct]
    exact h δ ρ
  exact g v.types f.types_eq.symm

theorem meaning_map {n d : Nat} {Γ : Ctx n d} {a : Ty n} {b : Term w.frame.frag Γ a} {e}
    (f : Extension w v) (h : Meaning t w.frame Γ e a b) :
    Meaning t v.frame Γ e a (b.map f.hom) := by
  cases h with
  | neg b spell law =>
    exact .neg _ spell (preserved (a := .arr .bool .bool)
      (fun _ _ g => ∀ x : Bool, g x = true ↔ ¬ x = true) f b law)
  | @binary _ op b spell law =>
    exact .binary _ spell (preserved (a := .arr .bool (.arr .bool .bool))
      (fun _ _ g => ∀ x y : Bool, g x y = true ↔ op.holds (x = true) (y = true)) f b law)

private theorem no_step {ns ps ls Γ text a b cs}
    (h : (withPatterns t D).step w.frame ns ps ls Γ (.backend text) a b cs) : False := by
  rcases h with (app | bad) | ⟨lib, _, l, s, h⟩
  · change Apply _ _ _ _ _ _ _ _ _ _ at app
    cases app
  · exact bad
  · generalize s.inward b = u at h
    cases h with
    | input _ _ _ shape _ _ _ | function _ _ _ shape _ _ _ => cases shape

private theorem direct {ns ps ls Γ text a b}
    (h : (withPatterns t D).expression w.frame ns ps ls Γ (.backend text) a b) :
    Meaning t w.frame Γ (.backend text) a b := by
  rcases h with (ref | token) | bad
  · change Unfold _ _ _ _ _ _ _ _ _ at ref
    cases ref
  · exact token
  · exact bad.elim

theorem lowered {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {text : String} {a : Ty ps.length} {b : Term w.frag Γ a}
    (hr : w.rules = some (withPatterns t D)) (h : Lowers w ns ps ls Γ (.backend text) a b.erase) :
    Meaning t w.frame Γ (.backend text) a b := by
  generalize eq : b.erase = code at h
  cases h with
  | adapter u f r _ ok rule =>
    have same := Option.some.inj (ok.symm.trans (f.rules_eq.symm.trans hr))
    subst r
    rw [Term.erase_injective eq]
    exact meaning_map f (direct rule)
  | step u f r _ _ ok rule _ =>
    have same := Option.some.inj (ok.symm.trans (f.rules_eq.symm.trans hr))
    subst r
    exact (no_step rule).elim

theorem accounts_withPatterns {node} (mark : isTemplate t node) :
    Accounts t (withPatterns t D) node :=
  (Accounts.self.union (accounts t node) rfl).union (accounts_pattern (D := D) mark) rfl

private theorem infix_site {s dst p fx text k x count rhs}
    (h : TemplateAt t s (.directive (.termRep dst .function p [] (.operator fx text))) k x count rhs) :
    Address s.visible .function p k ∧ rhs.val = .backend text := by
  cases h with
  | binding h => cases h
  | infixName _ found _ => exact ⟨found, rfl⟩

theorem linked_infix {inputs owner dst p fx text}
    (b : DevelopmentWith (withPatterns t D) D inputs)
    (src : InSources inputs owner (.directive (.termRep dst .function p [] (.operator fx text))))
    (selected : t == dst) : Implements t b.world owner p text := by
  have mark : isTemplate t (.directive (.termRep dst .function p [] (.operator fx text))) := selected
  obtain ⟨s, _, path, _, k, _, _, _, site, _, sig, body, _, checked, eqn⟩ :=
    linked_template_of b (accounts_withPatterns mark) src mark
  obtain ⟨addr, rhs⟩ := infix_site site
  rw [rhs] at checked
  exact ⟨s, k, path, addr, sig, body, lowered b.files.extension.rules_eq checked, eqn⟩

end Silmaril.Logic.Lem.Directives.Linker.BooleanTokens.Proofs
