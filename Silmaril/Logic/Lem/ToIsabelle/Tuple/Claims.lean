module

public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Laws
public import Silmaril.Logic.Lem.ToIsabelle.Tuple.Imports
public import Silmaril.Logic.Lem.Classes.Dictionary.Thms

/-! # Comparing Tuple's class-qualified obligations with the native propositions -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Tuple

open Core Standard.VerifiedTargets
open Indreln.Binders (rename)
open Directives.Inline (shift)
open Library.Basic (cmpTy)

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {w : Elaboration.World}

/-- Both Eq methods are binary tests. -/
abbrev methods (a : Ty n) : Fin 2 → Ty n := fun _ => cmpTy a

/-- Introduce a fresh dictionary local, shifting all existing indices. -/
def addEq (s : Sentence F) (a : Ty s.params) : Sentence F :=
  (rename (shift s.ctx (Classes.Dictionary.type (methods a))) s.body).close

theorem addEq_iff (s : Sentence F) (a : Ty s.params) (M : Interpretation F) :
    (addEq s a).holds M ↔ s.holds M := by
  refine ⟨fun h δ ρ => ?_, fun h δ ρ => (Indreln.Binders.eval_rename _ _ _ _ _).trans (h δ _)⟩
  let _ := M.types
  let x := ((Classes.Dictionary.type (methods a)).denote δ).point
  exact (Indreln.Binders.eval_rename M.terms δ s.body (shift s.ctx _) (ρ.push x)).symm.trans (h δ _)

variable (I : Imports w)

/-- The tuple instance packs structural equality and its negation.
Checking the projection avoids assuming any laws of the component dictionaries. -/
def fields (σ : Fin 1 → Ty n) (i : Fin 2) : Term w.frag Γ (methods (σ 0) i) :=
  let a := σ 0
  let c := (Op.eq.ref σ).map I.link
  if i = 0 then .global c else
    let v : Term w.frag ((Γ.push a).push a) .bool := .app (.app (.global c) (.var 1)) (.var 0)
    .lam (.lam (((((Data.cond .bool).map w.data).app v).app (.bool false)).app (.bool true)))

def projected (σ : Fin 1 → Ty n) : Term w.frag Γ (cmpTy (σ 0)) :=
  Classes.Dictionary.project w.data (Classes.Dictionary.pack w.data (fields I σ)) 0

theorem projected_eq (rules : w.rules.isSome) (σ : Fin 1 → Ty n) (δ : TyEnv n) :
    letI := w.types
    (projected I σ).value w.runtime δ = ((Op.eq.ref σ).map I.link).eval w.runtime δ :=
  letI := w.types
  Classes.Dictionary.project_pack w.runtime δ (fun i => i.elim0) w.data (w.dataLaw rules) (fields I σ) 0

/-- Reconstruct the class projection only for the pair law. -/
def template : Directives.Inline.Templates fragment w.frag n
  | ⟨_, .eq, σ⟩ => projected I σ
  | r => .global (r.map I.link)

theorem template_ok (rules : w.rules.isSome) :
    letI := w.types
    Directives.Inline.Represents (template (n := n) I) (operations w.types) w.runtime := by
  rintro δ ⟨s, o, σ⟩
  have h := (I _ o).property.instance_eq σ δ
  cases o <;> try exact h
  exact (projected_eq I rules σ δ).trans h

def Law.qualified : Law → Sentence w.frag
  | .fst_snd =>
    let p := (Directives.Inline.expand (template I) reconstruct.body).close
    addEq (addEq p (.param (1 : Fin 2))) (.param (0 : Fin 2))
  | .curry_uncurry => addEq (curryUncurry.map I.link) (.param (2 : Fin 3))
  | .uncurry_curry => addEq (uncurryCurry.map I.link) (.param (2 : Fin 3))

theorem Law.qualified_iff (x : Law) (rules : w.rules.isSome) :
    (x.qualified I).holds ⟨w.types, w.runtime⟩ ↔ x.native.holds ⟨w.types, operations w.types⟩ := by
  cases x <;> simp only [qualified, native, addEq_iff, Sentence.holds_map, Interpretation.reduct, I.reduct]
  exact forall_congr' fun δ => forall_congr' fun xs => iff_of_eq (congrArg (· = true)
    (Directives.Inline.eval_expand _ δ (template_ok I rules) reconstruct.body xs))

/-- Compare the complete context, even types of unused locals. -/
def compareAt (eq : F.SymbolEq) {n depth} {γ γ' : Ctx n depth}
    (x : Term F γ .bool) (y : Term F γ' .bool) : Option (PLift (x.close = y.close)) :=
  if h : List.ofFn γ = List.ofFn γ' then
    (Directives.Linker.sameSyntaxWith eq x.erase y.erase).map fun same =>
      ⟨by cases List.ofFn_inj.mp h; exact congrArg Term.close (Term.erase_injective same.down)⟩
  else none

def compareMatrix (eq : F.SymbolEq) : (x y : Sentence F) → Option (PLift (x = y))
  | ⟨n, b, _, x⟩, ⟨m, c, _, y⟩ =>
    if h : n = m ∧ b = c then by
      obtain ⟨rfl, rfl⟩ := h
      exact compareAt eq x y
    else none

variable {ss : Elaboration.Sources} (p : Standard.Linked .isabelle ss)

/-- Preserve the public projections. Open the inline combinators and
the dictionaries so that exactly the source-selected methods are compared. -/
def projections (key : Elaboration.Key) : Bool :=
  key == ["Tuple", "fst"] || key == ["Tuple", "snd"]

/-- The expansion can expose applications of the lambda returned by
curry or uncurry. Contract them in both matrices before matching. -/
def expandLaw (s : Sentence p.development.world.frag) :=
  (Directives.Linker.beta (unfoldTerm p.development.files.extension projections s.body)).close

theorem expandLaw_iff (s : Sentence p.development.world.frag) :
    let M := Development.runtime p.development.world
    (expandLaw p s).holds M ↔ s.holds M :=
  forall_congr' fun δ => forall_congr' fun xs => iff_of_eq
    (congrArg (· = true) ((Directives.Linker.eval_beta _ δ xs _).trans
      (unfold_eval _ (Development.adaptedModel p.development).property _ s.body δ xs)))

variable (J : Imports p.development.world) (x : Law)

/-- A syntactic comparison in the final linked frame. -/
abbrev Match :=
  {g : Shallow.NamedObligation p.development ["Tuple", x.name] //
    expandLaw p (x.qualified J) = expandLaw p g.claim.sentence}

def compareLaw? : Option (Match p J x) :=
  match h : p.development.obligation? ["Tuple", x.name] with
  | none => none
  | some t =>
    (compareMatrix p.development.world.symbolEq (expandLaw p (x.qualified J)) (expandLaw p t.sentence)).map
      fun e => ⟨⟨t, h⟩, e.down⟩

variable {p J x}

/-- Compare the institution judgment of the dictionary-free native
matrix with the named, fully qualified source obligation. -/
theorem Match.iff (m : Match p J x) :
    (translate x.native).holds ⟨p.development.world.types, native p.development.world.types⟩ ↔
      m.val.Holds := by
  refine (satisfaction _ _).trans ((x.qualified_iff J (hasRules p)).symm.trans ?_)
  exact (expandLaw_iff p _).symm.trans
    ((iff_of_eq (congrArg (Sentence.holds _) m.property)).trans (expandLaw_iff p _))

theorem Match.proved (m : Match p J x) : m.val.Holds :=
  m.iff.mp ((satisfaction _ _).mpr (x.native_holds _))

end Silmaril.Logic.Lem.ToIsabelle.Tuple
