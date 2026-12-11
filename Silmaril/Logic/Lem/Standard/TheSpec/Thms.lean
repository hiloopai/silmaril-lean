module

public import Silmaril.Logic.Lem.Standard.TheSpec.Defs
import Silmaril.Proofs.Logic.Lem.Standard.TheSpec

/-! # Certifying the actual description claim, independently of source rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.TheSpec
open Core Elaboration Library.Structural

variable {D : TypeModel} {F : Fragment} {M : @Model D F}
  (L : Sugar.Library M) (Q : Sugar.Full M) {d : Nat} {Γ : Ctx 1 d}

variable (δ : TyEnv 1) (ρ : @Env 1 d D δ Γ)

/-- No hypothesis on any variable in the context, including an Eq dictionary. -/
theorem eval_matrix {c : F.Const Description.sourceScheme} {j : F.Const justScheme}
    {old : List TypeCtor} (h : (Maybe.group old).Realizes D)
    (hc : ∀ A p, HEq (M _ c (fun _ => A) p) (Description.meaning h (fun _ => A) p))
    (hj : ∀ A x, HEq (M _ j (fun _ => A) x) (Maybe.pack h (fun _ => A) (some x))) :
    (matrix L Q c j).eval M δ ρ = true :=
  Proofs.eval_matrix L Q δ ρ h hc hj

open Directives Recursion.Ranked

/-- Check the whole sentence, including the quantifiers and both
comparisons. Matching only the declaration name would not suffice. -/
def check (w : World) (L : @Sugar.Library w.types _ w.runtime)
    {old : List TypeCtor} (h : (Maybe.group old).Realizes w.types)
    (c : w.frag.Const Description.sourceScheme) (j : w.frag.Const justScheme)
    (hc : ∀ A p, HEq (w.runtime _ c (fun _ => A) p) (Description.meaning h (fun _ => A) p))
    (hj : ∀ A x, HEq (w.runtime _ j (fun _ => A) x) (Maybe.pack h (fun _ => A) (some x))) :
    (q : Sentence w.frag) → Option (PLift (q.holds (Development.runtime w)))
  | ⟨1, _, Γ, v⟩ => do
    let _ := w.types
    let .app (.global r) _ := v.erase | none
    -- Only the scheme and symbol enter the full-quantifier observation.
    let Q ← full w ⟨_, r.sym, fun i => (r.args i).subst (fun _ => .bool)⟩
    let u := matrix (Γ := Γ) L Q c j
    let ⟨ok⟩ ← Linker.sameSyntaxWith w.symbolEq (expand w v).erase (expand w u).erase
    return ⟨fun δ ρ => by
      change v.eval w.runtime δ ρ = true
      erw [← Proofs.expand_eq w v δ ρ, Term.erase_injective ok, Proofs.expand_eq w u δ ρ]
      exact eval_matrix _ _ _ _ h hc hj⟩
  | _ => none

variable {t : Surface.Target} {ss : Sources}

/-- Recover the two symbol equations at the *same* prepared layout.
Failure to recognize the checked statement is inconclusive. -/
def verify? (b : Linked t ss) (q : Shallow.NamedObligation b.development key) : Option (PLift q.Holds) := do
  let w := b.development.world
  let g ← (findGroup b.prepared.groups Maybe.schema).attach
  let s := Maybe.schema g.val.val
  let c ← Shallow.value? b.development Description.key Description.sourceScheme
  let j ← Shallow.value? b.development ["Maybe", "Just"] justScheme
  if ok : b.development.files.jobs.any site ∧ b.source.inputs.any (Variant.declares s) ∧
      Variant.Unique b.prepared.groups s ∧ c.key = Description.key ∧ j.key = ["Maybe", "Just"] then
    let E := Variant.exported b s ok.2.1 (by change ["Maybe"] ≠ ["Machine_word"]; decide) ok.2.2.1
    have hc : ∀ A p, HEq (w.runtime _ c.symbol (fun _ => A) p) (Description.meaning E.layout (fun _ => A) p) := by
      exact Proofs.installed b ok.1 g.val g.property E.layout ((congrArg w.lookup ok.2.2.2.1.symm).trans c.found)
    have hj : ∀ A x, HEq (w.runtime _ j.symbol (fun _ => A) x) (Maybe.pack E.layout (fun _ => A) (some x)) := by
      exact Proofs.justLaw E ((congrArg w.lookup ok.2.2.2.2.symm).trans j.found)
    have on : w.rules.isSome := by rw [b.development.files.extension.rules_eq]; rfl
    let ⟨truth⟩ ← check w (library w on) E.layout c.symbol j.symbol hc hj q.claim.sentence
    return ⟨truth⟩
  else none

/-- Locate and prove the named obligation in an existing Standard development. -/
def validate? (b : Linked t ss) : Option {q : Shallow.NamedObligation b.development key // q.Holds} :=
  match h : b.development.obligation? key with
  | none => none
  | some c =>
    let q := Shallow.NamedObligation.mk c h
    (verify? b q).map fun proof => ⟨q, proof.down⟩

end Silmaril.Logic.Lem.Standard.TheSpec
