module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Binding
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Binding

/-! # Instance methods in the preceding world and active policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace Rules Component)

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {ps : List String}

/-- Scalar support requires the actual earlier library embedding.
Dictionary lookups for literals and calls use the same inventory. -/
inductive Language (w : World) where
  | calls
  | expanded {r : Rules} (on : w.rules = some r) (inc : (Directives.Linker.rules r.target).Included r)
      (go : ∀ ns ps, Nat → Elaboration.Recur w ns ps)
  | scalar {base : TypeModel} {hd : w.types = Library.Scalar.types base}
      (lib : Library.Adapter.Imports base w hd)
      (included : ∀ {r : Rules}, w.rules = some r → (Library.Adapter.rules r.target base).Included r)
  | combined {t} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
      (on : w.rules = some r) (hd : w.types = p.types) (hooks : Elaboration.Hooks (some r) p.types)

namespace Language
open Read.Combined

/-- The combined language carries a prepared component. Its class
history must be the one used to check the instance header and slots. -/
def Aligned (L : Language w) (ctx : Adapter.Context) (ns : Namespace) : Prop :=
  match L with
  | .combined p inc hr hd _ => ctx = Under.context p inc ⟨w, hr, hd⟩ ns
  | _ => True

def forms (L : Language w) (ctx : Adapter.Context) (ns : Namespace) (ps : List String) : Forms ps :=
  let cls := Forms.sum (Reconstruction.Form w ctx ns ps) (Indexed.Form w ctx ns ps)
  match L with
  | .calls => cls
  | .expanded (r := r) .. => cls.sum (Read.Inline.Form w r.target ns ps)
  | .scalar lib _ => cls.sum (Read.Literals.Form lib ctx ns ps)
  | .combined p inc hr hd _ => Under.forms p inc ⟨w, hr, hd⟩ ps ns

theorem exposes (L : Language w) : Binding.Exposes (L.forms ctx ns ps) := by
  cases L with
  | calls => rintro _ _ _ (x | x) <;> cases x <;> trivial
  | expanded | scalar => rintro _ _ _ ((x | x) | x) <;> cases x <;> trivial
  | combined p inc hr hd _ => exact Under.binding_exposes p inc ⟨w, hr, hd⟩ ps ns

def emit (L : Language w) : Handler (L.forms ctx ns ps) (Site.Code w.frag) :=
  match L with
  | .calls => Handler.sum code Indexed.code
  | .expanded .. => Handler.sum (Handler.sum code Indexed.code) Read.Inline.code
  | .scalar .. => Handler.sum (Handler.sum code Indexed.code) Read.Literals.code
  | .combined p inc hr hd _ => Under.code p inc ⟨w, hr, hd⟩ ps ns

def valid (L : Language w) : Condition (L.forms ctx ns ps) w.frag := fun {q _ _} =>
  match L with
  | .calls => Condition.sum (X := Form w ctx ns ps) (Y := Indexed.Form w ctx ns ps) ready Indexed.ready (q := q)
  | .expanded (r := r) .. => Condition.sum (X := Forms.sum (Form w ctx ns ps) (Indexed.Form w ctx ns ps))
      (Y := Read.Inline.Form w r.target ns ps) (Condition.sum ready Indexed.ready) Read.Inline.ready (q := q)
  | .scalar lib _ => Condition.sum (X := Forms.sum (Form w ctx ns ps) (Indexed.Form w ctx ns ps))
      (Y := Read.Literals.Form lib ctx ns ps) (Condition.sum ready Indexed.ready) Read.Literals.ready (q := q)
  | .combined p inc hr hd _ => Under.ready p inc ⟨w, hr, hd⟩ ps ns (q := q)

def reader (L : Language w) (ctx : Adapter.Context) (ns : Namespace) (ps : List String) (fuel : Nat) :
    Read.Reader w ns (X := L.forms ctx ns ps) L.emit L.valid :=
  let cls := (proposer w ctx ns (ps := ps) fuel).sum (Indexed.proposer w ctx ns fuel)
  match L with
  | .calls => Read.read w ns _ _ cls.step fuel
  | .expanded (r := r) _ _ go =>
    Read.read w ns _ _ (cls.sum (Read.Inline.proposer r.target (go ns ps fuel))).step fuel
  | .scalar lib _ => Read.read w ns _ _ (cls.sum (Read.Literals.proposer lib ctx ns fuel)).step fuel
  | .combined p inc hr hd hooks => Under.reader p inc ⟨w, hr, hd⟩ ps ns fuel hooks

/-- Inline expansion requires the preferred equations at this scope.
The scalar profile fixes the carriers and scalar table. The full
profile requires realization of its source operations on the prepared
carriers in the preceding model. No new symbol occurs in this test. -/
def Basis (L : Language w) (ns : Namespace) (M : Interpretation w.frag) : Prop :=
  match L with
  | .calls => True
  | .expanded (r := r) .. => ∀ e ∈ Read.Inline.equations w r.target ns, ToHOL.family.holds M e
  | .scalar (base := base) lib _ =>
    M.reduct (Read.Literals.embed lib) = ⟨Library.Scalar.types base, Library.Scalar.model base⟩
  | .combined p inc hr hd _ =>
    let site := Read.Mixed.WorldAt.mk w hr hd
    letI := M.types
    ∃ eq : p.types = M.types, ∀ (ps : List String) (δ : TyEnv ps.length),
      Realizes M.terms δ (Under.code p inc site ps ns) (Under.ready p inc site ps ns)
        (Read.Mixed.onTypes eq (Under.meaning p inc site ns δ))

noncomputable def interpret (L : Language w) (M : Interpretation w.frag) (h : L.Basis ns M)
    (δ : TyEnv ps.length) : Handler (L.forms ctx ns ps) (@Site.Value ps M.types δ) :=
  match L, M, h with
  | .calls, M, _ => Handler.sum (meaning M.terms δ) (Indexed.meaning M.terms δ)
  | .expanded .., M, _ =>
    Handler.sum (Handler.sum (meaning M.terms δ) (Indexed.meaning M.terms δ)) (Read.Inline.meaning M.terms δ)
  | .scalar (base := base) lib _, ⟨T, M⟩, h => by
    have eq : T = Library.Scalar.types base := congrArg Interpretation.types h
    subst T
    exact Handler.sum (Handler.sum (meaning M δ) (Indexed.meaning M δ)) (Read.Literals.meaning M δ)
  | .combined p inc hr hd _, _, h =>
    Read.Mixed.onTypes h.choose (Under.meaning p inc ⟨w, hr, hd⟩ ns δ)

def plainKey (ctx : Adapter.Context) (k : Elaboration.Key) : Bool :=
  (ctx.methods.lookup k).isNone && (ctx.replacements.lookup k).isNone &&
    (ctx.qualified.lookup k).all (·.needs.isEmpty)

def inlineAllowed (ctx : Adapter.Context) {t} :
    {q : Site ps} → {n : Nat} → {qs : Fin n → Site ps} → Read.Inline.Form w t ns ps q qs → Bool
  | _, _, _, .ref (k := k) .. => plainKey ctx k
  | _, _, _, .app .. => true

/-- An inline expansion must not bypass a qualified reference either. -/
def permitted (L : Language w) {q n} {qs : Fin n → Site ps} (op : L.forms ctx ns ps q qs) : Bool :=
  match L, op with
  | .expanded .., .inr u => inlineAllowed ctx u
  | .combined .., .inr (.inl (.inl u)) => inlineAllowed ctx u
  | _, _ => true

end Language
end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
