module

public import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Proofs.Logic.Lem.Library.Standard

/-! # Library equations under the unified Lem source policy -/

public section
namespace Silmaril.Logic.Lem.Library.Adapter
open Core Elaboration

variable {t : Surface.Target} (plan : Standard.Prepared t)

/-- This covers the numeric component's bit rule as well. Its equation
coincides with the library's on the prepared scalar carriers. -/
theorem standardLiteral {node} (lit : reserved node = true) :
    GovernedLiteral plan.rules plan.types node :=
  Proofs.standardLiteral plan lit

theorem checkedStandardLiteral {w : World} (hr : w.rules = some plan.rules) (hd : w.types = plan.types)
    {ns ps ls Γ node a} (u : Checked w ns ps ls Γ node a) (lit : reserved node = true) :
    Literal (w.runtimeAt (hd.trans plan.scalars.eq_types.symm)) Γ node a u.term :=
  checkedLiteralIn hr (hd.trans plan.scalars.eq_types.symm) u lit (standardLiteral plan lit)

/-- A checked number comes from the class rule in some preceding world.
The mapped term retains that selection even after an override. -/
theorem checkedStandardNumeral {ns ps ls Γ a} {z : World} (hr : z.rules = some plan.rules) {raw k}
    (u : Checked z ns ps ls Γ (.lit (.num raw k)) a) :
    ∃ (v : World) (f : Extension v z) (b : Term v.frag Γ a), u.term = b.map f.hom ∧
      Classes.Adapter.ExpressionRule v.frame ns ps ls Γ (.lit (.num raw k)) a b :=
  Proofs.checkedStandardNumeral plan hr u

open Classes.Adapter in
/-- Recover the inventory, dictionary insertion and exact payload at the
same runtime frame. Apply `Classes.Adapter.Converted.denotes` there
and `Extension.runtimeAt_reduct` for the subsequent files. -/
theorem numeralOrigin {w : Frame} {ns ps ls Γ a b} {raw k}
    (h : ExpressionRule w ns ps ls Γ (.lit (.num raw k)) a b) :
    ∃ (v : World) (p : Rules) (hr : v.rules = some p) (m : NoteMap Note p.Note)
      (base : TypeModel) (hd : v.types = Scalar.types base) (lib : Imports base v hd)
      (same : w = v.frame),
      Converted (inventory ((v.notesFor hr).filterMap m.get?) ns).context ns lib
        (dictionaries ls Γ) k (cast (congrArg (fun f : Frame => Term f.frag Γ a) same) b) :=
  Proofs.numeralOrigin h

/-- Recover the native equation of a primitive import, including through
a public re-export. The job must publish a value immediately. -/
theorem standardShallow {ss path s span x ascii ty} {e : Symbol} (d : Standard.Linked t ss)
    (job : Job.install s ⟨span, .spec x ascii ty⟩ e.publication ∈ d.development.files.jobs)
    (owner : s.key e.name = e.key) (u : Shallow.Value d.development path e.scheme)
    (key : u.key = e.key) (δ : TyEnv e.scheme.arity) :
    cast (congrArg (fun T => @Val _ T δ e.scheme.body) d.prepared.scalars.eq_types.symm)
      (u.apply δ) = e.meaning d.prepared.types δ :=
  Symbol.shallow_eq_at u key (d.external job owner).2 d.prepared.scalars.eq_types.symm δ

/-- Search the actual jobs for the installation of a particular primitive. -/
@[expose] def Symbol.publishes (e : Symbol) : Job → Bool
  | .install s ⟨_, .spec ..⟩ p => decide (s.key e.name = e.key ∧ p = e.publication)
  | _ => false

theorem Symbol.standardValue {ss path} (e : Symbol) (d : Standard.Linked t ss)
    (u : Shallow.Value d.development path e.scheme) (key : u.key = e.key)
    (ok : d.development.files.jobs.any e.publishes) (δ : TyEnv e.scheme.arity) :
    cast (congrArg (fun T => @Val _ T δ e.scheme.body) d.prepared.scalars.eq_types.symm)
      (u.apply δ) = e.meaning d.prepared.types δ := by
  obtain ⟨⟨s, ⟨l, n⟩, p⟩ | _ | _, mem, hit⟩ := List.any_eq_true.mp ok <;> try cases hit
  cases n <;> try cases hit
  obtain ⟨scope, rfl⟩ := of_decide_eq_true hit; exact standardShallow d mem scope u key δ

/-- Resolve the exact key and scheme, then compare the saved body with
the library definition in the final world. A match certifies the value at
every assignment. It makes no claim about the origin of the binding. -/
@[expose] def Symbol.verifyUsing? {w : World} {base : TypeModel} {r : Rules} (e : Symbol)
    (hr : w.rules = some r) (hd : w.types = Scalar.types base) (i : Imports base w hd) :
    Option (PLift (e.Realized base w.frame)) := do
  let x ← Lists.Inline.Check.resolve w e.key e.scheme.body
  let u := symbolDefinitionUsing w hr hd i e
  let ⟨eq⟩ ← x.check w.symbolEq u.val
  return ⟨by exact Proofs.realized_of_saved u.val x.sym u.property x.found eq⟩

@[expose] def Symbol.verify? {w : World} {base : TypeModel} {r : Rules} (e : Symbol)
    (i : BasisIn base r) (hr : w.rules = some r) (hd : w.types = Scalar.types base) :=
  e.verifyUsing? hr hd (includeThrough (w.includes hr hd) i)

/-- The component supplies the scalar basis even when new rules can
intercept declarations. No inversion of those rules is required. -/
@[expose] def verifySymbol? {r : Rules} {inputs} (i : Component plan.rules r plan.types)
    (b : DevelopmentWith r plan.types inputs) (e : Symbol) :
    Option (PLift (e.Realized plan.types b.world.frame)) :=
  let lib := plan.scalarPart (plan.expressionPart.trans i)
  let f := b.files.extension
  e.verifyUsing? f.rules_eq (f.types_eq.trans plan.scalars.eq_types.symm)
    (importsAt plan.scalars.eq_types lib f.rules_eq f.types_eq)

/-- Demand every Boolean, failure and scalar primitive. A missing key,
scheme or recognizable body rejects the whole catalogue. -/
@[expose] def verifyCatalogue? {r : Rules} {inputs} (i : Component plan.rules r plan.types)
    (b : DevelopmentWith r plan.types inputs) :
    Option (PLift (∀ e ∈ symbols, e.Realized plan.types b.world.frame)) :=
  if h : symbols.all (fun e => (verifySymbol? plan i b e).isSome) then
    some ⟨fun e he => ((verifySymbol? plan i b e).get (List.all_eq_true.mp h e he)).down⟩
  else none

end Silmaril.Logic.Lem.Library.Adapter
