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

end Silmaril.Logic.Lem.Library.Adapter
