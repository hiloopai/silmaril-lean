module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Received.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Received.Application

/-! # Source specialization and meaning of a received dictionary application -/

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Received
open Core Lem.Reconstruction.Expression
open Elaboration (Component Extension World Namespace)

variable {w z : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {f x : Surface.Expr} {b : Ty ps.length} {F : Fragment} {T : TypeModel}

/-- Any solution of the receiver equation selects exactly the same
factory tree for every requirement in the preceding table. -/
theorem Operand.evidence_unique (v : Operand w ctx ns ps ls Γ x b) (h : v.Receives f)
    {τ : Fin v.ref.scheme.arity → Ty ps.length} (fits : v.body.val.subst τ = v.domain.val)
    (i : Fin v.ref.symbol.needs.length) {e : Evidence w.frag (v.ref.symbol.signature.goals v.ref.args i)}
    (chosen : Grouping.Choice v.ref.entries (τ (v.ref.symbol.needs.get i).param) e) :
    e = v.ref.dicts.tree i := by
  have same : τ = fun j => (v.inst.args j).val := ((v.rule h).domain_iff τ).mp fits
  rw [same] at chosen
  exact chosen.unique (v.chosen i)

theorem licensed {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context) :
    Licensed w ns (X := Form w ctx ns ps) code ready :=
  Proofs.licensed i on hs

theorem licensed_map {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context)
    (g : Extension w z) :
    Licensed z ns (X := Form w ctx ns ps) (mapped g.hom) (mappedReady g.hom) :=
  Proofs.licensed_map i on hs g

theorem realizes (M : @Model T w.frag) (δ : TyEnv ps.length) (hd : M.reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ code ready (meaning M δ)
  | _, _, _, .pass _ v, us, _ => funext fun ρ => congrArg ((us 0).eval M δ ρ) (v.ref.dicts.eval hd ρ)

theorem realizes_map (g : Hom w.frag F) (M : @Model T F) (δ : TyEnv ps.length)
    (hd : (M.reduct g).reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ (mapped g) (mappedReady g) (meaning (M.reduct g) δ)
  | _, _, _, .pass _ v, us, _ => funext fun ρ => congrArg ((us 0).eval M δ ρ) (v.ref.dicts.eval_map g M hd ρ)

end Silmaril.Logic.Lem.Classes.Reconstruction.Received
