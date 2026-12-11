module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Indexed.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Indexed.Operands

/-! # Typing and interpretation of source-indexed class applications -/

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Indexed
open Core Lem.Reconstruction.Expression
open Elaboration (Component Extension World Namespace)

variable {F G : Fragment} {T : TypeModel} {w z : World} {ctx : Adapter.Context}
    {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    {a b : Ty ps.length} {xs : List Surface.Expr}

theorem Operands.applied (o : Operands ps a xs b) (u : Term F Γ a) (us : ∀ i, Term F Γ (o.domain i)) :
    Adapter.Applied ls Γ u xs (o.apply u us) (o.premises us) :=
  Proofs.applied o u us

theorem Operands.map_apply (o : Operands ps a xs b) (u : Term F Γ a) (us : ∀ i, Term F Γ (o.domain i))
    (f : Hom F G) :
    (o.apply u us).map f = o.apply (u.map f) (fun i => (us i).map f) :=
  Proofs.map_apply o u us f

theorem Operands.eval_apply (o : Operands ps a xs b) (u : Term F Γ a) (us : ∀ i, Term F Γ (o.domain i))
    (M : @Model T F) (δ : TyEnv ps.length) (ρ : Env δ Γ) :
    (o.apply u us).eval M δ ρ = o.values δ (u.eval M δ ρ) (fun i => (us i).eval M δ ρ) :=
  Proofs.eval_apply o u us M δ ρ

/-- The same selected head at the given ordered operand judgments. -/
theorem Call.application {f x : Surface.Expr} (c : Call w ctx ns ps ls Γ f x b)
    (us : ∀ i, Term w.frag Γ (c.operands.domain i))
    {R : Elaboration.Shape.Judgment Γ} {δ : Elaboration.Shape.Locals Γ}
    (ok : Adapter.Domains R δ (c.ref.scheme.body.subst c.ref.args) c.args c.domains b) :
    Adapter.KeyedApplication w ctx ns ps ls Γ R δ (.app f x)
      c.inst.result (c.operands.apply (c.ref.dicts.code w.data) us) (c.operands.premises us) :=
  Proofs.rule c us ok

theorem Call.rule {f x : Surface.Expr} (c : Call w ctx ns ps ls Γ f x b)
    (us : ∀ i, Term w.frag Γ (c.operands.domain i)) (ok : ready (.call c) us) :
    Adapter.KeyedApplication w ctx ns ps ls Γ (Adapter.Inputs w ctx ns ps ls Γ) (.empty Γ) (.app f x)
      c.inst.result (c.operands.apply (c.ref.dicts.code w.data) us) (c.operands.premises us) :=
  Proofs.rule c us ok

/-- Any solution of the same source scheme and operand equations
chooses exactly these factories, recursively, in the same table. -/
theorem Call.evidence_unique {f x : Surface.Expr} (c : Call w ctx ns ps ls Γ f x b)
    {τ : Fin c.ref.scheme.arity → Ty ps.length} {t : Ty ps.length}
    (fits : Elaboration.Shape.Fits c.scheme.val c.domains ((Elaboration.Shape.recover b).map Subtype.val) τ t)
    (i : Fin c.ref.symbol.needs.length) {e : Evidence w.frag (c.ref.symbol.signature.goals c.ref.args i)}
    (chosen : Grouping.Choice c.ref.entries (τ (c.ref.symbol.needs.get i).param) e) :
    e = c.ref.dicts.tree i := by
  rw [c.inst.determined τ t fits] at chosen
  exact chosen.unique (c.chosen i)

theorem mappedReady_map (f : Hom w.frag F) {q n} {qs : Fin n → Site ps}
    (tag : Form w ctx ns ps q qs) (us : ∀ i, (qs i).Code w.frag) (ok : ready tag us) :
    mappedReady f tag (fun i => (us i).map f) := by
  cases tag
  exact ⟨ok, us, fun _ => rfl⟩

theorem licensed_map {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context)
    (f : Extension w z) :
    Licensed z ns (X := Form w ctx ns ps) (mapped f.hom) (mappedReady f.hom) :=
  Proofs.licensed_map i on hs f

theorem licensed {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context) :
    Licensed w ns (X := Form w ctx ns ps) code ready :=
  Proofs.licensed i on hs

theorem realizes (M : @Model T w.frag) (δ : TyEnv ps.length) (hd : M.reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ code ready (meaning M δ) :=
  Proofs.realizes M δ hd

theorem realizes_map (f : Hom w.frag F) (M : @Model T F) (δ : TyEnv ps.length)
    (hd : (M.reduct f).reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ (mapped f) (mappedReady f) (meaning (M.reduct f) δ) :=
  Proofs.realizes_map f M δ hd

end Silmaril.Logic.Lem.Classes.Reconstruction.Indexed
