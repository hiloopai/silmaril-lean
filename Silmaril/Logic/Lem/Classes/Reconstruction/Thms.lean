module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms
import Silmaril.Proofs.Logic.Lem.Classes.Reconstruction.Reference

/-! # Source readings of open constrained applications -/

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction
open Core Indreln.Binders Lem.Reconstruction.Expression
open Elaboration (World Namespace Component)

variable {T : TypeModel} {F G : Fragment} {s : Scheme} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
    {b : Bindings Γ} {u : Symbol F s} {σ : Fin s.arity → Ty n}
    (ds : Arguments b u σ) {M : @Model T F} {δ : TyEnv n} {ops : Hom Data.fragment F}

theorem Arguments.eval (hd : M.reduct ops = Data.model) (ρ : Env δ Γ) :
    (ds.code ops).eval M δ ρ = ds.meaning M δ ρ :=
  Proofs.eval ds hd ρ

theorem Arguments.eval_map (f : Hom F G) (N : @Model T G)
    (hd : (N.reduct f).reduct ops = Data.model) (ρ : Env δ Γ) :
    ((ds.code ops).map f).eval N δ ρ = ds.meaning (N.reduct f) δ ρ :=
  (Term.eval_map f N δ _ ρ).trans (ds.eval hd ρ)

theorem Arguments.meaning_rename (r : Ren Γ Δ) (ρ : Env δ Δ) :
    (ds.rename r).meaning M δ ρ = ds.meaning M δ (r.pull ρ) :=
  Proofs.rename ds r ρ

theorem Arguments.meaning_push {a : Ty n} (ρ : Env δ Γ) (x : Val δ a) :
    (ds.push a).meaning M δ (ρ.push x) = ds.meaning M δ ρ :=
  Proofs.push ds ρ x

variable {w z : World} {ctx : Adapter.Context} {ns : Namespace} {ps : List String}

theorem licensed {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context) :
    Licensed w ns (X := Form w ctx ns ps) code ready :=
  Proofs.licensed i on hs

theorem licensed_map {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context)
    (f : Elaboration.Extension w z) :
    Licensed z ns (X := Form w ctx ns ps) (mapped f.hom) ready :=
  Proofs.licensed_map i on hs f

theorem realizes (M : @Model T w.frag) (δ : TyEnv ps.length) (hd : M.reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ code ready (meaning M δ) := by
  intro q n qs tag cs _
  cases tag with | ref r _ => exact funext fun ρ => r.dicts.eval hd ρ

theorem realizes_map (f : Hom w.frag F) (M : @Model T F) (δ : TyEnv ps.length)
    (hd : (M.reduct f).reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ (mapped f) ready (meaning (M.reduct f) δ) :=
  Proofs.realizes_map f M δ hd

end Silmaril.Logic.Lem.Classes.Reconstruction
