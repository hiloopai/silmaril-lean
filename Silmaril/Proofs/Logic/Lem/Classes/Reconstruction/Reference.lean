module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Defs
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Proofs
open Core Indreln.Binders Lem.Reconstruction.Expression
open Elaboration (World Namespace Component)

variable {T : TypeModel} {F G : Fragment} {s : Scheme} {n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
    {b : Bindings Γ} {u : Symbol F s} {σ : Fin s.arity → Ty n}
    (ds : Arguments b u σ) {M : @Model T F} {δ : TyEnv n} {ops : Hom Data.fragment F}

theorem eval (hd : M.reduct ops = Data.model) (ρ : Env δ Γ) :
    (ds.code ops).eval M δ ρ = ds.meaning M δ ρ := by
  unfold Arguments.code Arguments.meaning
  refine (Symbol.eval_lower hd u σ ds.term ρ).trans ?_
  apply congrArg (u.meaning M δ σ)
  funext i
  exact Option.some.inj ((ds.interpret_term M δ ρ i).symm.trans (ds.interpret_values M δ ρ i))

theorem rename (r : Ren Γ Δ) (ρ : Env δ Δ) :
    (ds.rename r).meaning M δ ρ = ds.meaning M δ (r.pull ρ) := by
  unfold Arguments.meaning
  apply congrArg (u.meaning M δ σ)
  funext i
  have h := (ds.rename r).interpret_values M δ ρ i
  rw [Bindings.values_rename] at h
  exact Option.some.inj (h.symm.trans (ds.interpret_values M δ (r.pull ρ) i))

theorem push {a : Ty n} (ρ : Env δ Γ) (x : Val δ a) :
    (ds.push a).meaning M δ (ρ.push x) = ds.meaning M δ ρ := by
  unfold Arguments.meaning
  apply congrArg (u.meaning M δ σ)
  funext i
  have h := (ds.push a).interpret_values M δ (ρ.push x) i
  rw [Bindings.values_push] at h
  exact Option.some.inj (h.symm.trans (ds.interpret_values M δ ρ i))

section
variable {w z : World} {ctx : Adapter.Context} {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {p : Surface.Path} (r : Reference w ctx ns ps ls Γ p)

theorem rule (h : r.Separate) (lookup : ctx.names w r.key = some ⟨r.scheme, r.symbol⟩) :
    Adapter.Expression w ctx ns ps ls Γ (.ident p) _ (r.dicts.code w.data) := by
  let a : Ref (source w.frag) ps.length := ⟨r.scheme, r.symbol, r.args⟩
  refine ⟨r.entries, Term.global a, r.installed, ?_, h.1, ?_⟩
  · exact Elaboration.Resolved.global (w := Link.view w (ctx.names w)) (s := r.scheme)
      r.symbol r.free r.resolved lookup
  · exact .global _ _ _ _ _ (fun i => ⟨r.dicts.tree i, h.2 i, r.dicts.builds i⟩)

theorem licensed_map {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context)
    (f : Elaboration.Extension w z) :
    Licensed z ns (X := Form w ctx ns ps) (mapped f.hom) ready := by
  subst ctx
  intro q n qs tag cs ok _
  cases tag with
  | ref r h =>
    exact .adapter w f policy _ on (i.rules.2.1 _ _ _ _ _ _ _ _ (.mk w on i.notes (rule r h ok)))

theorem licensed {t policy D} (i : Component (Adapter.rules t) policy D)
    (on : w.rules = some policy) (hs : ctx = (Adapter.inventory (i.readNotes on) ns).context) :
    Licensed w ns (X := Form w ctx ns ps) code ready := by
  intro q n qs tag cs ok below
  have h := licensed_map i on hs (Elaboration.Extension.id w) tag cs ok below
  cases tag with
  | ref r _ =>
    change Elaboration.Lowers w ns ps _ _ _ _ ((r.dicts.code w.data).map (Hom.id _)).erase at h
    rw [Term.map_id] at h
    exact h

theorem realizes_map {F} (f : Hom w.frag F) (M : @Model T F) (δ : TyEnv ps.length)
    (hd : (M.reduct f).reduct w.data = Data.model) :
    Realizes (X := Form w ctx ns ps) M δ (mapped f) ready (meaning (M.reduct f) δ) := by
  intro q n qs tag cs _
  cases tag with
  | ref r _ =>
    funext ρ
    exact (Term.eval_map f M δ _ ρ).trans (eval r.dicts hd ρ)

end
end Silmaril.Logic.Lem.Classes.Reconstruction.Proofs
