module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Check
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Written.Substitution

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Proofs
open Core Elaboration Reconstruction.Expression
variable {w : World} {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope}
  {d : Surface.DeclNode} {X : Forms []} {I : TypeModel}
  {x : Layout P t s d} {b : x.Terms w.frag} {m : Option (MapSymbol w.frag)}
  {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
  {M : @Model I w.frag} {δ : TyEnv 0} {meaning : Handler X (Site.Value δ)}
  (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
  (mapped : MapLaw (w := w) M m) (forms : Realizes (ps := []) M δ code ok meaning)

private theorem eval_plug {F : Fragment} (M : @Model I F) (δ : TyEnv 0) {l k}
    {Γ : Ctx 0 l} {Δ : Ctx 0 k} {a : Ty 0}
    (σ : Directives.Inline.Sub F Γ Δ) (t : Term F Γ a) (ρ : Env δ Δ) :
    (plug σ t).eval M δ ρ = (Directives.Inline.subst σ t).eval M δ ρ := by
  induction t generalizing k with
  | var j => exact Directives.Linker.eval_beta M δ ρ (σ j)
  | bool _ | global _ => rfl
  | lam b ih => exact funext fun z => ih (σ.push _) (ρ.push z)
  | app f x hf hx =>
    simp only [plug, Directives.Inline.subst]
    split <;> simp only [Bool.false_eq_true, ↓reduceIte, Term.eval, Directives.Inline.eval_apply, hf, hx]

include data lists mapped forms in
theorem evaluate (u : Certificate x b m code ok) (h : x.family.G.Realizes I)
    (f : x.family.Table (I := I) δ) (i : x.family.Id) (c : x.family.G.Tag i)
    (xs : Inputs (I := I) δ x.family i c) (vs : x.family.Args (I := I) δ) :
    u.trees.rhs M δ meaning h f i c xs vs =
      (x.code b i c).eval δ M xs vs (fun j r => r.value δ Collect.standard f (xs j)) := by
  let N := M.sum (mapModel (I := I))
  have good : ∀ α, N _ (mapSlot m) α = List.map := by
    cases m with
    | none => exact fun _ => rfl
    | some k => exact (mapped k rfl).2
  have prod : N.reduct (w.data.comp Hom.left) = Data.model := data
  let y := h.make Fin.elim0 δ i c xs
  let names := x.rows.env i c
  let ρ := env names δ f y xs vs
  obtain ⟨ex, same⟩ := u.aligns i c
  unfold Trees.rhs
  rw [← (u.trees i c).eval_emit data lists forms (u.meets i c)]
  change ((u.trees i c).emit code).eval (N.reduct Hom.left) δ ρ = _
  rw [← Term.eval_map, same, guide, eval_plug, Directives.Inline.eval_subst, Term.eval_map]
  refine congrArg ((b i c).eval M δ) (funext fun k => ?_)
  exact replacement_eq N δ (mapSlot m) _ good prod names ex f y xs vs (names.atSlot k)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Proofs
