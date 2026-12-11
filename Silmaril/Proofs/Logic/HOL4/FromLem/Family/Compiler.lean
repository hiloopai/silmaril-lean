module

public import Silmaril.Logic.HOL4.FromLem.Family.Model.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Assertion
import Silmaril.Proofs.Logic.HOL4.FromLem.Translation

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Family

open Silmaril.Logic Silmaril.Logic.Lem Silmaril.Logic.HOL4
open Silmaril.Logic.HOL4.FromLem Silmaril.Logic.HOL4.FromLem.Family

variable {n d : Nat} {F G : Core.Fragment} {T : Core.TypeModel} {l : Layout n}
variable {Γ : Core.Ctx n d} {a : Core.Ty n} {Δ : List (Ty l.vocab.ops n)}

theorem eval_emit (b : Binding F l) (M : Core.Model F) (δ : Core.TyEnv n)
    (t : Core.Term F Γ a) (k : Nat) (fit : Segment Core.Ref.type l.table.slots k (Lem.ToHOL.refs t))
    (linked : Segment id b.refs k (Lem.ToHOL.refs t)) (v : Slots l.vocab.lib Γ Δ)
    (ρ : Core.Env δ Γ) (η : Env (l.vocab.model T δ) (Δ.map (Fam.subst l.vocab.parameters.args)))
    (vars : ∀ i, HEq ((Term.var ((v i).subst l.vocab.parameters.args)).denote (model b M δ) η) (ρ i)) :
    HEq ((emit l k t fit v).denote (model b M δ) η) (t.eval M δ ρ) := by
  induction t generalizing k Δ with
  | var i => exact vars i
  | bool => rfl
  | global r => exact eval_at b M δ (linked 0 r rfl) _ η
  | @app d Γ a c f x hf hx =>
      exact apply_heq (l.vocab.val δ a) (l.vocab.val δ c)
        (hf _ fit.left linked.left v ρ η vars) (hx _ fit.right linked.right v ρ η vars)
  | @lam d Γ a c body ih =>
      apply lambda_heq (l.vocab.val δ a) (l.vocab.val δ c)
      intro x y eq
      apply ih k fit linked (v.push a) (ρ.push y)
        (@HOL.extendBoundEnv _ (l.vocab.model T δ).toHOL _ _ _ x η)
      intro i
      cases i using Fin.cases with
      | zero => exact eq
      | succ j => exact vars j

theorem sat_at (b : Binding F l) (M : Core.Model F) (δ : Core.TyEnv n)
    (t : Core.Term F Γ .bool) (k : Nat)
    (fit : Segment Core.Ref.type l.table.slots k (Lem.ToHOL.refs t))
    (linked : Segment id b.refs k (Lem.ToHOL.refs t)) :
    (room l.sig).Sat (.mk (model b M δ)) (sentenceAt l k t fit) ↔ ∀ ρ, t.eval M δ ρ = true := by
  apply closeGround_iff (N := model b M δ) l.vocab.parameters.args (l.vocab.val δ)
  intro Δ v ρ η vars
  exact Iff.of_eq (congrArg (· = true) (eq_of_heq (eval_emit b M δ t k fit linked v ρ η vars)))

private theorem refs_map (f : Core.Hom F G) (t : Core.Term F Γ a) :
    Lem.ToHOL.refs (t.map f) = (Lem.ToHOL.refs t).map (Core.Ref.map f) := by
  induction t <;> simp [Lem.ToHOL.refs, Core.Term.map, *]

private theorem layout_map (f : Core.Hom F G) (t : Core.Term F Γ a) (V : Vocabulary n) :
    automatic V (t.map f) = automatic V t := by
  have domains : Lem.ToHOL.domains (t.map f) = Lem.ToHOL.domains t := by
    induction t <;> simp [Lem.ToHOL.domains, Core.Term.map, *]
  have eq : Lem.ToHOL.layout (t.map f) = Lem.ToHOL.layout t := by
    simp only [Lem.ToHOL.layout, Lem.ToHOL.makeLayout, domains, refs_map, List.map_map]
    rfl
  unfold automatic
  rw [eq]

private theorem emit_map (f : Core.Hom F G) (t : Core.Term F Γ a) (k : Nat)
    (h : Segment Core.Ref.type l.table.slots k (Lem.ToHOL.refs t))
    (h' : Segment Core.Ref.type l.table.slots k (Lem.ToHOL.refs (t.map f)))
    (v : Slots l.vocab.lib Γ Δ) :
    emit l k (t.map f) h' v = emit l k t h v := by
  induction t generalizing k Δ with
  | var | global | bool => rfl
  | lam t ih => exact congrArg (Term.lam _) (ih k h h' _)
  | app x y hx hy =>
      simp only [Core.Term.map, emit, refs_map, List.length_map]
      exact congrArg₂ Term.app (hx _ _ _ _) (hy _ _ _ _)

private theorem natural (f : Core.Hom F G) (t : Core.Term F Γ .bool)
    {l' : Layout n} (eq : l' = l) (b : Binding F l) (b' : Binding G l')
    (hb : b'.refs = (b.map f).refs)
    (h : Segment Core.Ref.type l.table.slots 0 (Lem.ToHOL.refs t))
    (h' : Segment Core.Ref.type l'.table.slots 0 (Lem.ToHOL.refs (t.map f))) :
    family.atBinding (l := l') b' (sentenceAt l' 0 (t.map f) h') =
      family.atBinding (l := l) (b.map f) (sentenceAt l 0 t h) := by
  subst l'
  rw [Lem.ToHOL.Binding.ext hb]
  apply congrArg (family.atBinding (l := l) (b.map f))
  unfold sentenceAt
  apply congrArg (closeGround _ _)
  funext Δ v
  exact emit_map f t 0 h h' v

theorem sentence_map (V : Supply) (f : Core.Hom F G) (p : Core.Sentence F) :
    sentence V (p.map f) = family.map f (sentence V p) :=
  natural f p.body (layout_map f p.body _) _ _ (refs_map f p.body) _ _

end Silmaril.Proofs.Logic.HOL4.FromLem.Family
