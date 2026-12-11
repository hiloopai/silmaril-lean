module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternEmitDefs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Proofs
open Core Elaboration Expression
open Pattern.Source (toScope atScope)
open Pattern.Linker (scope)

variable {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : @Model D F}
    {ps : List String} {δ : TyEnv ps.length} {ops : @Ops D _ δ} {ns : Namespace}
    {sizes : List (String × Nat)} {values : List (Key × Scheme)} {notes : Notes} {l : Pattern.Locals ps.length}
    {a r : Ty ps.length} {rows : Pattern.Expression.Rows} {R : Pattern.Resolver M ps.length}
    {A : Arms ns ps sizes l a rows values notes} {B : Pattern.Source.Arms R l a rows}

theorem hits (h : A.Implements ops B) (ρ : Env δ l.ctx) (x : Val δ a) :
    A.Hits ops ρ x ↔ B.Hits δ ρ x := by
  have transfer {u v : Pattern.Locals ps.length} (e : u = v) (m : Option (Env δ u.ctx))
      (P : Env δ v.ctx → Prop) (ok : ∀ σ, (e ▸ m) = some σ ↔ P σ) :
      (∃ σ, m = some σ) ↔ ∃ σ, P σ := by cases e; exact exists_congr ok
  apply exists_congr
  intro i
  have e := ((A.pat i).scope l).symm.trans ((h i).scope l)
  exact transfer e _ _ (Binds.match_iff (h i) e x ρ)

private def required (δ : TyEnv ps.length) : ∀ {q n} {qs : Fin n → Site ps},
    Pattern.Source.Form R q qs → (∀ i, (qs i).Value δ) → Prop
  | _, _, _, .input (e := e) _ _ A, bs =>
    onInput e _ _ (A.Hits δ) bs
  | _, _, _, .function _ _ _ A, _ => ∀ ρ x, A.Hits δ ρ x

variable {q : Site ps} {n : Nat} {qs us : Fin n → Site ps}
    {p : Form ns ps sizes values notes q qs} {t : Pattern.Source.Form R q us}

private theorem coverage (h : Aligned ops p t) : HEq (covered ops p) (required δ t) := by
  have same {l a rows} {A : Arms ns ps sizes l a rows values notes} {B : Pattern.Source.Arms R l a rows}
      (h : A.Implements ops B) : A.Hits ops = B.Hits δ :=
    funext fun ρ => funext fun x => propext (hits h ρ x)
  cases h with
  | @input _ _ e src _ _ _ r _ _ _ A B h =>
    change HEq (onInput e src (A.sites r) (A.Hits ops)) (onInput e src (B.sites r) (B.Hits δ))
    rw [same h, Arms.sites_eq h r]
  | @function _ _ _ _ _ _ r _ _ _ A B h =>
    change HEq (fun _ : ∀ i, (A.sites r i).Value δ => ∀ ρ x, A.Hits ops ρ x)
      (fun _ : ∀ i, (B.sites r i).Value δ => ∀ ρ x, B.Hits δ ρ x)
    rw [same h, Arms.sites_eq h r]

theorem strict {t : Pattern.Source.Form R q qs} (I : Inputs D)
    (h : ∀ δ, Aligned (I.ops δ).patterns p t) (bs : ∀ i, (qs i).Code F) :
    Pattern.Source.strict t bs ↔ ∀ δ, covered (I.ops δ).patterns p (fun i => (bs i).eval M δ) := by
  have eq δ := eq_of_heq (coverage (h δ))
  simp only [eq]
  cases t with
  | input _ k _ => cases k <;> rfl
  | function => rfl

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns.Proofs
