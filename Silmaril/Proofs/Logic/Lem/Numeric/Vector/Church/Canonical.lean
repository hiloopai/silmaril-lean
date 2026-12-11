module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Canonical.Defs
import Silmaril.Logic.Lem.Classes.Passing.Thms
import Silmaril.Logic.Lem.Numeric.Vector.Church.Satisfaction
import Silmaril.Logic.Lem.Indreln.Binders.Thms
import all Silmaril.Proofs.Logic.Lem.Numeric.Vector.Church.Syntax

public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs

open Core (Term Fragment Ctx TypeModel Model Val TyEnv Env)
variable {G : Fragment} {n d : Nat} {Γ : Ctx n d} {T U : TypeModel} {N : @Model U G}
  (D : @Pattern.Includes U _ _ N (@Core.Data.model U))
  (L : @Pattern.Includes U _ _ N (@Core.Lists.model U))

private theorem eval_mapVector (δ : TyEnv n) (ρ : @Env _ _ U δ Γ) (a : Core.Ty n) (w : Nat)
    (f : @Val _ U δ (endo a)) (v : @Val _ U δ (code a w)) :
    letI := U
    ((mapVector a w).map fromPure).eval N δ ρ f v = encode a w δ (fun i => f (decode a w δ v i)) := by
  let _ := U
  have h : N.reduct fromPure = noGlobals U := by funext s c; exact nomatch c
  rw [Term.eval_map, h]
  simp only [mapVector, Term.eval]
  erw [eval_literal]
  exact congrArg (encode a w δ) (funext fun i => congrArg (fun t => f (v t)) (project_eq δ _ i))

private theorem foreign_put_read {α β : Type} (R : Relation α β) (eq : R = Relation.foreign α β)
    (h : R.readable) (y : β) : (R.back h).put ((R.back h).read y) = y := by
  subst R
  change α = β at h
  subst β; rfl

theorem eval_normalize (δ : TyEnv n) (a : Core.Ty n) (h : (relation T U δ a).readable)
    (ρ : @Env _ _ U δ Γ) (y : @Val _ U δ (translate a)) :
    letI := U
    (normalize D.hom L.hom a).eval N δ ρ y =
      ((relation T U δ a).back h).put (((relation T U δ a).back h).read y) := by
  let _ := U
  induction a generalizing d with
  | param | nat | bool => rfl
  | arr a b ha hb =>
    funext x
    simp only [normalize, Term.eval]
    erw [ha h.1, hb h.2]
    rfl
  | prod a b ha hb =>
    simp only [normalize, Term.eval, Term.eval_map, D.agrees, ha h.1, hb h.2]
    erw [Term.eval_map, D.agrees]
    rfl
  | list a ih =>
    simp only [normalize, Term.eval, Term.eval_map, L.agrees]
    erw [Term.eval_map, L.agrees]
    let q := (relation T U δ a).back h
    change List.foldr (fun x xs => (normalize D.hom L.hom a).eval N δ
      ((ρ.push (a := translate a) x).push (a := .list (translate a)) xs) x :: xs) [] y = List.map q.put (List.map q.read y)
    simp only [ih h]
    induction y with
    | nil => rfl
    | cons y ys hs => exact congrArg (List.cons _) hs
  | named c ws ts ih =>
    by_cases v : vectorHead = c
    · subst c
      change ((mapVector (translate (ts 0)) (ws 0)).map fromPure).eval N δ ρ
        ((normalize D.hom L.hom (ts 0)).eval N δ ρ) y = _
      erw [eval_mapVector]
      exact congrArg (encode _ _ δ) (funext fun i => ih 0 h ρ (decode _ _ δ y i))
    by_cases b : bitHead = c
    · subst c; rfl
    have eq : relation T U δ (.named c ws ts) = Relation.foreign _ _ := by
      simp only [relation, namedRelation, dite_eq_right v, dite_eq_right b]
      rfl
    simp only [normalize, normalizeNamed, dite_eq_right v]
    exact (foreign_put_read _ eq h y).symm

variable {F : Fragment} {M : @Model (types T) F} (p : Core.Sentence F)
  (impl : Inline.On G (Lem.ToHOL.refs p.body)) (h : ∀ δ i, (relation T U δ (p.ctx i)).readable)

theorem eval_canonical (δ : TyEnv p.params) (sound : impl.Sound M N δ)
    (σ : @Env _ _ U δ (fun i => translate (p.ctx i))) :
    @Term.eval _ U _ N δ _ _ _ (Inline.canonical D.hom L.hom p impl).body σ =
      @Term.eval _ (types T) _ M δ _ _ _ p.body (readEnv p h δ σ) := by
  let _ := U
  simp only [Inline.canonical]
  erw [Term.eval_apps, Classes.eval_abstractArgs, Indreln.Binders.eval_rename,
    Indreln.Binders.pull_inner]
  symm
  refine Inline.eval_onTerm δ p.body impl sound ?_
  intro i
  change (relation T U δ (p.ctx i)).rel _ ((normalize D.hom L.hom (p.ctx i)).eval N δ σ (σ i))
  rw [eval_normalize D L δ _ (h δ i)]
  exact ((relation T U δ _).back (h δ i)).represents _

section Syntax
variable (g : Core.Hom Core.Data.fragment G) (l : Core.Hom Core.Lists.fragment G)

private theorem mapVector_free {a : Core.Ty n} (w : Nat) (ha : Plain a) :
    SlotFree (mapVector (Γ := Γ) a w) := by
  refine ⟨⟨ha, ha⟩, plain_code ha w, plain_selector ha w, apps_free _ _ trivial ?_⟩
  exact fun i => rename_free _ _ ⟨trivial, trivial, project_free ha i⟩

theorem normalize_free (a : Core.Ty n) : SlotFree (normalize (Γ := Γ) g l a) := by
  induction a generalizing d with
  | param | nat | bool => exact ⟨trivial, trivial⟩
  | arr a b ha hb =>
    exact ⟨translate_plain _, translate_plain a, hb, trivial, ha, trivial⟩
  | prod a b ha hb =>
    have args : ∀ i, Plain (Core.args₂ (translate a) (translate b) i) :=
      Fin.cases (translate_plain a) (fun _ => translate_plain b)
    exact ⟨translate_plain _, ⟨⟨by repeat constructor, args⟩, ha, ⟨by repeat constructor, args⟩, trivial⟩,
      hb, ⟨by repeat constructor, args⟩, trivial⟩
  | list a ih =>
    have hx := translate_plain a
    have args : ∀ i, Plain (Core.args₂ (translate a) (.list (translate a)) i) :=
      Fin.cases hx (fun _ => hx)
    exact ⟨⟨⟨by repeat constructor, args⟩, hx, hx,
      ⟨⟨by repeat constructor, fun _ => hx⟩, ih, trivial⟩, trivial⟩, trivial, fun _ => hx⟩
  | named c ws ts ih =>
    by_cases v : vectorHead = c
    · subst c
      exact ⟨map_free _ fromPure (mapVector_free (ws 0) (translate_plain (ts 0))), ih 0⟩
    simp only [normalize, normalizeNamed, dite_eq_right v]
    exact ⟨translate_plain (.named c ws ts), trivial⟩

theorem canonical_free (clean : ∀ r hr, SlotFree (impl r hr)) :
    SlotFree (Inline.canonical g l p impl).body := by
  refine apps_free _ _ (abstract_free _ _ (fun i => translate_plain _) (rename_free _ _ ?_)) ?_
  · exact onTerm_free _ _ _ clean
  · exact fun i => ⟨normalize_free g l _, trivial⟩

end Syntax
end Silmaril.Logic.Lem.Numeric.Vector.Church.Proofs
