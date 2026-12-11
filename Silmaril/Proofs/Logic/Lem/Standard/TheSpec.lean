module

public import Silmaril.Logic.Lem.Standard.TheSpec.Defs

/-! # Denotation of the description matrix and the checked constructor -/

public section
namespace Silmaril.Logic.Lem.Standard.TheSpec.Proofs
open Core Elaboration Library.Structural

variable {D : TypeModel} {F : Fragment} {M : @Model D F}
  (L : Sugar.Library M) (Q : Sugar.Full M) {d : Nat} {Γ : Ctx 1 d}

variable (δ : TyEnv 1) (ρ : @Env 1 d D δ Γ)
theorem eval_every {a : Ty 1} (b : Term F (Γ.push a) .bool) :
    (every L Q b).eval M δ ρ = true ↔ ∀ x, b.eval M δ (ρ.push x) = true := by
  simp only [every, Term.eval, Sugar.eval_branch, ↓reduceIte]
  exact Sugar.eval_all δ ρ Q _

theorem eval_comparison (x y : @Val _ D δ opt) :
    (comparison L Q).eval M δ ρ x y = true ↔ x = y := by
  simp only [comparison, Term.eval, Term.eval_map, L.data.agrees]
  exact Sugar.eval_singleton L δ (ρ.push (a := opt) x) (.full Q) (.var 0) y

private theorem eq_iff {α β : Type} {a b : α} {c d : β} (hc : HEq a c) (hd : HEq b d) :
    a = b ↔ c = d := by cases hc; cases hd; rfl

theorem eval_matrix {c : F.Const Description.sourceScheme} {j : F.Const justScheme}
    {old : List TypeCtor} (h : (Maybe.group old).Realizes D)
    (hc : ∀ A p, HEq (M _ c (fun _ => A) p) (Description.meaning h (fun _ => A) p))
    (hj : ∀ A x, HEq (M _ j (fun _ => A) x) (Maybe.pack h (fun _ => A) (some x))) :
    (matrix L Q c j).eval M δ ρ = true := by
  simp only [matrix, eval_every, Term.eval]
  intro p x
  erw [Sugar.eval_binary]
  dsimp only [Sugar.Connective.holds]
  erw [eval_comparison, Sugar.eval_binary, eval_every]
  dsimp only [Sugar.Connective.holds]
  simp only [Term.eval]
  conv =>
    rhs; rhs; intro y
    erw [Sugar.eval_binary, Sugar.eval_singleton]
    dsimp only [Sugar.Connective.holds, Term.eval]
  change M _ c (fun _ => δ 0) p = M _ j (fun _ => δ 0) x ↔
    p x = true ∧ ∀ y, p y = true → x = y
  exact (eq_iff (hc _ p) (hj _ x)).trans (Description.spec h (fun _ => δ 0) p x)

open Datatype.Adapter (anchor scheme)
variable {w : World} {old : List TypeCtor}

private theorem make_some (ν : Fin 0 → Nat) (h : (Maybe.group old).Realizes w.types)
    (A : HOL.Pointed) (x : A.carrier) :
    HEq (h.make ν (fun _ => A) 0 (1 : Fin 2) (fun _ => x)) (Maybe.pack h (fun _ => A) (some x)) :=
  by cases Subsingleton.elim ν Fin.elim0; rfl

theorem justLaw (E : Variant.Exported w (Maybe.schema old)) {j : w.frag.Const justScheme}
    (found : w.lookup ["Maybe", "Just"] = some ⟨_, j⟩) (A : HOL.Pointed) (x : A.carrier) :
    HEq (w.runtime justScheme j (fun _ => A) x) (Maybe.pack E.layout (fun _ => A) (some x)) := by
  have eq := E.atSymbol (i := (0 : Fin 1)) (c := (1 : Fin 2)) (x := "Just") rfl rfl found (fun _ => A) (fun _ => x)
  exact (heq_of_eq eq).trans (make_some anchor E.layout A x)

variable {t : Surface.Target} {ss : Sources}

private theorem applied {α β γ : Type} {f : α → β} {g : α → γ} (eq : β = γ)
    (he : HEq f g) (x : α) : HEq (f x) (g x) := by cases eq; cases he; rfl

theorem installed (b : Linked t ss) (hit : b.development.files.jobs.any site)
    (g : {ks // (Maybe.group ks).Realizes b.prepared.types})
    (same : findGroup b.prepared.groups Maybe.schema = some g)
    (h : (Maybe.group g.val).Realizes b.development.world.types)
    {c : b.development.world.frag.Const Description.sourceScheme}
    (found : b.development.world.lookup Description.key = some ⟨_, c⟩) :
    ∀ A p, HEq (b.development.world.runtime _ c (fun _ => A) p) (Description.meaning h (fun _ => A) p) := by
  obtain ⟨job, mem, ok⟩ := List.any_eq_true.mp hit
  unfold site at ok
  split at ok <;> simp at ok
  obtain ⟨path, rfl⟩ := ok
  obtain ⟨ks, exactLayout, _, z, hz, law⟩ := (b.descriptionAt mem path).2
  rw [same] at exactLayout
  cases Option.some.inj exactLayout
  intro A p
  have pair := congrArg (fun r : Entry b.development.world.frag =>
    (⟨_, b.development.world.runtime r.1 r.2 (fun _ => A)⟩ : Σ T : Type, T))
    (Option.some.inj (found.symm.trans hz))
  have eq : @Val _ b.development.world.types (fun _ => A) opt = Maybe.Value b.development.world.types (fun _ => A) := by
    unfold opt; erw [show anchor (k := 0) = Fin.elim0 from Subsingleton.elim _ _]; rfl
  exact applied eq ((Sigma.mk.inj pair).2.trans (heq_of_eq (congrFun law (fun _ => A)))) p

open Directives Recursion.Ranked

theorem expand_eq (w : World) {n d} {Γ : Ctx n d} {a : Ty n}
    (v : Term w.frag Γ a) (δ : TyEnv n) (ρ : @Env n d w.types δ Γ) :
    let _ := w.types
    (expand w v).eval w.runtime δ ρ = v.eval w.runtime δ ρ := by
  let _ := w.types
  simp only [expand, Inline.eval_rules _ _ _ (saved_agrees w)]

end Silmaril.Logic.Lem.Standard.TheSpec.Proofs
