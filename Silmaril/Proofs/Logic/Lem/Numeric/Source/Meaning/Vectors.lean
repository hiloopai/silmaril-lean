module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Defs
public import Silmaril.Logic.Lem.Numeric.Adapter.Check
public import Silmaril.Logic.Lem.Reconstruction.Expression.Installed

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
open Reconstruction.Expression
open Core (TyEnv TypeModel Fragment)
open Elaboration (World Namespace Rules)

variable {ps names : List String} {ν : Assignment names.length}
  {F : Fragment} {T : TypeModel} {M : @Core.Model (Vector.types T) F}

theorem realizes (v : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))
    (δ : TyEnv ps.length) (ok : Condition (Vectors names ν ps) F) :
    letI := Vector.types T
    Realizes M δ (Vectors.code v.hom) ok (Vectors.value T δ) := by
  let _ := Vector.types T
  intro q n qs tag cs _
  cases tag with
  | bit => exact funext fun ρ => v.eval δ _ ρ
  | literal => exact funext fun ρ => Vector.eval_build v δ ρ _ _ cs
  | index i _ => exact funext fun ρ => congrFun (Vector.eval_get v δ ρ _ _ i) ((cs 0).eval M δ ρ)
  | slice lo _ _ h =>
    exact funext fun ρ => congrFun (Vector.eval_sub v δ ρ _ _ lo _ h) ((cs 0).eval M δ ρ)

variable {w : World} {ns : Namespace} {r : Rules}

theorem licensed (o : Adapter.Operations T w r) (ok : Condition (Closed ps) w.frag) :
    letI := Vector.types T
    Licensed w ns (Vectors.code o.vec.hom) ok := by
  let _ := Vector.types T
  intro q n qs tag cs good hc
  clear good
  cases tag with
  | bit => exact (o.bit _).lowers
  | literal => exact (o.literal _ _ (fun i => ⟨cs i, hc i⟩)).lowers
  | index i h =>
    let u := cs 0
    let t := Core.Term.app ((Vector.get _ _ i).map o.vec.hom) u
    let law := fun δ ρ => congrFun (Vector.eval_get o.vec δ ρ _ _ i) (u.eval (w.runtimeAt o.types) δ ρ)
    exact (o.checked t _ (.index u i h law) (by simpa [Adapter.child, Site.Lowered, u] using hc 0)).lowers
  | @slice ls Γ x first last a width count lo left right fits =>
    simp only [Vectors.code]
    generalize hiDef : lo + count = hi at right
    have ordered : lo ≤ hi := by omega
    have endBound : hi ≤ width := by omega
    have countEq : count = hi - lo := by omega
    subst count
    let u := cs 0
    let t := Core.Term.app ((Vector.sub a width lo (hi-lo) fits).map o.vec.hom) u
    let law := fun δ ρ j => congrFun (congrFun (Vector.eval_sub o.vec δ ρ a width lo _ fits)
      (u.eval (w.runtimeAt o.types) δ ρ)) j
    exact (o.checked t _ (.slice u ordered endBound left right law) (by simpa [Adapter.child, Site.Lowered, u] using hc 0)).lowers

private def Observed (M : @Core.Model (Vector.types T) F) (q : Site ps) (t : q.Code F)
    {n : Nat} (cs : Fin n → Elaboration.Premise F ps) : Prop :=
  letI := Vector.types T
  ∃ v : Closed ps q (fun i => site (cs i)), ∀ δ,
    t.eval M δ = Vectors.value T δ v (fun i => (cs i).term.eval M δ)

private theorem observed_list {q : Site ps} {t : q.Code F} {n : Nat}
    (cs : Fin n → Elaboration.Premise F ps) (h : Observed M q t cs)
    (us : List (Elaboration.Premise F ps)) (eq : us = List.ofFn cs) :
    Observed M q t us.get := by
  have len : us.length = n := by simp [eq]
  subst n
  have same : us.get = cs := by
    funext i
    simpa using congrArg (fun xs : List (Elaboration.Premise F ps) => xs[i.val]?) eq
  rwa [same]

variable {ls : List String} {Γ : Core.Ctx ps.length ls.length} {a : Core.Ty ps.length}
  {e : Surface.ExprNode} {t : Core.Term F Γ a} {cs : List (Elaboration.Premise F ps)}

theorem observed (h : Adapter.Step M ps ls Γ e t cs) :
    letI := Vector.types T
    ∃ v : Closed ps ⟨ls, Γ, e, a⟩ (fun i => site (cs.get i)), ∀ δ,
      t.eval M δ = Vectors.value T δ v (fun i => (cs.get i).term.eval M δ) := by
  let _ := Vector.types T
  change Observed M ⟨ls, Γ, e, a⟩ t cs.get
  cases h with
  | bit law =>
    unfold Observed
    exact ⟨.bit, fun δ => funext (law δ)⟩
  | literal us law =>
    refine observed_list _ ?_ _ rfl
    exact ⟨.literal, fun δ => funext fun ρ => funext (law δ ρ)⟩
  | @index x first a w u i t pos law =>
    refine observed_list (fun _ : Fin 1 => Adapter.child x u) ?_ _ rfl
    exact ⟨.index i pos, fun δ => funext (law δ)⟩
  | @slice x first last a w lo hi u t ord fits left right law =>
    refine observed_list (fun _ : Fin 1 => Adapter.child x u) ?_ _ rfl
    have eq : lo + (hi-lo) = hi := by omega
    exact ⟨.slice lo left (eq.symm ▸ right) (eq.symm ▸ fits),
      fun δ => funext fun ρ => funext (law δ ρ)⟩

theorem installed {G} (N : @Core.Model (Vector.types T) G) (f : Core.Hom F G)
    (h : letI := Vector.types T; Adapter.Step (N.reduct f) ps ls Γ e t cs) :
    letI := Vector.types T
    ∃ v : Closed ps ⟨ls, Γ, e, a⟩ (fun i => site (cs.get i)), ∀ δ
      (children : ∀ i, (site (cs.get i)).Code G),
      (∀ i, children i = (cs.get i).term.map f) →
      (t.map f).eval N δ = Vectors.value T δ v (fun i => (children i).eval N δ) := by
  let _ := Vector.types T
  obtain ⟨v, hv⟩ := observed h
  refine ⟨v, fun δ children hc => ?_⟩
  have mapped {d} {γ : Core.Ctx ps.length d} {b} (u : Core.Term F γ b) :
      (u.map f).eval N δ = u.eval (N.reduct f) δ := funext fun ρ => u.eval_map f N δ ρ
  rw [mapped, hv δ]
  apply congrArg (Vectors.value T δ v)
  funext i
  rw [hc]
  exact (mapped _).symm

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
