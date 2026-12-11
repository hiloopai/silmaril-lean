module

public import Silmaril.Logic.Lem.Classes.Interpretation.Thms

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
open Core Classes

/-- Whether a closed dictionary tree has a value depends only on
the absence of unbound abstract leaves. Factory values may change. -/
theorem closed {F : Fragment} {T : TypeModel} {n} {g : Goal n} (p : Evidence F g)
    (M N : @Model T F) (δ : TyEnv n) (h : (p.interpret M δ (fun _ => none)).isSome) :
    (p.interpret N δ (fun _ => none)).isSome := by
  induction p with
  | need => contradiction
  | use r σ eq cs ih =>
    cases hx : collect (fun i => (cs i).interpret M δ (fun _ => none)) with
    | none => simp [Evidence.interpret, hx] at h
    | some xs =>
      have hy i := ih i (congrArg Option.isSome ((collect_eq_some_iff _ _).mp hx i))
      let ys i := ((cs i).interpret N δ (fun _ => none)).get (hy i)
      have found : collect (fun i => (cs i).interpret N δ (fun _ => none)) = some ys :=
        (collect_eq_some_iff _ _).mpr fun i => (Option.some_get (hy i)).symm
      simp [Evidence.interpret, found]

end Silmaril.Logic.Lem.Numeric.Source.Meaning.Proofs
