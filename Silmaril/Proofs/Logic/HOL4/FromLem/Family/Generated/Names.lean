module

public import Silmaril.Logic.HOL4.FromLem.Family.Generated.Defs
import Std.Data.String.ToNat

namespace Silmaril.Logic.HOL4.FromLem.Family.Generated.Proofs

private theorem width (n : Nat) (tail : List Char) :
    ((List.replicate n 'x' ++ 'z' :: tail).takeWhile (· == 'x')).length = n := by
  simp

public theorem split_fields (s : String) (ss : List String) :
    split (fields (s :: ss)) = (s, fields ss) := by
  unfold split; rw [fields, width]
  simp [List.drop_append]

private theorem fields_inj : Function.Injective fields := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil => cases ys <;> simp [fields] at eq ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [fields] at eq
    | cons y ys =>
      have h := congrArg split eq
      rw [split_fields, split_fields, Prod.mk.injEq] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

private theorem profile_inj : Function.Injective profile := by
  rintro ⟨⟨p, a, i, j⟩, m⟩ ⟨⟨q, b, k, l⟩, n⟩ eq
  simp only [profile, List.cons.injEq, Nat.repr_inj] at eq
  obtain ⟨rfl, rfl, rfl, h⟩ := eq
  obtain ⟨sizes, rfl⟩ := List.append_inj h (by simp)
  have same : m = n := by
    funext i
    simpa [Nat.repr_inj] using congrArg (fun xs => xs[i.val]?) sizes
  cases same; rfl

public theorem injective : Function.Injective key := by
  intro x y h
  have eq := congrArg (fun q => q.name.toList) h
  simp only [key, String.toList_ofList] at eq
  exact profile_inj (fields_inj eq)

public theorem arity (x : Nominal) : ops (key x) = some x.1.arity := by
  simp only [ops, key, ↓reduceIte, String.toList_ofList, profile, split_fields, Nat.toNat?_repr]

public theorem parameter_inj {n} : Function.Injective (fun i : Fin n => QName.mk "LemParameters" ("t" ++ i.val.repr)) :=
  fun _ _ h => Fin.ext (Nat.repr_injective ((String.append_right_inj "t").mp (congrArg QName.name h)))

end Silmaril.Logic.HOL4.FromLem.Family.Generated.Proofs
