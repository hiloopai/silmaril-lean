module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Native
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reals.Operations

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
open Core
variable {T : TypeModel}

private theorem both_eq {A B C} (f : A → B → C) {x y z} (h : both f x y = some z) :
    ∃ a b, x = some a ∧ y = some b ∧ f a b = z := by
  obtain ⟨a,ha,v⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b,hb,w⟩ := Option.bind_eq_some_iff.mp v
  exact ⟨a,b,ha,hb,Option.some.inj w⟩

public theorem zpow :
    (view T (R.arr (Z.arr R))).valid (fun (x : ℝ) (n : Int) => x ^ n)
      (fun a => both (fun (q : Rat) (n : Int) => Exact.rat (q ^ n)) (Exact.asRat a)) := by
  intro x a h i b k z e
  obtain ⟨q,n,ha,hb,rfl⟩ := both_eq _ e
  rw [toRat h ha, eq_of_heq (k n hb)]
  exact heq_of_eq (Rat.cast_zpow (α := ℝ) q n).symm

private theorem symbol (isa : Bool) (s : Symbol) :
    (view .unit s.ty).valid (s.run isa) (s.image isa) := by
  cases s with
  | prim p =>
    cases p <;> try {simp only [Symbol.run, Symbol.image, Symbol.ty]; apply Prim.valid}
    apply mapped
    intro _ _ h
    cases eq_of_heq h; exact heq_of_eq (Rat.cast_natCast (α := ℝ) _).symm
  | zeroN | numZero | one | intOne | intZero => intro _ h; cases Option.some.inj h; rfl
  | bit1 | bit2 | high | low | num | toInt | intNeg | intNum | natNum =>
    apply mapped
    intro _ _ e
    first | cases eq_of_heq e; rfl | cases e; rfl
  | ofNat =>
    apply mapped
    intro _ _ h
    cases h; exact heq_of_eq (Rat.cast_natCast (α := ℝ) _).symm
  | zeroR => intro _ h; cases Option.some.inj h; exact heq_of_eq (Rat.cast_zero (α := ℝ)).symm
  | oneR => intro _ h; cases Option.some.inj h; exact heq_of_eq (Rat.cast_one (α := ℝ)).symm
  | choose => exact conditional_valid
  | neg => exact unary _ _ _ (fun x => heq_of_eq (Rat.cast_neg (α := ℝ) x).symm)
  | abs => exact unary _ _ _ (fun x => heq_of_eq (Rat.cast_abs (K := ℝ) x).symm)
  | min => exact binary _ _ _ (fun x y => heq_of_eq (Rat.cast_min (K := ℝ) x y).symm)
  | max => exact binary _ _ _ (fun x y => heq_of_eq (Rat.cast_max (K := ℝ) x y).symm)
  | eqR => apply binary; intro x y; simp [Symbol.run,Predicate.run]
  | not => apply mapped; intro x y h; cases h; rfl
  | integerSqrt =>
    apply mapped
    intro x y h
    cases eq_of_heq h; exact heq_of_eq (integerRoot_eq isa _)
  | eqZ | frac =>
    intro x a ha y b hb z e
    obtain ⟨i,j,hi,hj,rfl⟩ := both_eq _ e
    rw [eq_of_heq (ha i hi), eq_of_heq (hb j hj)]
    first | rfl | exact heq_of_eq (by simp [Symbol.run,Exact.real]; rfl)
  | zpow => exact zpow
  | pow =>
    intro x a h i b k z e
    obtain ⟨q,n,ha,hb,rfl⟩ := both_eq _ e
    rw [toRat h ha, k n hb]
    exact heq_of_eq (Rat.cast_pow (α := ℝ) q n).symm

private theorem move {a b} {x : V T a} {y : V T b} (e : a = b) (h : HEq x y)
    {u : Image T a} (ok : (view T a).valid x u) :
    (view T b).valid y (cast (congrArg (Image T) e) u) := by
  cases e; cases eq_of_heq h; exact ok

public theorem supplies (isa : Bool) : Supplies (model isa) (nativeInputs isa) := by
  rintro ⟨_,⟨s⟩,σ⟩
  let _ := D .unit
  let r : Ref F 0 := ⟨_,.op s,σ⟩
  have h : HEq (r.eval (model isa) Fin.elim0) (s.run isa) := by
    unfold Ref.eval
    apply (cast_heq _ _).trans
    unfold r model atEnv; exact cast_heq _ _
  exact move (closed_type s.ty σ).symm h.symm (symbol isa s)

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
