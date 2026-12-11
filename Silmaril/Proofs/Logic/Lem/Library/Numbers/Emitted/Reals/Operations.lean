module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Operations

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
open Core

variable {T : TypeModel} {G : Fragment} {m : Nat} {Γ : Ctx 0 m} {a : Ty 0}

public theorem inspect {M : @Model (D T) G} {I : Refs T G} (ok : Supplies M I)
    (u : Term G Γ a) (v : @Env 0 m (D T) Fin.elim0 Γ) (w : Env' T Γ)
    (hw : ∀ i, (view T (Γ i)).valid (v i) (w i)) :
    letI := D T
    (view T a).valid (u.eval M Fin.elim0 v) (inspectTerm I u w) := by
  let _ := D T
  induction u with
  | var i => exact hw i
  | global r => exact ok r
  | bool b => exact fun _ e => by cases Option.some.inj e; rfl
  | app _ _ f x => exact f v w hw _ _ (x v w hw)
  | lam _ ih =>
    intro x y h
    exact ih (v.push x) (Fin.cases y w) (Fin.cases h hw)

public theorem mapped {A B X Y} {S : A → X → Prop} {U : B → Y → Prop}
    (f : A → B) (g : X → Y) (h : ∀ x a, S x a → U (f x) (g a)) :
    ((optional S).arrow (optional U)).valid f (Option.map g) := by
  intro x y ok z e
  obtain ⟨a,rfl,rfl⟩ := Option.map_eq_some_iff.mp e
  exact h _ _ (ok _ rfl)

public theorem toRat {o : Option Exact} {x : ℝ} {q}
    (ok : (view T R).valid x o) (h : Exact.asRat o = some q) : x = (q : ℝ) := by
  rcases o with _ | ⟨a|⟨_,_⟩⟩ <;> cases h
  exact eq_of_heq (ok (.rat _) rfl)

public theorem unary {A B} (rel : A → B → Prop) (f : ℝ → A) (g : Rat → B)
    (h : ∀ q : Rat, rel (f (q : ℝ)) (g q)) :
    ((view T R).arrow (optional rel)).valid f (onRat g) := by
  intro x y ok z e
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [toRat ok hq]
  exact h q

public theorem binary {A B} (rel : A → B → Prop) (f : ℝ → ℝ → A) (g : Rat → Rat → B)
    (h : ∀ p q : Rat, rel (f (p : ℝ) (q : ℝ)) (g p q)) :
    ((view T R).arrow ((view T R).arrow (optional rel))).valid f (onRats g) := by
  intro x a ha y b hb z e
  obtain ⟨p,hp,u⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨q,hq,v⟩ := Option.bind_eq_some_iff.mp u
  cases Option.some.inj v
  rw [toRat ha hp, toRat hb hq]
  exact h p q

public theorem sq (isa : Bool) (i : Int) : ⌊root isa (i : ℝ)⌋ = integerRoot isa i := by
  cases isa
  · simpa [root,integerRoot,Fields.negativeValue,Standard.holNumbers] using Fields.floor_sqrt Standard.holNumbers (0 : ℝ) i
  · exact Fields.floor_sqrt .isabelle () i

private theorem sqrt (isa : Bool) :
    (view T (R.arr R)).valid (root isa) (sqrt? isa) := by
  intro x a ha v e
  obtain ⟨q,hq,u⟩ := Option.bind_eq_some_iff.mp e
  by_cases h : q = Rat.ofInt q.num
  · have ev : v = .sqrt isa q.num := by
      simpa only [ite_eq_left h, Option.some.injEq] using u.symm
    subst v
    have hr : x = (q.num : ℝ) := (toRat ha hq).trans ((congrArg (fun y : Rat => (y : ℝ)) h).trans (Rat.cast_intCast (α := ℝ) _))
    exact heq_of_eq (congrArg (root isa) hr)
  · simp only [ite_eq_right h, reduceCtorEq] at u

public theorem primitive (isa : Bool) (p : Prim) :
    (view T p.ty).valid (p.run T isa) (p.image T isa) := by
  cases p with
  | numeral =>
    apply mapped
    intro x n h
    cases eq_of_heq h
    exact heq_of_eq (Rat.cast_natCast (α := ℝ) _).symm
  | integer =>
    apply mapped
    intro x n h
    cases eq_of_heq h
    exact heq_of_eq (Rat.cast_intCast (α := ℝ) _).symm
  | sqrt => exact sqrt isa
  | floor =>
    apply mapped
    intro x v h
    cases eq_of_heq h
    cases v with
    | rat q => exact heq_of_eq (Rat.floor_cast q)
    | sqrt b i => exact heq_of_eq (sq b i)
  | ceil => exact unary _ _ _ (fun q => heq_of_eq (Rat.ceil_cast q))
  | div => exact binary _ _ _ (fun x y => heq_of_eq (Rat.cast_div (α := ℝ) x y).symm)
  | arith f =>
    apply binary
    intro x y
    cases f
    · exact heq_of_eq (Rat.cast_add (α := ℝ) x y).symm
    · exact heq_of_eq (Rat.cast_sub (α := ℝ) x y).symm
    · exact heq_of_eq (Rat.cast_mul (α := ℝ) x y).symm
  | test c =>
    apply binary
    intro x y
    cases c <;> simp [Prim.run, Scalar.Comparison.eval, Predicate.test, Predicate.run]

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Proofs
