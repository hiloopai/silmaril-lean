module

public import Silmaril.Logic.Isabelle.HOL.Native.Optional.Defs
import Silmaril.Proofs.Logic.Isabelle.HOL.Native.Optional

@[expose] public section
namespace Silmaril.Logic.Isabelle.HOL.Native.Optional

open HOLLight

universe u
variable (A B : Carrier.{u})

theorem rep_iff (o : Option A.val) (x : A) : Carrier.Truth (rep A o x) ↔ o = some x :=
  Proofs.rep_iff A o x

theorem rep_injective : Function.Injective (rep A) :=
  Proofs.rep_injective A

noncomputable def embedding : Option A.val ↪ (A → Carrier.bool.{u}) :=
  ⟨rep A, rep_injective A⟩

/-- The standard case equations on the encoded datatype. -/
theorem cases_rep (d : B) (f : A → B) (o : Option A.val) :
    cases A B d f (rep A o) = o.elim d f :=
  Proofs.cases_rep A B d f o

theorem cases_map (f : A → B) (o : Option A.val) :
    cases A (.arr B .bool) (rep B none) (fun x => rep B (some (f x))) (rep A o) =
      rep B (o.map f) := by
  erw [cases_rep]; cases o <;> rfl

theorem cases_bind (f : A → Option B.val) (o : Option A.val) :
    cases A (.arr B .bool) (rep B none) (fun x => rep B (f x)) (rep A o) =
      rep B (o.bind f) := by
  erw [cases_rep]; cases o <;> rfl

theorem add_rep (m n : A → Option B.val) (k : A) :
    mapAdd A B (fun x => rep B (m x)) (fun x => rep B (n x)) k = rep B (n k <|> m k) := by
  unfold mapAdd
  erw [cases_rep]; cases n k <;> rfl

theorem selector_some (x : A) : Carrier.choose A (rep A (some x)) = x :=
  Option.some.inj ((rep_iff A (some x) _).mp
    (Carrier.choose_spec (rep A (some x)) ((rep_iff A (some x) x).mpr rfl))).symm

theorem unique_iff (p : A → Carrier.bool.{u}) (x : A) :
    Carrier.Truth (unique A p x) ↔ Carrier.Truth (p x) ∧ ∀ y, Carrier.Truth (p y) → x = y :=
  Proofs.unique_iff A p x

open Classical in
/-- The wrapped description in LemExtraDefs.thy. Its result is independent
of the interpretation of The on predicates without a unique witness. -/
theorem theOpt_rep (descr : (A → Carrier.bool.{u}) → A)
    (law : ∀ x, descr (fun y => Carrier.eq A y x) = x) (p : A → Carrier.bool.{u}) :
    unique A p = rep A (if ∃! x, Carrier.Truth (p x) then some (descr p) else none) :=
  Proofs.theOpt_rep A descr law p

end Silmaril.Logic.Isabelle.HOL.Native.Optional
