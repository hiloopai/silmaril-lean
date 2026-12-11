module

public import Silmaril.Logic.Lem.Reconstruction.Language.Extras.Lowering
import Silmaril.Logic.Lem.Library.Scalar.Thms

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Extras.Proofs
open Core Expression Library

variable {T D : TypeModel} {F : Fragment} {g : Store} {ns : Elaboration.Namespace}
  {ps : List String} {sizes : List (String × Nat)} {foreign : Bool} {δ : TyEnv ps.length}

theorem atoms {M : @Model (Scalar.types T) F} {E : TokenEnv (Scalar.types T)}
    {v : @Patterns.Ops (Scalar.types T) _ δ}
    (h : ScalarValues v) (data : @Pattern.Includes (Scalar.types T) _ _ M (@Data.model (Scalar.types T)))
    (lib : @Pattern.Includes (Scalar.types T) _ _ M (Scalar.model T))
    (ext : @Pattern.Includes (Scalar.types T) _ _ M (backendModel E g))
    (ok : Condition (Atoms g ns ps sizes foreign) F) :
    letI := Scalar.types T
    Realizes M δ (Atoms.code data.hom lib.hom ext.hom) ok (Atoms.meaning E v) := by
  let _ : TypeModel := Scalar.types T
  intro q n qs op cs _
  funext ρ
  cases op with
  | unit => exact (lib.eval δ _ ρ).trans h.unit.symm
  | char => exact (lib.eval δ _ ρ).trans (h.char _).symm
  | string => exact (lib.eval δ _ ρ).trans (h.string _).symm
  | number => exact congrArg ((cs 0).eval M δ ρ) ((lib.eval δ _ ρ).trans (h.numeral _).symm)
  | size => exact data.eval δ _ ρ
  | typed => rfl
  | backend r _ => exact ext.eval δ (.global r) ρ

theorem vectors {M : @Model (Numeric.Vector.types T) F} {v : @Patterns.Ops (Numeric.Vector.types T) _ δ}
    (h : Positional v) (lib : @Pattern.Includes (Numeric.Vector.types T) _ _ M (Numeric.Vector.model T))
    (ok : Condition (Vectors ps sizes) F) :
    letI := Numeric.Vector.types T
    Realizes M δ (Numeric.Source.Meaning.Vectors.code lib.hom) ok (Vectors.meaning v) := by
  let _ : TypeModel := Numeric.Vector.types T
  intro q n qs op cs hh
  refine (Numeric.Source.Meaning.Vectors.realizes lib δ ok op cs hh).trans ?_
  funext ρ
  cases op with
  | bit => exact (h.bit _).symm
  | literal => exact (h.vector ..).symm
  | index => exact (h.get ..).symm
  | slice =>
    simp only [Numeric.Source.Meaning.Vectors.value, Vectors.meaning, Patterns.Ops.slice,
      h.vector, h.get]
    rfl

section Records
variable {a : Ty ps.length} {r : RecordLayout ns a} {fs : Fields} (x : Supplied r fs)
  (xs : x.Values (D := D) δ) {get : Selectors (D := D) δ} {make : Constructors (D := D) δ}

theorem at_slot (i) (h : ∃ j, x.slot j = x.slot i) : x.entry xs h = xs i := by
  have e (j : Fin fs.length) (eq : x.slot j = x.slot i) : eq ▸ xs j = xs i := by
    cases x.unique eq
    rfl
  exact e h.choose h.choose_spec

theorem make_iff (all : Function.Surjective x.slot) (laws : r.Laws get make) (v : Val δ a) :
    x.Observed xs get v none ↔ v = make r (fun j => x.entry xs (all j)) := by
  constructor
  · intro h
    rw [← laws.eta v]
    apply congrArg (make r)
    funext j
    obtain ⟨i, rfl⟩ := all j
    exact (h.1 i).trans (at_slot x xs i _).symm
  · rintro rfl
    refine ⟨fun i => ?_, by simp⟩
    rw [laws.fields]
    exact at_slot x xs i _

theorem replace_iff (laws : r.Laws get make) (v old : Val δ a) :
    x.Observed xs get v (some old) ↔ v = make r (x.replace xs (r.read get old)) := by
  constructor
  · intro h
    rw [← laws.eta v]
    apply congrArg (make r)
    funext j
    unfold Supplied.replace
    split
    · rename_i hit
      obtain ⟨i, rfl⟩ := hit
      exact (h.1 i).trans (at_slot x xs i _).symm
    · exact h.2 old rfl j ‹_›
  · rintro rfl
    refine ⟨fun i => ?_, fun z eq j absent => ?_⟩
    · rw [laws.fields, Supplied.replace, dite_eq_left ⟨i, rfl⟩]
      exact at_slot x xs i _
    · cases Option.some.inj eq
      rw [laws.fields, Supplied.replace, dite_eq_right absent]

end Records

section Bindings
variable [O : @Pattern.Observations D] {M : @Model D F} (L : Sugar.Library M)
  {l : Pattern.Locals ps.length} {a b : Ty ps.length} {p : Pattern.Pat M a} {ρ : Env δ l.ctx}

theorem branches {f : Val δ a → Option (Env δ (p.scope l).ctx)}
    {next : Env δ (p.scope l).ctx → Val δ b} {rest : Sugar.Expr M (p.scope l) b}
    (hit : ∀ x σ, f x = some σ ↔ p.Matches δ x l ρ σ)
    (body : ∀ σ, (rest.lower L).eval M δ σ = next σ) :
    Branches p ρ rest (fun x => (f x).map next) := by
  intro x y
  simp only [Option.map_eq_some_iff, hit, ← Sugar.Expr.lower_iff L, body]

theorem quant {all : Bool} {e : Surface.Expr} {d : Sugar.Domain M l.ctx a}
    {rest : Sugar.Expr M (p.scope l) .bool} {k : Val δ a → Option Bool}
    (branch : Branches p ρ rest k) :
    ((Sugar.Expr.quant all d p rest).lower L).eval M δ ρ =
      Query.range δ (d.mem δ ρ) (.test all e) trivial k := by
  classical
  apply (Sugar.Expr.lower_iff L δ _ ρ _).mpr
  cases all
  · simp only [Sugar.Expr.Denotes, Bool.false_eq_true, ↓reduceIte, Query.range]
    erw [decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, hv⟩
      obtain ⟨σ, hit, result⟩ := (branch x true).mp hv
      exact ⟨x, σ, hx, hit, result⟩
    · rintro ⟨x, σ, hx, hit, result⟩
      exact ⟨x, hx, (branch x true).mpr ⟨σ, hit, result⟩⟩
  · simp only [Sugar.Expr.Denotes, ↓reduceIte, Query.range]
    erw [decide_eq_true_eq]
    constructor
    · intro h x σ mem hit
      apply (Sugar.Expr.lower_iff L ..).mp
      cases eq : (show Bool from (rest.lower L).eval M δ σ) with
      | true => exact eq
      | false => exact (h x mem ((branch x false).mpr ⟨σ, hit, (Sugar.Expr.lower_iff L ..).mp eq⟩)).elim
    · intro h x mem hn
      obtain ⟨σ, hit, no⟩ := (branch x false).mp hn
      cases ((Sugar.Expr.lower_iff L ..).mpr no).symm.trans ((Sugar.Expr.lower_iff L ..).mpr (h x σ mem hit))

theorem image {e pred : Surface.Expr} {d : Sugar.Domain M l.ctx a}
    {rest : Sugar.Expr M (p.scope l) (Sugar.setTy b)} {k : Val δ a → Option (Val δ (Sugar.Sets.ty b))}
    (h : Sugar.Sets.Realizes D) (branch : Branches p ρ rest (fun x => (k x).map (members δ b))) :
    ((Sugar.Expr.image d p rest).lower L).eval M δ ρ =
      members δ b (Query.range δ (d.mem δ ρ) (.image b e pred) trivial k) := by
  classical
  apply (Sugar.Expr.lower_iff L δ _ ρ _).mpr
  intro y
  erw [Query.range, members_pack h, decide_eq_true_eq]
  constructor
  · rintro ⟨x, v, mem, hv, hy⟩
    obtain ⟨σ, hit, body⟩ := (branch x _).mp (Option.map_eq_some_iff.mpr ⟨v, hv, rfl⟩)
    exact ⟨x, σ, _, mem, hit, body, hy⟩
  · rintro ⟨x, σ, s, mem, hit, body, hy⟩
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ((branch x s).mpr ⟨σ, hit, body⟩)
    exact ⟨x, v, mem, hv, hy⟩

theorem collect {e pred : Surface.Expr} {ts : Term F l.ctx (.list a)}
    {rest : Sugar.Expr M (p.scope l) (.list b)} {k : Val δ a → Option (List (Val δ b))}
    (branch : Branches p ρ rest k) :
    ((Sugar.Expr.collect ts p rest).lower L).eval M δ ρ =
      Query.onList δ (ts.eval M δ ρ) (.collect b e pred) k := by
  apply (Sugar.Expr.lower_iff L δ _ ρ _).mpr
  let step (x : Val δ a) (ys : List (Val δ b)) :=
    (∃ σ, p.Matches δ x l ρ σ ∧ rest.Denotes δ σ ys) ∨ ((¬ ∃ σ, p.Matches δ x l ρ σ) ∧ ys = [])
  have each (x : Val δ a) : step x ((k x).getD []) := by
    cases eq : k x with
    | some v => exact .inl ((branch x v).mp eq)
    | none =>
      refine .inr ⟨?_, rfl⟩
      rintro ⟨σ, hit⟩
      have := (branch x _).mpr ⟨σ, hit, (Sugar.Expr.lower_iff L ..).mp rfl⟩
      cases eq.symm.trans this
  have all (xs : List (Val δ a)) : Sugar.Segments step xs (xs.flatMap fun x => (k x).getD []) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => rw [List.flatMap_cons]; exact .cons (each x) ih
  exact all _

theorem bindCase {m : Ty ps.length} (op : Term F l.ctx (.arr m (.arr (.arr a b) b)))
    (act : Term F l.ctx m) (miss : F.Const Sugar.arbitraryScheme)
    {rest : Sugar.Expr M (p.scope l) b} {k : Val δ a → Option (Val δ b)}
    (branch : Branches p ρ rest k)
    (point : M Sugar.arbitraryScheme miss (fun _ => b.denote δ) = (b.denote δ).point) :
    ((Sugar.Expr.bindCase op act p miss rest).lower L).eval M δ ρ =
      op.eval M δ ρ (act.eval M δ ρ) (fun x => (k x).getD (b.denote δ).point) := by
  apply (Sugar.Expr.lower_iff L δ _ ρ _).mpr
  refine ⟨_, ?_, ?_, rfl⟩
  · intro x σ hit
    have h := (Sugar.Expr.lower_iff L δ rest σ _).mp rfl
    have eq := (branch x _).mpr ⟨σ, hit, h⟩
    simpa only [eq, Option.getD_some] using h
  · intro x no
    cases eq : k x with
    | none => simpa only [eq, Option.getD_none] using point.symm
    | some y => obtain ⟨σ, hit, _⟩ := (branch x y).mp eq; exact (no ⟨σ, hit⟩).elim

theorem bind {m : Ty ps.length} (op : Term F l.ctx (.arr m (.arr (.arr a b) b)))
    (act : Term F l.ctx m) (total : p.irrefutable = true)
    {rest : Sugar.Expr M (p.scope l) b} {k : Val δ a → Option (Val δ b)}
    (branch : Branches p ρ rest k) :
    ((Sugar.Expr.bind op act p total rest).lower L).eval M δ ρ =
      op.eval M δ ρ (act.eval M δ ρ) (fun x => (k x).getD (b.denote δ).point) := by
  apply (Sugar.Expr.lower_iff L δ _ ρ _).mpr
  refine ⟨_, ?_, rfl⟩
  intro x σ hit
  have h := (Sugar.Expr.lower_iff L δ rest σ _).mp rfl
  have eq := (branch x _).mpr ⟨σ, hit, h⟩
  simpa only [eq, Option.getD_some] using h

open Classical in
theorem display (h : Sugar.Sets.Realizes D) (Q : Sugar.EqualityAt M a) {n : Nat}
    (ts : Fin n → Term F l.ctx a) :
    ((Sugar.Expr.set Q (List.ofFn ts)).lower L).eval M δ ρ =
      members δ a (packSet δ a (fun y => decide (∃ i, (ts i).eval M δ ρ = y))) := by
  apply (Sugar.Expr.lower_iff L δ _ ρ _).mpr
  intro y
  erw [members_pack h, decide_eq_true_eq]
  simp only [List.mem_ofFn, exists_exists_eq_and]

end Bindings

end Silmaril.Logic.Lem.Reconstruction.Language.Extras.Proofs
