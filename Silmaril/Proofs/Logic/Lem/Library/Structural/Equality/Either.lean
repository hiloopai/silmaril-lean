module

public import Silmaril.Proofs.Logic.Lem.Library.Structural.Equality.Pair
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # The paired match in the pinned Either comparison -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Either.Source.Proofs
open Core Shallow Structural.Source Equality.Proofs
set_option maxRecDepth 40000

variable {D : TypeModel} (h : (group old).Realizes D)

def typeFiles := lem_files% ["either.lem" => "type either 'a 'b
  = Left  of 'a
  | Right of 'b"]

def ty (a : Fin 2 → Ty 2) : Ty 2 := .named Either.head sizes a

def inferred (i : Fin 2) := (Pair.inferred (k := 2) (nominal 0) i).get (by
  have ok : ∀ j, (Pair.inferred (k := 2) (nominal 0) j).isSome := by decide +kernel
  exact ok i)

theorem same : inferred = fun _ => args 0 := by
  apply List.ofFn_injective; apply congrArg₂ (fun f g => [f, g])
  all_goals apply List.ofFn_injective; lem_rfl

def cmp (i : Fin 2) : Ty 2 := Basic.cmpTy (.param i)

def ctx := (Ctx.push Fin.elim0 (cmp 0)).push (cmp 1)

variable (δ : TyEnv 2) (f : (δ 0).carrier → (δ 0).carrier → Bool) (g : (δ 1).carrier → (δ 1).carrier → Bool)

def paired : Pair.Rows (D := D) δ ty (args 0) := fun p e x y =>
  let paramsAt (n : Fin 2) : TyEnv 2 := fun j => @Ty.denote _ D δ (p n j)
  let testAt (n i : Fin 2) (u : @Val _ D δ (ty (p n))) :=
    if test (check.original h) check.eq sizes (paramsAt n) 0 i u then true else false
  let getL (n : Fin 2) (u : @Val _ D δ (ty (p n))) : (δ 0).carrier :=
    let ee := congrArg (fun q => @Val _ D δ (q n 0)) e
    cast ee (project (check.original h) check.eq sizes (paramsAt n) 0 (0 : Fin 2) u (0 : Fin 1))
  let getR (n : Fin 2) (u : @Val _ D δ (ty (p n))) : (δ 1).carrier :=
    let ee := congrArg (fun q => @Val _ D δ (q n 1)) e
    cast ee (project (check.original h) check.eq sizes (paramsAt n) 0 (1 : Fin 2) u (0 : Fin 1))
  let row i := if testAt 0 i x then testAt 1 i y else false
  if row 0 then f (getL 0 x) (getL 1 y) else
  if row 1 then g (getR 0 x) (getR 1 y) else false

def compareCode (x y : Input D (k := 0) δ) :=
  let ρ : @Env _ _ D δ (Fin.elim0 : Ctx 2 0) := fun i => i.elim0
  Pair.run ctx δ ((ρ.push (a := cmp 0) f).push (a := cmp 1) g)
    (typeFiles.link _ D ((check.plan h).withPatterns .hol).hooks (by lem_rfl))
    ty (args 0) inferred same (by lem_rfl) (paired h δ f g) x y

theorem parsed : (equalRef h).apply δ = compareCode h δ := by lem_rfl

def normal (u v : Input D (k := 0) δ) : Bool :=
  let row i := if hit h (k := 0) δ i u then hit h (k := 0) δ i v else false
  if row 0 then f (left h (k := 0) δ u) (left h (k := 0) δ v) else
  if row 1 then g (right h (k := 0) δ u) (right h (k := 0) δ v) else false

theorem pair_norm : paired h δ f g (fun _ => args 0) rfl = normal h δ f g := by lem_rfl

theorem normal_rep (x y : (δ 0).carrier ⊕ (δ 1).carrier) :
    normal h δ f g (rep h (k := 0) δ x) (rep h (k := 0) δ y) = sumBy f g x y := by
  unfold normal; dsimp only; simp only [hit_rep h (k := 0) δ]
  cases x <;> cases y <;> simp only [left_rep h (k := 0) δ, right_rep h (k := 0) δ] <;> lem_rfl

theorem code_norm (x y : Input D (k := 0) δ) : compareCode h δ f g x y = normal h δ f g x y :=
  (Pair.run_eq (e := same) ..).trans (congrFun (congrFun (pair_norm h δ f g) x) y)

theorem equal_rep (x y : (δ 0).carrier ⊕ (δ 1).carrier) :
    (equalRef h).apply δ f g (rep h (k := 0) δ x) (rep h (k := 0) δ y) = sumBy f g x y := by
  rw [parsed]
  exact (code_norm ..).trans (normal_rep h δ f g x y)

theorem structural_iff :
    Lists.Equality.Structural ((equalRef h).apply δ f g) ↔
      Lists.Equality.Structural f ∧ Lists.Equality.Structural g := by
  refine (transport (rep h (k := 0) δ) _ _ (equal_rep h δ f g)).trans ?_
  constructor
  · intro s
    exact ⟨fun x y => by simpa [sumBy] using s (.inl x) (.inl y),
      fun x y => by simpa [sumBy] using s (.inr x) (.inr y)⟩
  · rintro ⟨l, r⟩ x y; cases x <;> cases y <;> simp [sumBy]
    · exact l _ _
    · exact r _ _

end Silmaril.Logic.Lem.Library.Structural.Either.Source.Proofs
