module

public import Silmaril.Proofs.Logic.Lem.Library.Structural.Equality.Pair
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # The paired match in the pinned Maybe comparison -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Proofs
open Core Shallow Structural.Source Equality.Proofs
set_option maxRecDepth 40000

variable {D : TypeModel} (h : (group old).Realizes D)

def typeFiles := lem_files% ["maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a"]

def ty (a : Fin 1 → Ty 1) : Ty 1 := .named Maybe.head sizes a

def inferred (i : Fin 2) := (Pair.inferred (k := 1) (nominal 0) i).get (by
  have ok : ∀ j, (Pair.inferred (k := 1) (nominal 0) j).isSome := by decide +kernel
  exact ok i)

theorem same : inferred = fun _ => args 0 := by
  apply List.ofFn_injective; apply congrArg₂ (fun f g => [f, g])
  all_goals apply List.ofFn_injective; lem_rfl

def cmp : Ty 1 := Basic.cmpTy (.param 0)

def ctx := Ctx.push Fin.elim0 cmp

variable (δ : TyEnv 1) (eq : (δ 0).carrier → (δ 0).carrier → Bool)

def paired : Pair.Rows (D := D) δ ty (args 0) := fun p e x y =>
  let paramsAt (n : Fin 2) : TyEnv 1 := fun j => @Ty.denote _ D δ (p n j)
  let testAt (n i : Fin 2) (u : @Val _ D δ (ty (p n))) :=
    if test (check.original h) check.eq sizes (paramsAt n) 0 i u then true else false
  let get (n : Fin 2) (u : @Val _ D δ (ty (p n))) : (δ 0).carrier :=
    let ee := congrArg (fun q => @Val _ D δ (q n 0)) e
    cast ee (project (check.original h) check.eq sizes (paramsAt n) 0 (1 : Fin 2) u (0 : Fin 1))
  let row i j := if testAt 0 i x then testAt 1 j y else false
  if row 0 0 then true else
  if row 0 1 then false else
  if row 1 0 then false else
  if row 1 1 then eq (get 0 x) (get 1 y) else true

def compareCode (x y : Input D (k := 0) δ) :=
  let ρ : @Env _ _ D δ (Fin.elim0 : Ctx 1 0) := fun i => i.elim0
  Pair.run ctx δ (ρ.push (a := cmp) eq)
    (typeFiles.link _ D ((check.plan h).withPatterns .hol).hooks (by lem_rfl))
    ty (args 0) inferred same (by lem_rfl) (paired h δ eq) x y

theorem parsed : (equalRef h).apply δ = compareCode h δ := by lem_rfl

def normal (u v : Input D (k := 0) δ) : Bool :=
  let row i j := if hit h (k := 0) δ i u then hit h (k := 0) δ j v else false
  if row 0 0 then true else if row 0 1 then false else if row 1 0 then false else
    if row 1 1 then eq (payload h (k := 0) δ u) (payload h (k := 0) δ v) else true

theorem pair_norm : paired h δ eq (fun _ => args 0) rfl = normal h δ eq := by lem_rfl

theorem normal_rep (x y : Option (δ 0).carrier) :
    normal h δ eq (rep h (k := 0) δ x) (rep h (k := 0) δ y) = optionBy eq x y := by
  unfold normal; dsimp only; simp only [hit_rep h (k := 0) δ]
  cases x <;> cases y <;> (try simp only [payload_rep h (k := 0) δ]) <;> lem_rfl

theorem code_norm (x y : Input D (k := 0) δ) : compareCode h δ eq x y = normal h δ eq x y :=
  (Pair.run_eq (e := same) ..).trans (congrFun (congrFun (pair_norm h δ eq) x) y)

theorem equal_rep (x y : Option (δ 0).carrier) :
    (equalRef h).apply δ eq (rep h (k := 0) δ x) (rep h (k := 0) δ y) = optionBy eq x y := by
  rw [parsed]
  exact (code_norm ..).trans (normal_rep h δ eq x y)

theorem structural_iff :
    Lists.Equality.Structural ((equalRef h).apply δ eq) ↔
      Lists.Equality.Structural eq := by
  refine (transport (rep h (k := 0) δ) _ _ (equal_rep h δ eq)).trans ?_
  constructor
  · intro s x y; simpa [optionBy] using s (some x) (some y)
  · intro s x y; cases x <;> cases y <;> simp [optionBy]; exact s _ _

end Silmaril.Logic.Lem.Library.Structural.Maybe.Source.Proofs
