module
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Defs
public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Proofs
open Core Datatype
open Comparison (V O assign)

variable {w : Elaboration.World} (L : Inputs w) (δ : TyEnv 4) (i j : Fin 4)
private theorem left (a : X δ i) :
    encode L δ i j (.inl a) = L.exported.layout.make Adapter.anchor (params w.types δ i j) (0 : Fin 1)
      (0 : Fin 2) (fun _ => a) :=
  L.exported.atSymbol (i := (0 : Fin 1)) (c := (0 : Fin 2)) rfl rfl L.left.property (params w.types δ i j) (fun _ => a)
private theorem right (a : X δ j) :
    encode L δ i j (.inr a) = L.exported.layout.make Adapter.anchor (params w.types δ i j) (0 : Fin 1)
      (1 : Fin 2) (fun _ => a) :=
  L.exported.atSymbol (i := (0 : Fin 1)) (c := (1 : Fin 2)) rfl rfl L.right.property (params w.types δ i j) (fun _ => a)
private def test (k : Fin 2) (x : @Val _ w.types δ (sum i j)) :=
  L.exported.layout.test Adapter.anchor (params w.types δ i j) (0 : Fin 1) k x
private def get (k : Fin 2) (x : @Val _ w.types δ (sum i j)) :=
  L.exported.layout.select Adapter.anchor (params w.types δ i j) (0 : Fin 1) k x (0 : Fin 1)
private def tree : @Val _ w.types δ sig.body :=
  fun f g x y =>
    let both := fun a b => if (if test L δ 0 2 a x then true else false) then
      (if test L δ 1 3 b y then true else false) else false
    let ll := f (get L δ 0 2 0 x) (get L δ 1 3 0 y)
    let rr := g (get L δ 0 2 1 x) (get L δ 1 3 1 y)
    if both 0 0 then ll else if both 1 1 then rr else if both 0 1 then token L δ .lt
    else if both 1 0 then token L δ .gt else ll

private theorem run (ok : w.rules.isSome) :
    @Term.value _ w.types _ _ w.runtime (body L) δ = tree L δ := by
  let _ := w.types
  simp only [body, rows, Comparison.cond, hit, project, Group.useOp, Term.value, Term.eval, Term.eval_map,
    w.dataLaw ok]
  funext f g x y
  repeat' erw [Term.eval_map]
  erw [L.ops.agrees, w.dataLaw ok]
  rfl

theorem equations (ok : w.rules.isSome) (z : Saved L) : Equations L δ (w.runtime _ z.sym δ) := by
  rw [z.agrees, run L δ ok]
  intro f g x y
  cases x <;> cases y <;>
    simp only [tree, test, get, left, right]
  all_goals repeat' erw [Group.Realizes.test_make]
  all_goals repeat' erw [Group.Realizes.select_make]
  all_goals rfl

theorem bijective : Function.Bijective (encode L δ i j) := by
  let h := L.exported.layout
  let p := params w.types δ i j
  let injection (ν : Fin 0 → Nat) : X δ i ⊕ X δ j → @Val _ w.types p ((Library.Structural.Either.header L.old).self ν 0)
    | .inl a => h.make ν p (0 : Fin 1) (0 : Fin 2) (fun _ => a)
    | .inr b => h.make ν p (0 : Fin 1) (1 : Fin 2) (fun _ => b)
  have eq : encode L δ i j = injection Adapter.anchor := by
    funext x
    cases x with
    | inl a => exact left L δ i j a
    | inr b => exact right L δ i j b
  rw [eq]
  change Function.Bijective (injection Adapter.anchor)
  rw [show (Adapter.anchor : Fin 0 → Nat) = Fin.elim0 from Subsingleton.elim _ _]
  have pack : injection Fin.elim0 = Library.Structural.Either.pack h p := by
    funext x; cases x <;> rfl
  rw [pack]
  exact (Library.Structural.Either.view h p).symm.bijective

theorem determined (ok : w.rules.isSome) (z : Saved L) (other : @Val _ w.types δ sig.body) :
    Equations L δ other ↔ other = w.runtime _ z.sym δ := by
  constructor
  · intro e
    funext f g x y
    obtain ⟨x, rfl⟩ := (bijective L δ 0 2).2 x
    obtain ⟨y, rfl⟩ := (bijective L δ 1 3).2 y
    exact (e f g x y).trans ((equations L δ ok z f g x y).symm)
  · rintro rfl
    exact equations L δ ok z

variable (z : Saved L)

private theorem appHeq {A B C : Type} {f : A → B} {g : A → C}
    (e : B = C) (h : HEq f g) (x : A) : HEq (f x) (g x) := by
  cases e; cases h; rfl

private theorem packs (σ : Fin 4 → Ty 0) (i j : Fin 4) (x : V w (σ i) ⊕ V w (σ j)) :
    HEq (packAt L (σ i) (σ j) x) (encode L (assign w σ) i j x) := by
  have e : assign w (args₂ (σ i) (σ j)) = params w.types (assign w σ) i j := by
    funext k; exact Fin.cases rfl (fun _ => rfl) k
  have E := congrArg (fun p => (w.types.interpret Library.Structural.Either.head Datatype.Adapter.anchor p).carrier) e
  cases x with
  | inl a => exact appHeq E (congr_arg_heq (w.runtime _ L.left.val) e) a
  | inr c => exact appHeq E (congr_arg_heq (w.runtime _ L.right.val) e) c

private theorem transport {F G A B C D R : Type}
    {p : F → G → A → B → R} {q : F → G → C → D → R} {x : A} {y : B} {u : C} {v : D}
    (f : F) (g : G) (hp : HEq p q) (hx : HEq x u) (hy : HEq y v) :
    p f g x y = q f g u v := by cases hx; cases hy; cases hp; rfl

theorem ground (ok : w.rules.isSome) (a b c d : Ty 0)
    (f : V w a → V w b → O w) (g : V w c → V w d → O w)
    (x : V w a ⊕ V w c) (y : V w b ⊕ V w d) :
    sumAt L z a b c d f g (packAt L a c x) (packAt L b d y) =
      compareSum (@Term.value _ w.types _ _ w.runtime (Order.tag L.order .lt) Fin.elim0)
        (@Term.value _ w.types _ _ w.runtime (Order.tag L.order .gt) Fin.elim0) f g x y := by
  let σ := args₄ a b c d
  have e : HEq (sumAt L z a b c d) (w.runtime _ z.sym (assign w σ)) := cast_heq _ _
  exact (transport f g e (packs L σ 0 2 x) (packs L σ 1 3 y)).trans (equations L (assign w σ) ok z f g x y)

theorem packAt_surjective (a c : Ty 0) : Function.Surjective (packAt L a c) := by
  let σ := args₄ a a c c
  have e : assign w (args₂ a c) = params w.types (assign w σ) 0 2 := by
    funext k; exact Fin.cases rfl (fun _ => rfl) k
  have E := congrArg (fun p => (w.types.interpret Library.Structural.Either.head Datatype.Adapter.anchor p).carrier) e
  intro y
  obtain ⟨x, h⟩ := (bijective L (assign w σ) 0 2).2 (cast E y)
  exact ⟨x, eq_of_heq ((packs L σ 0 2 x).trans ((heq_of_eq h).trans (cast_heq _ _)))⟩

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Proofs
