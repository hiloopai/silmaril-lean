module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Closed.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Closed

/-! # Read finite displays, arithmetic maps and families of finite sets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
open Core Elaboration Literals Equations Enumeration
open Cases (Reader Reading)
variable {w : World} {a : Ty 0} (h : Carriers w.types) (L : LogicLib w) (k : Codec w)

theorem box_spec {d} {Γ : Ctx 0 d} (ρ : @Env 0 d w.types Fin.elim0 Γ) (test : Test w a) (xs : Terms w Γ a) :
    letI := w.types
    h.elts Fin.elim0 a ((box L k test xs).eval w.runtime Fin.elim0 ρ) =
      {x | x ∈ xs.map fun t => t.eval w.runtime Fin.elim0 ρ} :=
  Proofs.box_spec h L k ρ test xs

theorem Members.equal {x y : Closed w (set a)} {xs ys : List (Ground w a)}
    (X : Members h x xs) (Y : Members h y ys) : value x = value y ↔ xs ⊆ ys ∧ ys ⊆ xs := by
  erw [← (h.pred Fin.elim0 a).injective.eq_iff, Sets.equal_iff]
  change h.elts Fin.elim0 a _ = h.elts Fin.elim0 a _ ↔ _
  erw [X, Y, le_antisymm_iff]; rfl

abbrev Listed {a : Ty 0} (s : Closed w (set a)) := {xs : List (Ground w a) // Members h s xs}

def fit? (s : Closed w (set a)) {t : Closed w (set a)} {xs : List (Ground w a)} (X : Members h t xs) :
    Option (Listed h s) := do
  let ⟨ok⟩ ← sameValue? s t
  return ⟨xs, (congrArg (h.elts Fin.elim0 a) ok).trans X⟩

def values? (read : Reader w a) : (xs : List (Closed w a)) → Option {ys : List (Ground w a) // xs.map value = ys}
  | [] => some ⟨[],rfl⟩
  | x :: xs => do
    let z ← read x
    let ys ← values? read xs
    return ⟨z.val :: ys.val, congrArg₂ List.cons z.property ys.property⟩

def displayOf? (test : Test w a) (read : Reader w a) (s : Closed w (set a)) : Option (Listed h s) := do
  let _ := w.types
  let xs ← displayAt? Fin.elim0 a s.erase
  let ys ← values? read xs
  have X : Members h (box L k test xs) (xs.map value) := box_spec h L k (Recursion.emptyEnv _) test xs
  fit? h s (ys.property ▸ X)

def pair? (first : Reader w .nat) (second : Reader w a) : Reader w (.prod .nat a) := fun p => do
  let _ := w.types
  let .app (.app _ u) v := p.erase | none
  let u ← u.check Fin.elim0 .nat
  let v ← v.check Fin.elim0 a
  let op : Closed w (.arr .nat (.arr a (.prod .nat a))) := (Data.pair .nat a).map L.data.hom
  let ⟨eq⟩ ← sameValue? p (lem_app% op [u,v])
  let x ← first u
  let y ← second v
  have mk : value op = Prod.mk := L.data.eval _ _ _
  return ⟨(x.val,y.val), eq.trans (by change value op _ _ = _; erw [mk]; exact congrArg₂ Prod.mk x.property y.property)⟩

variable (on : w.rules.isSome) {base : TypeModel} {hd : w.types = Scalar.types base}
  (i : Adapter.Imports base w hd) (hints : List Nat)

def arithmetic? (op : Closed w binary) : Option (Reading op) :=
  letI := Scalar.types base
  [Scalar.Arithmetic.add, .mult, .minus].findSome? fun c => do
    let t := (Scalar.External.arithmetic .nat c).term
    let ⟨law⟩ ← through? (a := binary) on (P := fun f => f = c.eval (α := Nat)) (fun u => do
      let ⟨e⟩ ← sameValue? u (t.map i.scalar.hom)
      return ⟨e.trans (eq_of_heq (scalar_value i t))⟩) 5 op
    return ⟨_, law⟩

def closed? (a : Ty 0) (x : Core.Linked w.frag 0 1) : Option (Closed w a) := do
  let t ← x.check inputs a
  let r : Indreln.Binders.Ren Fin.elim0 inputs := fun j => j.elim0
  return (← Recursion.Ranked.narrow r t).val

/-- A pointwise equation for all inputs. The operand that did not
narrow to a constant must match the lambda-bound variable. -/
def part? (f : Closed w unary) : Option (Reading f) := do
  if let some eq := sameValue? f (.lam (.var 0)) then return ⟨id, eq.down⟩
  let .lam _ (.app (.app op x) y) := f.erase | none
  let op ← closed? binary op
  let opValue ← arithmetic? on i op
  [false,true].findSome? fun flip => do
    let t ← closed? .nat (if flip then x else y)
    let v ← number? on i hints t
    let ⟨ok⟩ ← sameValue? f (sectionAt op t flip)
    have e : value (sectionAt op t flip) = sectionValue (value op) (value t) flip := by cases flip <;> rfl
    return ⟨sectionValue opValue.val v.val flip, (ok.trans e).trans
      (congrArg₂ (fun f n => sectionValue f n flip) opValue.property v.property)⟩

def function? (f : Closed w unary) : Option (Reading f) :=
  part? on i hints f <|> do
    let x := Recursion.Ranked.field w on f
    let y := Recursion.Ranked.field w on x.val
    return (← part? on i hints y.val).before (y.property.trans x.property).symm

def family? (f : Closed w setFn) : Option {F : Nat → List Nat // Fibers h f F} := do
  let _ := w.types
  let .lam _ body := f.erase | none
  let xs ← displayAt? inputs .nat body
  let ⟨eq⟩ ← sameValue? f (.lam (box L k k.naturals xs))
  let fs ← values? (function? on i hints) (xs.map Term.lam)
  return ⟨fun n => fs.val.map (fun z => z n), by
    intro n; dsimp only; erw [eq, ← fs.property, List.map_map, List.map_map]
    exact box_spec h L k ((Recursion.emptyEnv _).push (a := .nat) n) k.naturals xs⟩

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
