module

public import Silmaril.Logic.Lem.Numeric.Adapter.Expression
public import Silmaril.Logic.Lem.Elaboration.Expression.Check

/-! # Recursive vector hook with certified subexpression premises -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration
open Core (Term TypeModel Ctx)

variable {T : TypeModel} {w : World} {r : Rules} {ns : Namespace}
  {ps ls : List String} {Γ : Ctx ps.length ls.length}

structure Operations (T : TypeModel) (w : World) (r : Rules) where
  policy : w.rules = some r
  types : w.types = Vector.types T
  vec : @Pattern.Includes (Vector.types T) _ _ (w.runtimeAt types) (Vector.model T)
  permits : ∀ ns ps ls Γ e a t cs, vectorStep T w.frame ps ls Γ e a t cs →
    r.step w.frame ns ps ls Γ e a t cs

def Operations.checked (o : Operations T w r) {e a} (t : Term w.frag Γ a)
    (cs : List (Premise w.frag ps)) (h : Step (w.runtimeAt o.types) ps ls Γ e t cs)
    (children : ∀ c ∈ cs, Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase) :
    Checked w ns ps ls Γ e a :=
  Checked.adaptStep t cs o.policy (o.permits _ _ _ _ _ _ _ _ ⟨o.types, h⟩) children

def closedSize : (x : Surface.Length) → Check {v // ClosedSize x v}
  | ⟨_, .const c⟩ => .ok ⟨c, .lit c, .lit c, rfl⟩
  | x => do
    let ⟨p, h⟩ ← Source.length [] x
    return ⟨p.eval Fin.elim0, p, h, rfl⟩

def Operations.bit (o : Operations T w r) (b : Bool) :
    Checked w ns ps ls Γ (.lit (.bit b)) Vector.bit :=
  letI := Vector.types T
  let t := (Vector.bitLit (Γ := Γ) b).map o.vec.hom
  o.checked t [] (.bit (fun δ ρ => o.vec.eval δ (Vector.bitLit b) ρ)) (by simp)

def Operations.literal (o : Operations T w r) (xs : List Surface.Expr) (a : Core.Ty ps.length)
    (bs : ∀ i, Checked w ns ps ls Γ (xs.get i).val a) :
    Checked w ns ps ls Γ (.vector xs) (Vector.vec a xs.length) :=
  letI := Vector.types T
  let us := fun i => (bs i).term
  let t := Vector.build o.vec.hom a xs.length us
  o.checked t (List.ofFn fun i => (bs i).premise)
    (.literal us (fun δ ρ i => congrFun (Vector.eval_build o.vec δ ρ a _ us) i)) (by
      intro _ mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      exact (bs i).lowers)

def Operations.access (o : Operations T w r) (x : Surface.Expr) (first : Surface.Length)
    (last : Option Surface.Length) (v : Synth w ns ps ls Γ x.val) :
    Check (Synth w ns ps ls Γ (.access x first last)) :=
  letI := Vector.types T; do
  let some vi := Vector.info? o.vec v.1 | reject x.span "expected a vector"
  let a := vi.family.elem
  let k := vi.width
  let xs ← requireType x.span (Vector.vec a k) v
  let ⟨lo, hlo⟩ ← closedSize first
  match (dependent := true) last with
  | none =>
    if lt : lo < k then
      let i : Fin k := ⟨lo, lt⟩
      let t := Term.app ((Vector.get a k i).map o.vec.hom) xs.term
      let law := fun δ ρ => congrFun (Vector.eval_get o.vec δ ρ a k i) (xs.term.eval (w.runtimeAt o.types) δ ρ)
      return ⟨a, o.checked t [xs.premise] (.index xs.term i hlo law) (by simpa [Checked.premise] using xs.lowers)⟩
    else reject first.span "index outside vector"
  | some last =>
    let ⟨hi, hhi⟩ ← closedSize last
    if h : lo ≤ hi ∧ hi ≤ k then
      have fits : lo + (hi-lo) ≤ k := by omega
      let t := Term.app ((Vector.sub a k lo (hi-lo) fits).map o.vec.hom) xs.term
      let law := fun δ ρ j => congrFun (congrFun (Vector.eval_sub o.vec δ ρ a k lo (hi-lo) fits)
        (xs.term.eval (w.runtimeAt o.types) δ ρ)) j
      return ⟨_, o.checked t [xs.premise] (.slice xs.term h.1 h.2 hlo hhi law)
        (by simpa [Checked.premise] using xs.lowers)⟩
    else reject last.span "reversed or out-of-range slice"

def Operations.hook (o : Operations T w r) : ExpressionHook w :=
  letI := Vector.types T
  fun _ _ go ls Γ e hint =>
    let elt := (hint.bind fun t => (Vector.info? o.vec t).map fun v => v.family.elem)
    match e with
    | ⟨_, .lit (.bit b)⟩ => some (.ok ⟨_, o.bit b⟩)
    | ⟨sp, .vector []⟩ => some <| do
      let some a := elt | reject sp "empty vector needs an element type"
      return ⟨_, o.literal [] a (fun i => i.elim0)⟩
    | ⟨_, .vector (x :: xs)⟩ => some <| do
      let ⟨a, b⟩ ← go ls Γ x elt
      let bs ← gather fun (i : Fin xs.length) => do
        let y := xs.get i
        requireType y.span a (← go ls Γ y (some a))
      return ⟨_, o.literal (x :: xs) a (Fin.cases b bs)⟩
    | ⟨_, .access x first last⟩ => some <| do
      o.access x first last (← go ls Γ x none)
    | _ => none

end Silmaril.Logic.Lem.Numeric.Adapter
