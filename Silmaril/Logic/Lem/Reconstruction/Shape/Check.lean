module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Thms
public import Silmaril.Logic.Lem.Elaboration.Shape.Instance.Thms
public import Silmaril.Logic.Lem.Classes.Resolution.Defs

/-! # Checking source keys against a particular intrinsic derivation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Shape
open Core Elaboration
open Elaboration.Shape (Locals keyAt)
open Expression (Tree Forms Site)

variable {ps : List String} {X Y : Forms ps} {R : Rule X} {S : Rule Y}

/-- Untrusted intermediate proposals. The checker visits the exact
child tree even if the proposal is a clear carrier. -/
abbrev Hint (ps : List String) := (q : Site ps) → Locals q.ctx → Option (TupleShape.Key q.type)

def hint (w : World) (ns : Namespace) (ps : List String) (fuel := 128) : Hint ps :=
  fun q δ => (Elaboration.Shape.readNode w ns ps q.locals q.ctx δ fuel q.node q.type).map Subtype.val

/-- An extension can change the scope and key at each ordered child.
The rule must justify the change before any child is checked. -/
abbrev Plan (R : Rule X) := ∀ {q n} {qs : Fin n → Site ps} (op : X q qs) (root : Keys q),
  Option {children : ∀ i, Keys (qs i) // R op root children}

def Plan.sum (l : Plan R) (r : Plan S) : Plan (R.sum S) :=
  fun op root => match op with | .inl u => l u root | .inr u => r u root

def noPlan : Plan (ordinary (ps := ps)) := fun op => nomatch op

namespace Check

def written? (ns : Namespace) (ps : List String) (fuel : Nat)
    (t : Surface.Ty) {a} (k : TupleShape.Key a) : Option (PLift (Elaboration.Shape.TypeOf ns ps t.val k.val)) := do
  let ⟨x, hx⟩ ← Elaboration.Shape.annotation ns ps fuel t a
  if eq : x = k then some ⟨eq ▸ hx⟩ else none

def ascription? (ns : Namespace) (ps : List String) (fuel : Nat)
    (t : Surface.Ty) {a} (k : TupleShape.Key a) : Option (PLift (Ascription ns ps t k.val)) :=
  (written? ns ps fuel t k).map (fun g => ⟨.inl g.down⟩) <|>
  (PartialDomain.checkIn ns ps fuel t a).map (fun g => ⟨.inr (k.property.2.symm ▸ g.down)⟩)

def binder? (ns : Namespace) (ps : List String) (fuel : Nat)
    (p : Surface.Pattern) {a} (k : TupleShape.Key a) : Option (PLift (Binder ns ps p k.val)) :=
  match h : simple p with
  | none | some (_, none) => some ⟨by intro _ _ e; rw [h] at e; cases e⟩
  | some (_, some t) => do
    let ok ← ascription? ns ps fuel t k
    return ⟨by intro _ _ e; cases h.symm.trans e; exact ok.down⟩

def instance? (keys : Schemes) (name : Key) (s : Core.Scheme)
    {n} (args : Fin s.arity → Ty n) (k : TupleShape.Key (s.body.subst args)) :
    Option (PLift (Instance keys name s args k)) :=
  match h : keys name s with
  | none => none
  | some f => do
    let ks ← (Classes.collect fun i => Elaboration.Shape.recover (args i)) <|>
      (Elaboration.Shape.specialize f args [] _ (some k)).map (·.args)
    if eq : k = f.subst ks then some ⟨f, h, ks, eq⟩ else none

def arrow? {n} {a b : Ty n} (k : TupleShape.Key (.arr a b)) :
    Option (TupleShape.Key a × TupleShape.Key b) := do
  let .arr x y := k.val | none
  return (← keyAt a x, ← keyAt b y)

def item? {n} {a : Ty n} (k : TupleShape.Key (.list a)) :
    Option {x : TupleShape.Key a // k = list x} := do
  let .list d := k.val | none
  let x ← keyAt a d
  if h : k = list x then some ⟨x, h⟩ else none

end Check
open Check

variable {F : Fragment} {get : Expression.Lookup F} {ns : Namespace}

/-- Check all the source nodes, not just the result. Unannotated local
lets and the intermediate domains of applications need a proposal.
Neither missing evidence nor a conflict is a license to erase grouping. -/
def check? (keys : Schemes) (guess : Hint ps) (plan : Plan R) (fuel : Nat)
    {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length} :
    (t : Tree get ns ps X ls Γ e a) → (δ : Locals Γ) → (k : TupleShape.Key a) →
    Option (PLift (Tracks keys R t δ k))
  | .form op ts, δ, k => do
    let ⟨ks, ok⟩ ← plan op (δ, k)
    let hs ← Classes.collect fun i => check? keys guess plan fuel (ts i) (ks i).1 (ks i).2
    return ⟨ks, ok, fun i => (hs i).down⟩
  | .var (i := i) .., δ, k => if h : δ.get i = some k then some ⟨h⟩ else none
  | .global (k := name) r .., _, k => instance? keys name r.scheme r.args k
  | .bool, _, k => some ⟨k.eq_of_clear rfl⟩
  | .paren u, δ, k | .block u, δ, k | .binop u, δ, k | .cons u, δ, k => check? keys guess plan fuel u δ k
  | .typed (t := ty) _ u, δ, k => do
    let h ← ascription? ns ps fuel ty k
    let t ← check? keys guess plan fuel u δ k
    return ⟨h.down, t.down⟩
  | .app (a := d) (f := fn) (x := arg) f x, δ, k => do
    let key ← guess ⟨ls, Γ, arg.val, d⟩ δ <|>
      ((guess ⟨ls, Γ, fn.val, .arr d a⟩ δ).bind arrow?).map Prod.fst
    let h ← check? keys guess plan fuel f δ (arrow key k)
    let v ← check? keys guess plan fuel x δ key
    return ⟨key, h.down, v.down⟩
  | .lam (p := p) _ _ u, δ, k => do
    let (d, r) ← arrow? k
    if eq : k = arrow d r then
      let h ← binder? ns ps fuel p d
      let v ← check? keys guess plan fuel u (δ.push _ (some d)) r
      return ⟨d, r, eq, h.down, v.down⟩
    else none
  | .letIn (rhs := rhs) (a := d) _ x u, δ, k => do
    let key ← guess ⟨ls, Γ, rhs.val, d⟩ δ
    let h ← check? keys guess plan fuel x δ key
    let v ← check? keys guess plan fuel u (δ.push _ (some key)) k
    return ⟨key, h.down, v.down⟩
  | .ite c l r, δ, k => do
    let h ← check? keys guess plan fuel c δ boolean
    let x ← check? keys guess plan fuel l δ k
    let y ← check? keys guess plan fuel r δ k
    return ⟨h.down, x.down, y.down⟩
  | .pair (a := a) (b := b) l r, δ, k => do
    let .prod u v := k.val | none
    let x ← keyAt a u
    let y ← keyAt b v
    if eq : k = pair x y then
      let h ← check? keys guess plan fuel l δ x
      let j ← check? keys guess plan fuel r δ y
      return ⟨x, y, eq, h.down, j.down⟩
    else none
  | .tuple (a := a) (b := b) (xs := xs) l r, δ, k => do
    let some (u :: rest) := Elaboration.Shape.parts k.val | none
    let x ← keyAt a u
    let y ← keyAt b (TupleShape.tuple rest)
    if more : Elaboration.Shape.parts y.val = some rest ∧ rest.length = xs.length + 2 ∧
        k.val = TupleShape.tuple (x.val :: rest) then
      let h ← check? keys guess plan fuel l δ x
      let j ← check? keys guess plan fuel r δ y
      return ⟨x, y, ⟨rest, more⟩, h.down, j.down⟩
    else none
  | .nil, _, k => do
    let ⟨x, eq⟩ ← item? k
    return ⟨x, eq⟩
  | .list h t, δ, k => do
    let ⟨x, eq⟩ ← item? k
    let i ← check? keys guess plan fuel h δ x
    let j ← check? keys guess plan fuel t δ k
    return ⟨x, eq, i.down, j.down⟩

end Silmaril.Logic.Lem.Reconstruction.Shape
