module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Model
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Source

/-! # Comparing a stable assignment with regular branching -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed
open Core
variable {H : Header} {G : Group H}

def forget (L : Labels G indexed) : Labels G := ⟨fun i c j => (L.slot i c j).1⟩

/-- Only external values and assignments are compared. The recursive
carrier equivalence is a result. -/
inductive Match (V : H.Atom → Type) (q : H.Index → At H) : (s : Field H) → Context s → Type 1
  | atom (a : H.Atom) {u : HOL.Pointed} (e : V a ≃ u.carrier) : Match V q (.atom a) u
  | member (i : H.Index) : Match V q (.member i) (q i)
  | prod {s t u v} (x : Match V q s u) (y : Match V q t v) : Match V q (.prod s t) (u, v)
  | list {s u} (x : Match V q s u) : Match V q (.list s) u

abbrev Stable (V : H.Atom → Type) (q : H.Index → At H) (E : Contexts G) :=
  ∀ i c j, Match V q (G.field i c j) (E i c j (q i))

variable {V : H.Atom → Type} {q : H.Index → At H} {E : Contexts G} {L : Labels G indexed} (h : Stable V q E)

def encode : {s : Field H} → {a : Code s} → Branching.Tree (forget L) V a →
    {u : Context s} → Match V q s u → Tree L E a u
  | _, _, .atom d x, _, .atom _ e => .atom d (e x)
  | _, _, .node i c xs, _, .member _ => .node i c fun j => encode (xs j) (h i c j)
  | _, _, .pair x y, _, .prod l r => .pair (encode x l) (encode y r)
  | _, _, .many n xs, _, .list x => .many n fun j => encode (xs j) x
  | _, _, .power d xs, _, .prod (.atom _ e) r => .power d fun j => encode (xs (e.symm j)) r
termination_by structural _ _ x => x

def decode : {s : Field H} → {a : Code s} → {u : Context s} → Tree L E a u →
    Match V q s u → Branching.Tree (forget L) V a
  | _, _, _, .atom d x, .atom _ e => .atom d (e.symm x)
  | _, _, _, .node i c xs, .member _ => .node i c fun j => decode (xs j) (h i c j)
  | _, _, _, .pair x y, .prod l r => .pair (decode x l) (decode y r)
  | _, _, _, .many n xs, .list x => .many n fun j => decode (xs j) x
  | _, _, _, .power d xs, .prod (.atom _ e) r => .power d fun j => decode (xs (e j)) r
termination_by structural _ _ _ x => x

/-- Regular edges give a concrete stable assignment at every instance. -/
def identity : (s : Field H) → Route s
  | .atom _ => ()
  | .member i => .child i NumExpr.var (fun j => ⟨.param j, trivial⟩)
  | .prod a b => (identity a, identity b)
  | .list a => identity a

def lift (K : Labels G) : Labels G indexed := ⟨fun i c j => ((K.slot i c j), identity _)⟩

theorem type_identity (ν : Sizes H.lengths) {s : Field H} (a : Code s) :
    type ν a (identity s) = a.type ν := by
  induction a <;> simp_all only [identity, type, symbolic, Code.type, Numeric.Ty.erase]
  all_goals rfl

def branches (x : Branches H) : Branches H indexed :=
  ⟨x.body, fun c j => (x.slot c j, identity _)⟩

theorem body {ns p w} {x : Branches H} (h : BodyOf ns p w x) : BodyOf ns p w (branches x) := by
  cases h with | @variant ok xs fs eq =>
    apply BodyOf.variant (C := indexed) ok (fs := fun c j => ⟨_, (fs c j).2, identity _⟩)
    exact fun c j => (eq c j).imp fun _ e => ⟨e.1, fun ν => (type_identity ν _).trans (e.2 ν)⟩

/-- The same lexical formation proofs and source declaration work
at all assignments without rerunning either classifier. -/
def batch {path env ds} (b : Batch path env ds) : Batch path env ds indexed :=
  ⟨b.scope, b.declared, fun i => branches (b.branches i), fun i => body (b.bodies i), b.checked, b.fresh⟩

variable (I J : TypeModel) (old : Agrees H.old I J) (v : At H)

def fixed : (s : Field H) → Match (H.values I v.1 v.2) (fun _ => v) s (context J v s (identity s))
  | .atom a => .atom a (Equiv.cast (congrArg HOL.Pointed.carrier (a.val.denote_eq old v.1 v.2 a.property)))
  | .member i => .member i
  | .prod a b => .prod (fixed a) (fixed b)
  | .list a => .list (fixed a)

def stable (K : Labels G) : Stable (H.values I v.1 v.2) (fun _ => v) (contexts (lift K) J) :=
  fun i c j => fixed I J old v (G.field i c j)

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed
