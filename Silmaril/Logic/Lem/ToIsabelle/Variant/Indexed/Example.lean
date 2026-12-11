module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Thms
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A literal two-file client at two mutually recursive instances

The product edge increments the width and changes the type argument.
The list edge returns to the original ground instance.
-/

namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Example

open Shallow Core Datatype.Indexed
set_option maxRecDepth 30000

private def z {k : Nat} (e : k = 1) : Fin k := ⟨0, e ▸ Nat.zero_lt_one⟩

private def one {k} (e : k = 1) (a : Fin k → Type) (v : a (z e)) (j : Fin k) : a j := by
  subst k; exact consArg v (fun j => j.elim0) j

@[simp] private theorem at_one {k} (e : k = 1) (a : Fin k → Type) (v : a (z e)) :
    one e a v (z e) = v := by subst k; rfl

section
variable {D : TypeModel} {S : Schema} (h : S.labels.Realizes D)
  (i j : S.header.Index) (a : S.group.Tag i) (b : S.group.Tag j)
  (q : Instance (S.heads i)) (r : Instance (S.heads j))
  (u : (S.group.layout i a).arity = 1) (v : (S.group.layout j b).arity = 1)
  (e : Val q.2 (S.labels.args i q.1 a (z u)) = (Bool × Carrier D (S.heads j) r))
  (f : Val r.2 (S.labels.args j r.1 b (z v)) = (Bool × Bool))

private def readback (y : Carrier D (S.heads i) q) : Bool :=
  let child := (cast e (h.select i q a y (z u))).2
  let guard := if h.test i q a y then (if h.test j r b child then true else false) else false
  if guard then (cast f (h.select j r b child (z v))).2 else false

private def build (x : Bool) : Carrier D (S.heads i) q :=
  let t := h.make j r b (one v _ (cast f.symm (true, x)))
  h.make i q a (one u _ (cast e.symm (false, t)))

private theorem read_build (x : Bool) :
    readback h i j a b q r u v e f (build h i j a b q r u v e f x) = x := by
  simp [readback, build]

variable (root : Instance (S.heads i)) (back : S.group.Tag j) (leaf : S.group.Tag i)
  (w : (S.group.layout j back).arity = 1) (y : (S.group.layout i leaf).arity = 1)
  (k : Val r.2 (S.labels.args j r.1 back (z w)) = List (Carrier D (S.heads i) root))
  (l : Val root.2 (S.labels.args i root.1 leaf (z y)) = Bool)

private def backTree : Carrier D (S.heads i) q :=
  let tip := h.make i root leaf (one y _ (cast l.symm true))
  let t := h.make j r back (one w _ (cast k.symm [tip]))
  h.make i q a (one u _ (cast e.symm (true, t)))

private theorem read_miss (ne : back ≠ b) :
    readback h i j a b q r u v e f (backTree h i j a q r u e root back leaf w y k l) = false := by
  simp [readback, backTree, ne]

end

@[expose] public section

def src := lem_files% ["vine.lem" =>
"type vine ''w 'a = Leaf of 'a | Rise of ('a * knot (''w + 1) (bool * 'a))
and knot ''n 'b = Load of 'b | Back of list (vine 2 bool)
",
"client.lem" =>
"open import Vine
val bud : bool -> vine 2 bool
let bud x = Rise (false, Load (true, x))
val read : vine 2 bool -> bool
let read t = match t with | Rise (_, (Load (_, x) : knot 3 (bool * bool))) -> x | _ -> false end
assert hit : read (bud true)
val fallen : vine 2 bool
let fallen = Rise (true, Back [Leaf true])
assert miss : read fallen
"]

theorem accepted : (Standard.linkFiles .isabelle src.val).toOption.isSome := by lem_rfl
def d := src.standard .isabelle accepted
theorem linked : Standard.linkSources .isabelle _ = .ok d := src.standard_ok accepted

def hit := namedClaim d.development ["Client", "hit"] (by lem_rfl)
def miss := namedClaim d.development ["Client", "miss"] (by lem_rfl)
abbrev P := d.prepared.groups
def g := P.indexed[0]'(by decide +kernel)
private theorem law : g.schema.labels.Realizes P.types := P.realizesIndexed _ (List.getElem_mem _)

attribute [local irreducible] g d
abbrev vine : g.schema.header.Index := ⟨0, by decide +kernel⟩
abbrev knot : g.schema.header.Index := ⟨1, by decide +kernel⟩
private abbrev rise : g.schema.group.Tag vine := ⟨1, by decide +kernel⟩
private abbrev load : g.schema.group.Tag knot := ⟨0, by decide +kernel⟩

/-- Retain the indexing functions from the parsed type. Their extensional
values alone need not give kernel conversion of the linked program. -/
private def namedParams {n} (D : TypeModel) (p : TypeCtor) (δ : TyEnv n) : Ty n → Option (Instance p)
  | .named h ws as => if eq : h = p then some (eq ▸ ((ws, fun i => @Ty.denote _ D δ (as i)) : Instance h)) else none
  | _ => none

def root (w : Elaboration.World) : Option (Ty 0) := do
  let ⟨⟨0, .arr r _⟩, _⟩ ← w.lookup ["Client", "read"] | none
  return r

private def outer : Instance (g.schema.heads vine) :=
  ((root d.development.world).bind (namedParams P.types (g.schema.heads vine) Fin.elim0)).get (by lem_rfl)
private def sndTy {n} : Ty n → Ty n | .prod _ b => b | t => t
private def inner : Instance (g.schema.heads knot) :=
  (namedParams P.types (g.schema.heads knot) outer.2
    (sndTy (g.schema.labels.args vine outer.1 rise (z (by lem_rfl))))).get (by lem_rfl)
attribute [local irreducible] inner outer

theorem hit_holds : hit.Holds := by
  refine Eq.trans ?_ (@read_build P.types g.schema law vine knot rise load outer inner ?_ ?_ ?_ ?_ true)
  all_goals lem_rfl

private abbrev leaf : g.schema.group.Tag vine := ⟨0, by decide +kernel⟩
private abbrev back : g.schema.group.Tag knot := ⟨1, by decide +kernel⟩

private def element {n} : Ty n → Ty n | .list a => a | t => t
private def reset : Instance (g.schema.heads vine) :=
  (namedParams P.types (g.schema.heads vine) inner.2
    (element (g.schema.labels.args knot inner.1 back (z (by lem_rfl))))).get (by lem_rfl)

attribute [local irreducible] reset

theorem miss_false : miss.claim.run = false := by
  refine Eq.trans ?_ (@read_miss P.types g.schema law vine knot rise load outer inner ?_ ?_ ?_ ?_
    reset back leaf ?_ ?_ ?_ ?_ (by decide +kernel))
  all_goals lem_rfl

def fields (i : g.schema.header.Index) (n : Nat) (a : Ty 0) :=
  List.ofFn fun c : g.schema.group.Tag i => ((g.schema.group.body i).constructorName c,
    List.ofFn fun j => (g.schema.labels.args i (fun _ => n) c j).subst (fun _ => a))

def vine2 : Ty 0 := .named ⟨["Vine"], "vine", 1, 1⟩ (fun _ => 2) (fun _ => .bool)
def knot3 : Ty 0 := .named ⟨["Vine"], "knot", 1, 1⟩ (fun _ => 3) (fun _ => .prod .bool .bool)

/-- Every constructor field reachable from either ground type.
In particular, this pair of instances is closed under all child edges. -/
theorem ground :
    fields vine 2 .bool = [(some "Leaf", [.bool]), (some "Rise", [.prod .bool knot3])] ∧
    fields knot 3 (.prod .bool .bool) = [(some "Load", [.prod .bool .bool]), (some "Back", [.list vine2])] := by
  decide +kernel

theorem exports : Exported d.development.world g.schema :=
  ((exports? d g.schema).get (by lem_rfl)).down

abbrev world := d.development.world
def arg : Ty 0 := (root world).get (by lem_rfl)
theorem argument_eq : arg = vine2 := by decide +kernel

def bud := (value? d.development ["Client", "bud"] ⟨0, .arr .bool arg⟩).get (by lem_rfl)
def read := (value? d.development ["Client", "read"] ⟨0, .arr arg .bool⟩).get (by lem_rfl)

abbrev Γ : Ctx 0 1 := fun _ => .bool
def lhs : Term world.frag Γ .bool :=
  .app (.global ⟨_, read.symbol, Fin.elim0⟩) (.app (.global ⟨_, bud.symbol, Fin.elim0⟩) (.var 0))

private theorem source_result (δ : TyEnv 0) (ρ : @Env _ _ world.types δ Γ) :
    letI := world.types
    lhs.eval world.runtime δ ρ = ρ 0 := by
  refine Eq.trans ?_ (@read_build P.types g.schema law vine knot rise load outer inner ?_ ?_ ?_ ?_ (ρ 0))
  all_goals lem_rfl

/-- An open deep equation for the actual linked read and bud symbols. -/
theorem equation : family.holds (Development.runtime world) (comparison lhs (.var 0)) :=
  (comparison_iff _ _ _).mpr source_result

theorem judgments (q : Judgment g.schema.labels.fragment) :
    (q.map (link d exports.layout)).holds (expand (Development.runtime world)) ↔ q.holds (target exports.layout) :=
  judgment_iff d exports.layout q

private theorem claim_iff (p : Elaboration.Claim world) :
    (translate (Development.assertion p)).holds (expand (Development.runtime world)) ↔ p.run = true := by
  rw [satisfaction, restrict_expand]; exact Development.assertion_iff _ _

/-- Preserve the positive assertion and refute the second, deliberately
false assertion in the final Isabelle model. -/
theorem assertions :
    (translate (Development.assertion hit.claim)).holds (expand (Development.runtime world)) ∧
    ¬(translate (Development.assertion miss.claim)).holds (expand (Development.runtime world)) := by
  rw [claim_iff, claim_iff, miss_false]; exact ⟨hit_holds, Bool.false_ne_true⟩

end
end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Example
