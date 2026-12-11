module

public import Silmaril.Logic.Lem.Indreln.Source.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Expression.Scope

/-! # Consecutive positive declarations with cross-declaration witness children -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Chain

open Core Generation

variable {F : Fragment} {n m : Nat} {σ : Signature n m} {T : TypeModel}
  (B : Block F σ) (level : Fin m → Nat)

/-- Characterize a family by least closure at one level at a time. -/
def Layered {δ : TyEnv n} (C : Nat → Relations T σ δ → Prop) (X : Relations T σ δ) : Prop :=
  ∀ i xs, xs ∈ X i ↔ ∀ Y : Relations T σ δ,
    (∀ j, level j < level i → Y j = X j) → C (level i) Y → xs ∈ Y i

/-- Mutual recursion is local to a level. A child may also belong to
any earlier level. This condition does not imply terminating search. -/
def Ordered : Prop :=
  ∀ r ∈ B.rules, ∀ a ∈ calls r.premise, level a.rel ≤ level r.head.rel

/-- Interpret one original group at a time. Quantify over all closed
interpretations of that group, fixing only the preceding groups. -/
def Sequential (M : Model F) (δ : TyEnv n) (X : Relations T σ δ) : Prop :=
  ∀ i xs, xs ∈ X i ↔ ∀ Y : Relations T σ δ,
    (∀ j, level j < level i → Y j = X j) →
    (∀ r ∈ B.rules, level r.head.rel = level i → r.closed M δ Y) → xs ∈ Y i

/-- Indices and spans belong to the original input. Only consecutive,
unrestricted declarations requesting witnesses and checkers are batched. -/
def members (d : Surface.Decl) : List Surface.Relation :=
  match d.val with
  | .relations _ rs _ => rs
  | _ => []

def rules (d : Surface.Decl) : List Surface.Rule :=
  match d.val with
  | .relations _ _ rs => rs
  | _ => []

def layer (ds : List Surface.Decl) (x : String) : Nat :=
  ds.findIdx fun d => (members d).any (fun r => r.name.val == x)

def available (ds : List Surface.Decl) (i : Fin ds.length) : Prop :=
  match (ds.get i).val with
  | .relations .all rs cs =>
    rs.length > 0 ∧
    (∀ r ∈ rs, layer ds r.name.val = i.val ∧ r.witness.isSome ∧ r.check.isSome ∧ r.functions.length = 0) ∧
    ∀ c ∈ cs, c.relation.val ∈ rs.map (·.name.val)
  | _ => False

instance (ds) (i) : Decidable (available ds i) := by
  unfold available; split <;> infer_instance

def later (ds : List Surface.Decl) (x : String) : List String :=
  (List.ofFn (memberNames (ds.flatMap members))).filter fun y => layer ds x < layer ds y

def generated (ds : List Surface.Decl) : List String :=
  ((ds.flatMap members).filterMap fun r => r.check.map (·.val)) ++
  (ds.flatMap rules).map (fun c => c.name.val ++ "_witness")

structure Run (f : Surface.File) where
  before : List Surface.Decl
  groups : List Surface.Decl
  after : List Surface.Decl
  original : f.decls = before ++ groups ++ after
  nonempty : groups ≠ []
  active : ∀ i, available groups i
  backwards : ∀ r ∈ groups.flatMap rules, Ordinary (later groups r.relation.val) r.premise.val
  independent : ∀ r ∈ groups.flatMap rules, ∀ x ∈ r.premise :: r.args, Ordinary (generated groups) x.val

/-- Check an interval of declarations in the parsed file without editing any
header, binder or expression. Names of generated values cannot be used within
the interval. No declaration is moved past an intervening definition. -/
def check (f : Surface.File) (start count : Nat) : Elaboration.Check (Run f) := do
  let before := f.decls.take start
  let ds := (f.decls.drop start).take count
  let after := (f.decls.drop start).drop count
  if ne : ds ≠ [] then
    let span := (ds.head ne).span
    unless ds.length == count do Elaboration.reject span "incomplete relation interval"
    if ha : ∀ i, available ds i then
      let cs := ds.flatMap rules
      let hs ← Elaboration.gather fun i : Fin cs.length =>
        let r := cs.get i
        ordinary (later ds r.relation.val) 256 r.premise
      let aux := generated ds
      let ok ← Elaboration.gather fun i : Fin cs.length =>
        let r := cs.get i
        let xs := r.premise :: r.args
        Elaboration.gather fun j : Fin xs.length => ordinary aux 256 (xs.get j)
      return ⟨before, ds, after, by
          simp only [before, ds, after, List.append_assoc, List.take_append_drop], ne, ha,
        fun _ h => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h; exact (hs i).down,
        fun _ h _ he => by
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
          obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
          exact (ok i j).down⟩
    else Elaboration.reject span "expected consecutive unrestricted checker groups with local heads and no modes"
  else Elaboration.reject default "empty relation interval"

namespace Run

variable {f : Surface.File} (c : Run f)

abbrev relations := c.groups.flatMap members
abbrev clauses := c.groups.flatMap rules
abbrev rank (i : Fin c.relations.length) := layer c.groups (memberNames c.relations i)

def declaration : Surface.Decl :=
  let span := {(c.groups.head c.nonempty).span with stop := (c.groups.getLast c.nonempty).span.stop}
  ⟨span, .relations .all c.relations c.clauses⟩

def file : Surface.File := {f with decls := c.before ++ c.declaration :: c.after}

end Run
end Silmaril.Logic.Lem.Indreln.Source.Chain
