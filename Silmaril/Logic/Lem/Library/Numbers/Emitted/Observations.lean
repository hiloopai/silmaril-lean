module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Branches
public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Square.Thms
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Branches

/-! # Relate the operands of interpreted claims from the two numerical modules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic

open Core Standard.VerifiedTargets.Emitted

theorem equal_eq (k : Kind) :
    eval (equal k) = fun (x y : k.carrier) => decide (x = y) := by
  rcases k with ⟨_|_|_|_|_⟩ | _ <;> rfl

variable {t ss} (d : Standard.Linked t ss) {key} (q : Shallow.NamedClaim d.development key)

/-- Equality at the actual source instance, with both values transported by
an equivalence of operand types. No test on the result of the proposition. -/
structure Matched (u : Closed F .bool) where
  kind : Kind
  alternate : Bool
  path : Path d (Directives.Linker.beta q.claim.term) u
  source : Source.EqualAt d path.source (kind.source alternate)
  native : Operands kind.ty path.target
  relation : native.op = equal kind
  left : kind.view alternate d.prepared.types (Source.eval d source.args.lhs) = eval native.lhs
  right : kind.view alternate d.prepared.types (Source.eval d source.args.rhs) = eval native.rhs

/-- The ordinary HOL4 powers reach a non-executable structural equality.
Select by the operand type and application shape, independent of the claim
label. Require the actual branching body for such applications. -/
def operand? {a} (u : Closed d.development.world.frag a) : Option (Square.Result d u) :=
  let power := match u with
    | .app (a := .nat) (.app (a := b) _ _) _ => b == a
    | _ => false
  if t == .hol && power && (a == FixedTypes.int32 || a == FixedTypes.int64) then Square.observe? d u
  else some ⟨Source.eval d u,rfl⟩

def matchAt? {u} (p : Path d (Directives.Linker.beta q.claim.term) u) (k : Kind) (alt : Bool) : Option (Matched d q u) := do
  let a ← operands? k.ty p.target
  let e ← same? a.op (equal k)
  let b ← Source.equalAt? d p.source (k.source alt)
  let v ← operand? d b.args.lhs
  let w ← operand? d b.args.rhs
  let l : k.carrier := k.view alt d.prepared.types v.val
  let r : k.carrier := k.view alt d.prepared.types w.val
  let x : k.carrier := eval a.lhs
  let y : k.carrier := eval a.rhs
  if h : l = x ∧ r = y then
    return ⟨k, alt, p, b, a, e.down, (congrArg _ v.property).trans h.1, (congrArg _ w.property).trans h.2⟩
  else none

def match? (u : Closed F .bool) : Option (Matched d q u) :=
  let p := path d (Directives.Linker.beta q.claim.term) u 2
  kinds.findSome? fun k => [false,true].findSome? (matchAt? d q p k)

variable {d q u}

theorem operands_eq {k : Kind} (a : Operands k.ty u) (h : a.op = equal k) :
    eval u = true ↔ eval a.lhs = eval a.rhs := by
  have e := congrArg (@eval .bool) a.form
  change eval u = eval a.op (eval a.lhs) (eval a.rhs) at e
  rw [h, equal_eq] at e
  exact (iff_of_eq (congrArg (· = true) e)).trans (@decide_eq_true_iff _ ((inferInstance : DecidableEq k.carrier) _ _))

theorem Steps.values {v s n} (p : Steps d v u s n) : run d v = run d s ∧ eval u = eval n :=
  Proofs.values p

theorem Path.source_eq (p : Path d (Directives.Linker.beta q.claim.term) u) :
    q.claim.run = run d p.source :=
  letI := d.development.world.types
  (Directives.Linker.eval_beta d.development.world.runtime Fin.elim0 (fun i => i.elim0) q.claim.term).symm.trans
    p.steps.values.1

theorem Matched.iff (p : Matched d q u) : eval u = true ↔ q.Holds := by
  change eval u = true ↔ q.claim.run = true
  rw [p.path.steps.values.2, p.path.source_eq, operands_eq p.native p.relation, ← p.left, ← p.right]
  exact (p.kind.view p.alternate d.prepared.types).injective.eq_iff.trans p.source.iff.symm

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic
