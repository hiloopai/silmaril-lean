module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Claims

/-! # Replaying a closed comparison with a transported source carrier

The source operands can contain a transport along an extensional carrier
equality. Use their primitive interpretation law, so kernel reduction
only needs to identify the typed syntax and compute the native operands.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted.Literal
open Core Elaboration
open Numbers.Emitted (Closed Operands operands?)
open Standard.VerifiedTargets.Emitted (Subject Fields)

variable {w : World} {base : TypeModel} (b : Source.Inputs w base)

abbrev kind (byte : Bool) : Kind := if byte then .byte else .string

def atom : (byte : Bool) → (kind byte).carrier → Closed w.frag (kind byte).source
  | true, x => letI := Scalar.types base; (Scalar.litChar x).map b.kit.scalar.hom
  | false, xs => letI := Scalar.types base; (Scalar.litString xs).map b.kit.scalar.hom

theorem atom_eq (byte) (x : (kind byte).carrier) :
    (kind byte).view base (Source.eval b (atom b byte x)) = x := by
  let _ := Scalar.types base
  rw [Source.eval_eq]; cases byte
  · exact b.kit.scalar.eval Fin.elim0 (Scalar.litString x) (fun i => i.elim0)
  · exact b.kit.scalar.eval Fin.elim0 (Scalar.litChar x) (fun i => i.elim0)

def op (byte : Bool) : Closed w.frag (Basic.cmpTy (kind byte).source) :=
  HOL4.FromLem.Basic.Lowering.Comparator.candidate (kind byte).source w b.equality.val false true

def applied (byte : Bool) (x y : (kind byte).carrier) : Closed w.frag .bool :=
  .app (.app (op b byte) (atom b byte x)) (atom b byte y)

def form (neg byte : Bool) (x y : (kind byte).carrier) := Source.negated b neg (applied b byte x y)

/-- A proposal from the readback only. The kernel checks it against
both source literals, the selected operator and the qualified header. -/
def values? (isa neg byte : Bool) (xs : Fields) :
    Option ((kind byte).carrier × (kind byte).carrier) := do
  let t ← Standard.VerifiedTargets.Emitted.read (table isa) (xs.take 4) .bool xs
  let ⟨u,_⟩ ← peel? neg t
  let args ← operands? (kind byte).target u
  return (eval args.lhs,eval args.rhs)

variable {r I fs k} {d : DevelopmentWith r I fs} (s : Source.Inputs d.world base)
    (q : Shallow.NamedClaim d k) (xs : Fields) (neg byte : Bool) (x y : (kind byte).carrier)

/-- The syntax equation concerns the actual assertion in the selected world.
The resulting observation has the same contract as an ordinary paired row. -/
def verify? (e : Source.normal s q.claim.term = form s neg byte x y) :
    Option {o : Observation d s k xs // o.named = q ∧ eval o.term = true} := do
  let isa := r.target == .isabelle
  let some ⟨t,read⟩ := ((Subject.claim q).decode (table isa) xs).attach | none
  let some ⟨u,wrap⟩ := peel? neg t | none
  let some dst := operands? (kind byte).target u | none
  let some ⟨rel⟩ := same? dst.op (equal (kind byte)) | none
  let some ⟨method⟩ := Source.method? s (op s byte) | none
  let l : (kind byte).carrier := eval dst.lhs
  let h : (kind byte).carrier := eval dst.rhs
  if range : byteRange t.erase then
    if values : x = l ∧ y = h ∧ (show Bool from eval t) = true then
      let src : Operands (kind byte).source (applied s byte x y) := ⟨op s byte,atom s byte x,atom s byte y,rfl⟩
      let cmp : Compared s (Source.normal s q.claim.term) t :=
        ⟨kind byte,neg,_,_,e,wrap,src,dst,rel,
          (atom_eq s byte x).trans values.1,(atom_eq s byte y).trans values.2.1,method⟩
      return ⟨⟨q,t,read,range,.equality cmp⟩,rfl,values.2.2⟩
    else none
  else none

theorem sentence {e} (success : (verify? s q xs neg byte x y e).isSome) :
    q.claim.obligation.sentence.holds (Development.runtime d.world) := by
  obtain ⟨o,h,yes⟩ := (verify? s q xs neg byte x y e).get success
  rw [← h]
  exact o.sentence_iff.mp yes

end Silmaril.Logic.Lem.Library.Strings.Emitted.Literal
