module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Read
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Closed

/-! # Check the actual projected comparison fields and both filtered sets -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split
open Core Elaboration Literals Equations Enumeration Comprehension
open Standard.VerifiedTargets.Emitted.Comparison (match?)
open Cases (Reader)
variable {w : World} {a : Ty 0} (on : w.rules.isSome) {base : TypeModel}
  {hd : w.types = Scalar.types base} (i : Adapter.Imports base w hd) (l : Less w) (g : Greater l)

def applied? : Reader w (Basic.cmpTy point) := fun op => do
  let .app (.app _ A) B := op.erase | none
  let A ← A.check Fin.elim0 (ord element)
  let B ← B.check Fin.elim0 (ord element)
  [false,true].findSome? fun gt => do
    let ⟨eq⟩ ← sameValue? op (method l g gt A B)
    let ⟨a,ha⟩ ← Iteration.scalar? on i (Scalar.External.comparison .natural .lt).term (strict A false)
    let ⟨b,hb⟩ ← Iteration.scalar? on i (Scalar.External.comparison .natural .le).term (weak A)
    let ⟨c,hc⟩ ← Iteration.scalar? on i (Scalar.External.comparison .natural .lt).term (strict B false)
    return ⟨ordered gt a b c, eq.trans (by erw [Proofs.method_value on, ha, hb, hc])⟩

def field? : Reader w (Basic.cmpTy point) := fun x => do
  let y := Recursion.Ranked.field w on x
  return (← applied? on i l g y.val).before y.property.symm

variable {L : LogicLib w} {k : Codec w} {Q : Full w} {F : Filter L k Q}

/-- Read both projected fields independently. A different but recognized method
can change the answer. Unknown methods or equality tests give no result. -/
def formula? (h : Carriers w.types) (u : Checked F) [DecidableEq (Ground w a)]
    (cmp : Reader w (Basic.cmpTy a)) (read : Reader w a) (sets : ReadSet h a)
    (q : Closed w .bool) : Option (Result q) := do
  let .app (.app op (.app (.app (.app (.app _ z) D) p) s)) (.app (.app _ y) v) := q.erase | none
  let op ← op.check Fin.elim0 (Basic.cmpTy ((set a).prod (set a)))
  let z ← z.check Fin.elim0 .bool
  let D ← D.check Fin.elim0 (ord a)
  let p ← p.check Fin.elim0 a
  let s ← s.check Fin.elim0 (set a)
  let y ← y.check Fin.elim0 (set a)
  let v ← v.check Fin.elim0 (set a)
  let ⟨eq⟩ ← sameValue? q (lem_app% op [call u z D p s, pair y v])
  let ⟨law⟩ ← Recursion.Ranked.equality w on 6 op
  let lt ← cmp (strict D false)
  let gt ← cmp (strict D true)
  let pivot ← read p
  let xs ← sets s
  let ys ← sets y
  let vs ← sets v
  let left := xs.val.filter (gt.val pivot.val)
  let right := xs.val.filter (lt.val pivot.val)
  return answer ((left ⊆ ys.val ∧ ys.val ⊆ left) ∧ (right ⊆ vs.val ∧ vs.val ⊆ right)) (by
    rw [eq]
    exact (law _ _).trans (Proofs.result on h z D p s u y v _ _ _ xs.property ys.property vs.property
      _ _ _ lt.property gt.property pivot.property))

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (part : Component p.rules r p.types) (h : Carriers b.world.types)

/-- Certify or refute a closed split of natural pairs. Hints identify
numeral payloads. Every literal and projected operation must match. -/
def decide? (hints : List Nat) (key : Key) : Option (Signed b key) := do
  let _ := b.world.types
  let L := logic p b
  let k := codec p b part
  let some Q := full? b.world ["Set","filter"] | none
  let some F := match? ["Set","filter"] (filtering L k Q) | none
  let some u := match? ["Set","split"] (split F) | none
  let some ⟨l,gt⟩ := methods? b.world | none
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  have hd := b.files.extension.types_eq.trans p.scalars.eq_types.symm
  let _ : DecidableEq (Ground b.world point) :=
    (congrArg (fun D => DecidableEq (@Val 0 D Fin.elim0 point)) hd).mpr
      (inferInstanceAs (DecidableEq (Nat × Nat)))
  let i := scalars p b part
  let n : Reader b.world element := Iteration.numeral? on i hints .natural
  let read := pair? L n n
  let sets := displayOf? h L k (.prod (.full Q) (.full Q)) read
  decideWith? b (formula? on h u (field? on i l gt) read sets) key

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split
