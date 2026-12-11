module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Read
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed

/-! # Certify or refute the closed Set and Set_extra iteration assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
open Core Elaboration Literals Equations Enumeration Comprehension
open Cases (Reader)
open Standard.VerifiedTargets.Emitted.Comparison (match?)
open CrossTarget.Scheduled (SpecPolicy)

variable {w : World} {a : Ty 0} (h : Carriers w.types)
  {L : LogicLib w} {k : Codec w} {Q : Full w} (m : Image L k Q)

theorem grow_spec {α} [DecidableEq α] (f : α → α) (n : Nat) (xs : List α) :
    Sets.Iteration.bounded (f '' ·) n {x | x ∈ xs} = {x | x ∈ grow f n xs} :=
  Proofs.grow_spec f n xs

section
variable [DecidableEq (Ground w a)] (d : Closed w .bool)
  {x : Closed w (set a)} {xs : List (Ground w a)} (X : Members h x xs)
  {f : Closed w ((set a).arr (set a))} {F : Ground w a → Ground w a} (law : Maps h f F)
include X law

theorem run_spec (c : Checked .bounded h) (b : Closed w .nat) (n : Nat) (ok : value b = n) :
    Members h (run c d b f x) (grow F n xs) :=
  Proofs.run_spec h d X law c b n ok

theorem saturate_spec (c : Checked .unbounded h) (n : Nat)
    (ok : (grow F n xs).map F ⊆ grow F n xs) :
    Members h (saturate c d f x) (grow F n xs) :=
  Proofs.saturate_spec h d X law c n ok

end

def transformer? (read : Reader w (a.arr a)) (f : Closed w ((set a).arr (set a))) :
    Option {F : Ground w a → Ground w a // Maps h f F} := do
  let .app (.app (.app _ z) v) g := f.erase | none
  let z ← z.check Fin.elim0 .bool
  let v ← v.check Fin.elim0 .bool
  let g ← g.check Fin.elim0 (a.arr a)
  let ⟨eq⟩ ← sameValue? f (mapped m z v g)
  let F ← read g
  return ⟨F.val, (congrArg (Sets.Iteration.decoded h (atType w a)) eq).trans
    (by exact Proofs.map_law h z m v g F.property)⟩

variable [DecidableEq (Ground w a)] (read : Reader w (a.arr a)) (sets : ReadSet h a)

def bounded? (c : Checked .bounded h) (fuel : Reader w .nat) : ReadSet h a := fun t => do
  let .app (.app (.app (.app _ d) b) f) x := t.erase | none
  let d ← d.check Fin.elim0 .bool
  let b ← b.check Fin.elim0 .nat
  let f ← f.check Fin.elim0 ((set a).arr (set a))
  let x ← x.check Fin.elim0 (set a)
  let F ← transformer? h m read f
  let n ← fuel b
  let s ← sets x
  have ok : Members h (run c d b f x) (grow F.val n.val s.val) :=
    run_spec h d s.property F.property c b n.val n.property
  fit? h t ok

/-- The search limit is a trace witness, never a replacement for
the original unbounded operation. Failure to stabilize gives no result. -/
def unbounded? (c : Checked .unbounded h) (steps : Nat) : ReadSet h a := fun t => do
  let .app (.app (.app _ d) f) x := t.erase | none
  let d ← d.check Fin.elim0 .bool
  let f ← f.check Fin.elim0 ((set a).arr (set a))
  let x ← x.check Fin.elim0 (set a)
  let F ← transformer? h m read f
  let s ← sets x
  let ys := grow F.val steps s.val
  if hit : ys.map F.val ⊆ ys then
    have ok : Members h (saturate c d f x) ys := saturate_spec h d s.property F.property c steps hit
    fit? h t ok
  else none

def subset? {D} (g : Carriers D) (ok : Realized .subset g.subset w.frame)
    (rhs : ReadSet h a) (q : Closed w .bool) : Option (Result q) := do
  let .app (.app (.app _ d) x) y := q.erase | none
  let d ← d.check Fin.elim0 .bool
  let x ← x.check Fin.elim0 (set a)
  let y ← y.check Fin.elim0 (set a)
  let s ← symbol? w .subset
  let i ← match? ["Set","subset"] (subsetBody s)
  let ⟨eq⟩ ← sameValue? q (incl i d x y)
  let l ← sets x
  let r ← rhs y
  return answer (l.val ⊆ r.val) (by rw [eq]; exact Proofs.subset_iff h d l.property g i ok r.property)

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (part : Component p.rules r p.types) (gov : SpecPolicy p r)
  (g : Carriers b.world.types)

def images? (hints : List Nat) (steps : Nat) (q : Closed b.world .bool) : Option (Result q) := do
  let _ := b.world.types
  let L := logic p b
  let k := codec p b part
  let Q ← full? b.world ["Set","map"]
  let m ← match? ["Set","map"] (image L k Q)
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let i := scalars p b part
  have hd := b.files.extension.types_eq.trans p.scalars.eq_types.symm
  let _ : DecidableEq (Ground b.world .nat) := Nat.decEq
  let _ : DecidableEq (Ground b.world Scalar.int) :=
    (congrArg (fun D => DecidableEq (@Val 0 D Fin.elim0 Scalar.int)) hd).mpr Int.decEq
  let _ : DecidableEq (Ground b.world Scalar.natural) :=
    (congrArg (fun D => DecidableEq (@Val 0 D Fin.elim0 Scalar.natural)) hd).mpr Nat.decEq
  let fuel : Reader b.world .nat := number? on i hints
  let run? (a : Ty 0) [DecidableEq (Ground b.world a)] (xs : ReadSet g a)
      (fn : Reader b.world (a.arr a)) : ReadSet g a := fun t => do
    match t.erase with
    | .app (.app (.app (.app _ _) _) _) _ =>
      bounded? g m fn xs (← check? b imports g .bounded) fuel t
    | .app (.app (.app _ _) _) _ =>
      unbounded? g m fn xs (← check? b imports g .unbounded) steps t
    | _ => none
  let ns := displayOf? g L k k.naturals fuel
  let zs := displayOf? g L k (.full Q) (integer? on i hints)
  let pos : ReadSet g Scalar.natural := displayOf? g L k (.full Q) (numeral? on i hints .natural)
  let nf := natural? on i hints (remainder? p b gov)
  equality? g on (run? .nat ns nf) ns q <|>
    equality? g on (run? Scalar.int zs (negate? on i)) zs q <|>
    if has : b.files.jobs.any (installs .subset) then
      subset? g pos p.carriers (Laws.subset_import b imports has) (run? Scalar.natural pos (plus? on i hints)) q
    else none

def decide? (hints : List Nat) (steps : Nat) (key : Key) : Option (Signed b key) :=
  decideWith? b (images? b imports part gov g hints steps) key

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
