module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Closed.Read
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Closed

/-! # Certify or refute finite image, union and product equations in a linked file -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
open Core Elaboration Literals Equations Enumeration
open Standard.VerifiedTargets.Emitted.Comparison (match?)
variable {w : World} {a : Ty 0} (h : Carriers w.types) {L : LogicLib w} {k : Codec w} {Q : Full w}
  (z v : Closed w .bool)

theorem big_members (u : Big L k Q) (xs : List (SetTerm w)) (ys : List Nat) (U : Unions h xs ys) :
    Members h (bigApp u z (box L k (.full Q) xs)) ys := Proofs.big_members h z u xs ys U

section
variable {s : SetTerm w} {xs : List Nat} (X : Contents h s xs)
include X

theorem map_members (u : Image L k Q) (f : Closed w unary) (F : Nat → Nat) (ok : value f = F) :
    Members h (mapApp u z v f s) (xs.map F) := Proofs.map_members h z v X u f F ok

theorem cross_members (u : Cross L k Q) (t : Closed w (set a)) (ys : List (Ground w a)) (Y : Members h t ys) :
    Members h (crossApp u z v s t) (outputs xs fun _ => ys) := Proofs.cross_members h z v X u t ys Y

variable {f : Closed w setFn} {F : Nat → List Nat} (Y : Fibers h f F)
include Y

theorem bind_members {u : Big L k Q} {m : Image L k Q} {arg : Term w.frag bindCtx .bool}
    (r : Bind L k Q u m arg) : Members h (bindApp r z v f s) (xs.flatMap F) :=
  Proofs.bind_members h z v X Y r

theorem sigma_members (u : Sigma L k Q) : Members h (sigmaApp u z v s f) (outputs xs F) :=
  Proofs.sigma_members h z v X Y u
end

abbrev ReadSet (a : Ty 0) := (s : Closed w (set a)) → Option (Listed h s)

def unionValues? (read : ReadSet h .nat) : (xs : List (SetTerm w)) → Option {ys : List Nat // Unions h xs ys}
  | [] => some ⟨[], by intro n; simp⟩
  | x :: xs => do
    let y ← read x
    let ys ← unionValues? read xs
    return ⟨List.append (α := Nat) y.val ys.val, by exact Proofs.unions_cons h y.property ys.property⟩

def equality? (on : w.rules.isSome) [DecidableEq (Ground w a)] (lhs rhs : ReadSet h a)
    (q : Closed w .bool) : Option (Result q) := do
  let .app (.app op x) y := q.erase | none
  let op ← op.check Fin.elim0 (Basic.cmpTy (set a))
  let x ← x.check Fin.elim0 (set a)
  let y ← y.check Fin.elim0 (set a)
  let ⟨same⟩ ← sameValue? q (lem_app% op [x,y])
  let ⟨law⟩ ← Recursion.Ranked.equality w on 6 op
  let s ← lhs x
  let t ← rhs y
  return answer (s.val ⊆ t.val ∧ t.val ⊆ s.val)
    (by rw [same]; exact (law _ _).trans (Members.equal h s.property t.property))

variable (L : LogicLib w) (k : Codec w) (Q : Full w)
  (on : w.rules.isSome) {base : TypeModel} {hd : w.types = Scalar.types base}
  (i : Adapter.Imports base w hd) (hints : List Nat) (S : ReadSet h .nat)

def big? : ReadSet h .nat := fun x => do
  let .app (.app _ z) t := x.erase | none
  let z ← z.check Fin.elim0 .bool
  let xs ← displayAt? Fin.elim0 (set .nat) t
  let u ← match? ["Set","bigunion"] (big L k Q)
  let ys ← unionValues? h S xs
  fit? h x (big_members h z u xs ys.val ys.property)

def image? : ReadSet h .nat := fun x => do
  let .app (.app (.app (.app _ z) v) f) y := x.erase | none
  let z ← z.check Fin.elim0 .bool
  let v ← v.check Fin.elim0 .bool
  let y ← y.check Fin.elim0 (set .nat)
  let u ← match? ["Set","map"] (image L k Q)
  let ys ← S y
  if let some t := f.check Fin.elim0 unary then
    let F ← function? on i hints t
    return ← fit? h x (map_members h z v ys.property u t F.val F.property)
  let f ← f.check Fin.elim0 setFn
  let m ← match? ["Set","bigunion"] (big L k Q)
  let r ← flattened? m u
  let F ← family? h L k on i hints f
  fit? h x (bind_members h z v ys.property F.property r.2)

def sigma? : ReadSet h (.prod .nat .nat) := fun x => do
  let .app (.app (.app (.app _ z) v) y) f := x.erase | none
  let z ← z.check Fin.elim0 .bool
  let v ← v.check Fin.elim0 .bool
  let y ← y.check Fin.elim0 (set .nat)
  let f ← f.check Fin.elim0 setFn
  let u ← match? ["Set","sigma"] (sigma L k Q)
  let ys ← S y
  let F ← family? h L k on i hints f
  fit? h x (sigma_members h z v ys.property F.property u)

def cross? (T : ReadSet h a) : ReadSet h (.prod .nat a) := fun x => do
  let .app (.app (.app (.app _ z) v) y) t := x.erase | none
  let z ← z.check Fin.elim0 .bool
  let v ← v.check Fin.elim0 .bool
  let y ← y.check Fin.elim0 (set .nat)
  let t ← t.check Fin.elim0 (set a)
  let u ← match? ["Set","cross"] (cross L k Q)
  let ys ← S y
  let ts ← T t
  fit? h x (cross_members h z v ys.property u t ts.val ts.property)

def check? (q : Closed w .bool) : Option (Result q) :=
  letI := w.types
  letI : DecidableEq (Ground w .nat) := Nat.decEq
  letI : DecidableEq (Ground w (.prod .nat .nat)) := inferInstanceAs (DecidableEq (Nat × Nat))
  letI : DecidableEq (Ground w (.prod .nat .bool)) := inferInstanceAs (DecidableEq (Nat × Bool))
  let number : Cases.Reader w .nat := number? on i hints
  let bool := Cases.flag? on
  let ns := displayOf? h L k k.naturals number
  let bs := displayOf? h L k .bool bool
  let nn := displayOf? h L k (.prod k.naturals k.naturals) (pair? L number number)
  let nb := displayOf? h L k (.prod k.naturals .bool) (pair? L number bool)
  equality? h on (fun x => big? h L k Q ns x <|> image? h L k Q on i hints ns x) ns q <|>
    equality? h on (fun x => sigma? h L k Q on i hints ns x <|> cross? h L k Q ns ns x) nn q <|>
    equality? h on (cross? h L k Q ns bs) nb q

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (part : Component p.rules r p.types) (g : Carriers b.world.types)

/-- Comparisons and arithmetic are verified against saved values. The
sign is for the entire named sentence. Exhausted search returns none. -/
def decide? (hints : List Nat) (key : Key) : Option (Signed b key) := do
  let some Q := ["map", "bigunion", "sigma", "cross"].findSome? (fun name => full? b.world ["Set",name]) | none
  let on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  decideWith? b (check? g (logic p b) (codec p b part) Q on (scalars p b part) hints) key

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension
