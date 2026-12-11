module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Agreement
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Displays
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas

/-! # Named finite size, permutation and ordered conversion certificates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
open Core Elaboration Literals Equations
variable {w : World} (L : LogicLib w) (k : Codec w) (h : Carriers w.types)

theorem display_spec (xs : Items w) :
    Sets.Enumerates (h.elts nums Var (value (display L k xs))) (numbers xs).dedup :=
  Proofs.display_spec L k h xs

theorem literal_eq (xs : Items w) : value (literal L xs) = numbers xs := Proofs.literal_eq L xs

/-- The selected order and list contents both matter. -/
theorem ordered_eq (f : Conversion h) (z : Closed w .bool) (D : Closed w (ord .nat))
    (method : (value D).2.2.1 = natLe) (xs ys : Items w)
    (perm : (numbers ys).Perm (numbers xs).dedup) (sorted : (numbers ys).Pairwise (· ≤ ·)) :
    value (orderedList f.val z D (display L k xs)) = value (literal L ys) :=
  Proofs.ordered_eq L k h f z D method xs ys perm sorted

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
  (imports : Imports p b) (part : Component p.rules r p.types)

include imports in
theorem perm (h : Carriers b.world.types) (u : Symbol b.world .toList) (job : b.files.jobs.any (installs .toList))
    (z : Closed b.world .bool) (xs : Items b.world) :
    (value (unordered u z (display (logic p b) (codec p b part) xs)) : List Nat).Perm (numbers xs).dedup := by
  have en := display_spec (logic p b) (codec p b part) h xs
  exact (enumerates b imports h u job nums (value z) _ (Sets.enumerates_iff.mp ⟨_, en⟩)).perm en

include imports in
theorem member_valid (m : Symbol b.world .member) (job : b.files.jobs.any (installs .member))
    (z : Closed b.world .bool) (x : Closed b.world (.list .nat)) (xss : List (Items b.world))
    (mem : value x ∈ xss.map numbers) :
    (formula (test m (.list .nat) z x (alternatives (logic p b) (codec p b part) (kit p b part).primitives xss))).holds
      (Development.runtime b.world) :=
  Proofs.member_valid _ _ p.carriers m (Schemas.Proofs.membership imports job) _ z x xss mem

variable (h : Carriers b.world.types) (hints : List Nat)

def listEq? (on : w.rules.isSome) (op : Raw w) (x y : Closed w (.list .nat))
    (eq : value x = value y) : Option (Valid w) := do
  let op ← op.check Fin.elim0 (Basic.cmpTy (.list .nat))
  let ⟨law⟩ ← listEquality? on op
  return ⟨equation op x y, valid op law x y eq⟩

def sizeRule? (q : Sentence b.world.frag) : Option (Valid b.world) := do
  let some (.app (.app op (.app (.app _ z) x)) y) := body? q | none
  let u ← symbol? b.world .size
  let z ← z.check Fin.elim0 .bool
  let xs ← display? x
  let y ← y.check Fin.elim0 .nat
  let i := scalars p b part
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let ns ← numbers? on i hints xs
  let n ← number? on i hints y
  if ok : b.files.jobs.any (installs .size) ∧ ns.val.dedup.length = n.val then
    let x := display (logic p b) (codec p b part) xs
    have en := display_spec (logic p b) (codec p b part) h xs
    have e := size_length b imports h u ok.1 z x en
    compare? b op (size u z x) y (e.trans ((congrArg (fun l : List Nat => l.dedup.length) ns.property).trans
      (ok.2.trans n.property.symm)))
  else none

def orderedRule? (T : Inputs b.world) (f : Conversion h) (q : Sentence b.world.frag) : Option (Valid b.world) := do
  let some (.app (.app op (.app (.app (.app _ z) D) x)) y) := body? q | none
  let z ← z.check Fin.elim0 .bool
  let D ← D.check Fin.elim0 (ord .nat)
  let xs ← display? x
  let ys ← items? Fin.elim0 y
  let i := scalars p b part
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let ⟨method⟩ ← naturalOrder? on i T D
  let m ← numbers? on i hints xs
  let n ← numbers? on i hints ys
  if ok : n.val.Perm m.val.dedup ∧ n.val.Pairwise (· ≤ ·) then
    let L := logic p b
    let k := codec p b part
    have e := ordered_eq L k h f z D method.le xs ys (by rw [m.property, n.property]; exact ok.1)
      (by rw [n.property]; exact ok.2)
    listEq? on op (orderedList f.val z D (display L k xs)) (literal L ys) e
  else none

def rows? : Raw w → Option (List (Items w))
  | .global _ => some []
  | .app (.app _ xs) xss => do return (← items? Fin.elim0 xs) :: (← rows? xss)
  | _ => none

def rowsValues? (on : w.rules.isSome) {base hd} (i : Adapter.Imports base w hd) (hints : List Nat) :
    (xss : List (Items w)) → Option {ns : List (List Nat) // xss.map numbers = ns}
  | [] => some ⟨[], rfl⟩
  | xs :: xss => do
    let a ← numbers? on i hints xs
    let b ← rowsValues? on i hints xss
    return ⟨a.val :: b.val, congrArg₂ List.cons a.property b.property⟩

/-- Check all possible orders. Require enough alternatives before
enumerating permutations of the distinct input values. -/
def unorderedRule? (q : Sentence b.world.frag) : Option (Valid b.world) := do
  let some (.app (.app op (.app (.app _ d) s)) y) := body? q | none
  let u ← symbol? b.world .toList
  let z ← d.check Fin.elim0 .bool
  let xs ← display? s
  have on : b.world.rules.isSome := by rw [b.files.extension.rules_eq]; rfl
  let i := scalars p b part
  let ns ← numbers? on i hints xs
  let L := logic p b
  let k := codec p b part
  let x := unordered u z (display L k xs)
  if job : b.files.jobs.any (installs .toList) then
    have hit : (value x : List Nat) ∈ ns.val.dedup.permutations' :=
      List.mem_permutations'.mpr (ns.property ▸ perm b imports part h u job z xs)
    match y with
    | .app _ (.app (.app _ (.app _ (.app _ all))) _) =>
      let .app _ dm := op | none
      let dm ← dm.check Fin.elim0 .bool
      let m ← symbol? b.world .member
      let xss ← rows? all
      guard (ns.val.dedup.length.factorial ≤ xss.length)
      let rows ← rowsValues? on i hints xss
      if ok : b.files.jobs.any (installs .member) ∧ ns.val.dedup.permutations' ⊆ rows.val then
        return ⟨_, member_valid b imports part m ok.1 dm x xss (rows.property.symm ▸ ok.2 hit)⟩
      else none
    | _ =>
      guard (ns.val.dedup.length ≤ 1)
      let ys ← items? Fin.elim0 y
      let ms ← numbers? on i hints ys
      if ok : ns.val.dedup.permutations' ⊆ [ms.val] then
        listEq? on op x (literal L ys)
          ((List.mem_singleton.mp (ok hit)).trans ((literal_eq L ys).trans ms.property).symm)
      else none
  else none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
