module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Defs
import Silmaril.Proofs.Logic.Lem.CrossTarget.Scheduled.Supplied

/-! # Agreement of supplied collection and Size operations under combined policies -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Scheduled
open Core Elaboration Library.Collections
variable {t : Surface.Target} {D : TypeModel} {r : Rules}

namespace SpecPolicy

theorem ordered (p : Standard.Prepared .hol) (arb : Ordered.Arbitrary) :
    SpecPolicy p (Ordered.policy p arb) :=
  Proofs.ordered p arb

theorem unfoldr {p : Standard.Prepared t} (old : SpecPolicy p r)
    (e : (Library.Lists.Unfoldr.rules t).target = r.target) :
    SpecPolicy p ((Library.Lists.Unfoldr.rules t).union r e) :=
  Proofs.unfoldr old e

theorem realized {p : Standard.Prepared t} {ss} (d : Spine t ss) (gov : SpecPolicy p d.policy)
    {o : Op} (ne : o ≠ .ordered) (has : d.jobs.any (Client.installs o)) :
    ∃ f, p.collections o = some f ∧ Realized o f d.world.frame :=
  Proofs.realized d gov ne has

end SpecPolicy

variable {ss tt : Sources} (h : Spine .hol ss) (i : Spine .isabelle tt)
    (p : Standard.Prepared .hol) (q : Standard.Prepared .isabelle)

theorem collection_eq
    (hg : SpecPolicy p h.policy) (ig : SpecPolicy q i.policy)
    (hp : p.collections? = some (Standard.fullCollections .hol))
    (hq : q.collections? = some (Standard.fullCollections .isabelle))
    (types : p.types = q.types) (codec : HEq p.results? q.results?)
    {o : Op} (un : o ≠ .mapUnion) (ord : o ≠ .ordered)
    (left : h.jobs.any (Client.installs o)) (right : i.jobs.any (Client.installs o))
    {x : h.world.frag.Const o.profile.lower} {y : i.world.frag.Const o.profile.lower}
    (a : h.world.lookup o.slot.key = some ⟨_,x⟩) (b : i.world.lookup o.slot.key = some ⟨_,y⟩) :
    HEq (h.world.runtime _ x) (i.world.runtime _ y) :=
  Proofs.paired h i p q hg ig hp hq types codec un ord left right a b

/-- Joint acceptance is unnecessary for the designated meaning of
the two primitives. Each supply must be linked from its own spec. -/
def collection?
    (hg : SpecPolicy p h.policy) (ig : SpecPolicy q i.policy)
    (hp : p.collections? = some (Standard.fullCollections .hol))
    (hq : q.collections? = some (Standard.fullCollections .isabelle))
    (types : p.types = q.types) (codec : HEq p.results? q.results?)
    (o : Op) : Option (Compound.Registered h.world i.world o.slot.key) :=
  if ok : o ≠ .mapUnion ∧ o ≠ .ordered ∧ h.jobs.any (Client.installs o) ∧ i.jobs.any (Client.installs o) then do
    let x ← Classes.Link.qualified? h.world o.slot.key o.profile
    let y ← Classes.Link.qualified? i.world o.slot.key o.profile
    have eq := collection_eq h i p q hg ig hp hq types codec ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 x.property y.property
    return ⟨⟨_, x.val, y.val, eq⟩, x.property, y.property⟩
  else none

open Library

theorem SpecPolicy.structural {p : Standard.Prepared t} {ss} (d : Spine t ss) (gov : SpecPolicy p d.policy)
    (has : d.jobs.any ToIsabelle.Basic.structuralJob) :
    Basic.Op.structural.Realized d.world.frame :=
  Proofs.structural d gov has

/-- Recover structural equality from its actual specification on
each side. No condition on user-supplied Eq dictionaries. -/
def structural? (hg : SpecPolicy p h.policy) (ig : SpecPolicy q i.policy) :
    Option (Compound.Registered h.world i.world Basic.Op.structural.key) :=
  if ok : h.jobs.any ToIsabelle.Basic.structuralJob ∧ i.jobs.any ToIsabelle.Basic.structuralJob then do
    let e := Basic.Op.structural
    let x ← Classes.Link.qualified? h.world e.key ⟨e.scheme, []⟩
    let y ← Classes.Link.qualified? i.world e.key ⟨e.scheme, []⟩
    have a := ToIsabelle.Tuple.agrees_eq (w := h.world) (SpecPolicy.structural h hg ok.1) x.property
    have b := ToIsabelle.Tuple.agrees_eq (w := i.world) (SpecPolicy.structural i ig ok.2) y.property
    return ⟨⟨_, x.val, y.val, heq_of_eq ((funext a.2).trans (funext b.2).symm)⟩, x.property, y.property⟩
  else none

theorem SpecPolicy.sized {p : Standard.Prepared t} {ss} (d : Spine t ss) (gov : SpecPolicy p d.policy)
    (hd : d.types = p.types) {o : Word.SizeOp}
    (has : d.jobs.any (Word.Agreement.declares t (.sized o))) :
    (Word.Symbol.sized o).Realized p.backend (Standard.wordProfile p.size) p.types d.world.frame :=
  Proofs.sized d gov hd has

theorem size_eq
    (hg : SpecPolicy p h.policy) (ig : SpecPolicy q i.policy)
    (ht : h.types = p.types) (it : i.types = q.types) (types : p.types = q.types) (size : p.size = q.size)
    {o : Word.SizeOp} (a : h.jobs.any (Word.Agreement.declares .hol (.sized o)))
    (b : i.jobs.any (Word.Agreement.declares .isabelle (.sized o)))
    {x : h.world.frag.Const o.qualified.lower} {y : i.world.frag.Const o.qualified.lower}
    (hx : h.world.lookup o.key = some ⟨_,x⟩) (hy : i.world.lookup o.key = some ⟨_,y⟩) :
    HEq (h.world.runtime _ x) (i.world.runtime _ y) :=
  Proofs.sizePair h i p q hg ig ht it types size a b hx hy

/-- The selected injections and casts use the result width. The
equation includes the whole dictionary, even for unequal widths. -/
def size?
    (hg : SpecPolicy p h.policy) (ig : SpecPolicy q i.policy)
    (ht : h.types = p.types) (it : i.types = q.types) (types : p.types = q.types) (size : p.size = q.size)
    (o : Word.SizeOp) : Option (Compound.Registered h.world i.world o.key) :=
  if ok : h.jobs.any (Word.Agreement.declares .hol (.sized o)) ∧
      i.jobs.any (Word.Agreement.declares .isabelle (.sized o)) then do
    let x ← Classes.Link.qualified? h.world o.key o.qualified
    let y ← Classes.Link.qualified? i.world o.key o.qualified
    have eq := size_eq h i p q hg ig ht it types size ok.1 ok.2 x.property y.property
    return ⟨⟨_, x.val, y.val, eq⟩, x.property, y.property⟩
  else none

end Silmaril.Logic.Lem.CrossTarget.Scheduled
