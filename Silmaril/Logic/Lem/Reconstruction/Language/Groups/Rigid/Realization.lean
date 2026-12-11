module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Operation

/-! # Source laws and program realizations for a whole rigid group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
open Core Elaboration Indreln.Source.Adapter
variable {g : Store} {s : Scope} {ms bs : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {D : TypeModel} {h : Relations g s ms rs}

namespace Modes
variable (m : Modes h) (p : Position ms)

/-- Ordinals and direction masks matter even if two modes have the same type. -/
def Matches (v : h.header.Index) {w : World} (b : Linked w s bs rs) (z : Position bs) : Prop :=
  p.1.val = z.1.val ∧ p.2.val = z.2.val ∧ p.name = z.name ∧
    HEq (m.mode v p).val (b.mode z.1 z.2) ∧ HEq (m.result v p) (Item.fn (b := b) z.1 z.2).type

variable (xs : (h.plan (sp := sp) (ts := ts)).Terms g s) (I : Inputs D) (A : Valuation D g)
  (B : Valuation D m.publish) (u : (h.plan (sp := sp) (ts := ts)).Value (D := D))

/-- A single finite presentation for all modes at a point. The law
specifies complete, eventually stable ordered rows for every input. -/
def At (a : Assignment h D) : Prop :=
  ∃ (w : World) (bs : List Surface.Relation) (b : Linked w s bs rs) (e : Specializes h a.width b)
    (M : @Model D w.frag) (C : Carriers b D),
    Presents u a e M ∧ Ordered a e I A M xs ∧ ∀ p, ∃ z : Position bs,
      m.Matches p a.width b z ∧ ∃ y, HEq (m.observe p B a) y ∧ Meaning b C M (types a e) (.fn z.1 z.2) y

def Means : Prop :=
  h.Means u B.plain B.qualified ∧ ∀ a, m.At xs I A B u a

/-- The implementation may specialize the preceding world (including
lexical methods). It must reproduce the open original rules. -/
def Runs (a : Assignment h D) (Y : Indreln.Relations D (h.sig a.width) a.types) : Prop :=
  ∃ (w : World) (hd : w.types = D) (bs : List Surface.Relation) (b : Linked w s bs rs)
    (e : Specializes h a.width b) (prog : Program b),
    let M := w.runtimeAt hd
    Presents u a e M ∧ Ordered a e I A M xs ∧
    Y = Context.back e.layout a.types (b.block.denotes M (types a e)) ∧
    ∀ p, ∃ z : Position bs, m.Matches p a.width b z ∧
      HEq (m.observe p B a) (prog.runtime _ (.extra e.generated (.fn z.1 z.2)) (types a e))

/-- One public table per width and type interpretation, observed
pointwise at every tuple of ordered dictionary values. -/
def Realized : Prop :=
  ∀ v δ, ∃ table, h.header.Public s (Indreln.Source.memberNames ms) B.plain B.qualified δ v table ∧
    ∀ ds, m.Runs xs I A B u ⟨v, δ, ds⟩
      (Indreln.relations (h.predicates v δ (h.header.apply v δ table ds)))

end Modes

/-- Pin the decoding of optional results to the preceding model's
two constructors, including at non-ground result types. -/
def MaybeHeader.Agrees (h : MaybeHeader g s) (A : Valuation D g) (R : Results D) : Prop :=
  ∀ a : HOL.Pointed,
    A.plain _ ⟨_, h.nothing⟩ (fun _ => a) = R.maybe a none ∧
    ∀ x, A.plain _ ⟨_, h.just⟩ (fun _ => a) x = R.maybe a (some x)

namespace Checkers
variable (m : Checkers h)
  (xs : (h.plan (sp := sp) (ts := ts)).Terms g s) (I : Inputs D) (A : Valuation D g)
  (B : Valuation D m.publish) (u : (h.plan (sp := sp) (ts := ts)).Value (D := D))

/-- Compare *all* public operations with one finite table. The same
constructor in B builds the same fields and ordered children at every
point. A checker reads the current dictionaries. -/
structure Agrees (a : Assignment h D) {w : World} {b : Linked w s bs rs} (e : Specializes h a.width b)
    (C : Carriers b D) (values : (x : Item b) → @Val _ D (Rigid.types a e) x.type) : Prop where
  shape : HEq (h.shape a.width m.children) (Indreln.Generation.shape b.block)
  results : m.maybe.Agrees A C.results
  checkers : ∀ i, ∃ j hc,
    let x := Item.checker (b := b) j hc
    i.val = j.val ∧ checkerName ms i = x.name ∧ HEq (m.result a.width i) x.type ∧
      HEq (m.observe i B a) (values x)
  constructors : ∀ k, ∃ l hw,
    let x := Item.ctor (b := b) l hw
    k.val = l.val ∧ ctorName rs k = x.name ∧ (m.ctor k).subst Fin.elim0 = x.type ∧ HEq (m.make k B) (values x)

/-- Constructor and checker laws on the very same finite presentation
as the original operands. This judgment uses no program. -/
def At (a : Assignment h D) : Prop :=
  ∃ (w : World) (bs : List Surface.Relation) (b : Linked w s bs rs) (e : Specializes h a.width b)
    (M : @Model D w.frag) (C : Carriers b D) (values : (x : Item b) → @Val _ D (Rigid.types a e) x.type),
    Presents u a e M ∧ Ordered a e I A M xs ∧ m.Agrees A B a e C values ∧
      ∀ x, Meaning b C M (Rigid.types a e) x (values x)

def Means : Prop :=
  h.Means u B.plain B.qualified ∧ ∀ a, m.At xs I A B u a

def Runs (a : Assignment h D) (Y : Indreln.Relations D (h.sig a.width) a.types) : Prop :=
  ∃ (w : World) (hd : w.types = D) (bs : List Surface.Relation) (b : Linked w s bs rs)
    (e : Specializes h a.width b) (prog : Program b),
    let M := w.runtimeAt hd
    Presents u a e M ∧ Ordered a e I A M xs ∧
    Y = Context.back e.layout a.types (b.block.denotes M (Rigid.types a e)) ∧
    m.Agrees A B a e (hd ▸ prog.carriers e.generated)
      (fun x => (hd ▸ prog.runtime : @Model D (fragment b)) _ (.extra e.generated x) (Rigid.types a e))

def Realized : Prop :=
  ∀ v δ, ∃ table, h.header.Public s (Indreln.Source.memberNames ms) B.plain B.qualified δ v table ∧
    ∀ ds, m.Runs xs I A B u ⟨v, δ, ds⟩
      (Indreln.relations (h.predicates v δ (h.header.apply v δ table ds)))

/-- Characterize the original predicate by successes of the public
checker. No finite-link symbols appear in this statement. -/
def Complete (a : Assignment h D) (R : Results D) (Y : Indreln.Relations D (h.sig a.width) a.types) : Prop :=
  ∀ i (ys : Indreln.Args D (h.sig a.width) a.types i),
    (∃ v, (R.maybeAt a.types (bundleTy ((h.sig a.width) i).types)).symm (m.observe i B a v) =
      some (bundle R a.types ((h.sig a.width) i).types ys)) ↔ ys ∈ Y i

end Checkers
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
