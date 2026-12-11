module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Client
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Thms

/-! # Executable references from certified constructor publications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
open Core Datatype Datatype.Indexed.Ground Client Elaboration

/-- Recover the symbol by lookup. Only the proof mentions the
possibly noncomputable witness from the export certificate. -/
@[macro_inline] def readSymbol {F : Fragment} {s} {z : F.Const s} (o : Option (Elaboration.Entry F))
    (e : o = some ⟨s, z⟩) : {y : F.Const s // y = z} :=
  let u := o.get (by rw [e]; rfl)
  have h : u = ⟨s, z⟩ := Option.some.inj ((Option.some_get _).trans e)
  ⟨cast (congrArg F.Const (congrArg Sigma.fst h)) u.2,
    eq_of_heq ((cast_heq _ _).trans (congr_arg_heq Sigma.snd h))⟩

@[macro_inline] def readFamily {F : Fragment} {p : Numeric.Family F} (o : Option (Numeric.Family F))
    (e : o = some p) : {y : Hom p.scheme.fragment F // y = p.hom} :=
  let u := o.get (by rw [e]; rfl)
  have h : u = p := Option.some.inj ((Option.some_get _).trans e)
  ⟨cast (congrArg (fun t : Numeric.Family F => Hom t.scheme.fragment F) h) u.hom,
    eq_of_heq ((cast_heq _ _).trans (congr_arg_heq Numeric.Family.hom h))⟩

variable {S : Datatype.Indexed.Schema} {P : Plan S.heads} (C : Checked P S.labels)
  {w v : World} (E : Indexed.Exported w S) (R : Variant.Exported v (schema C))
  (k : P.header.Index) (c : C.fields.group.Tag k) {x : String}
  (name : (S.group.body (P.origin k)).constructorName (P.tags S.group k c) = some x)

def originalSymbol : {y // y = (original C E k c name).sym} :=
  letI := w.types
  let i := P.origin k
  let a := P.tags S.group k c
  let key := S.header.modulePath ++ [x]
  if hz : (S.heads i).numArity = 0 then readSymbol (w.lookup key) (original_key C E k c name hz)
  else
    let q := S.labels.ctorFamily i a
    let e := publication_key C E k c name
    let f : {g : Hom q.scheme.fragment w.frag // g = (q.map (publication C E k c name).hom).hom} :=
      readFamily (w.familyAt key) (p := q.map (publication C E k c name).hom) (by
        dsimp only at e; exact (ite_eq_right hz).mp e)
    let ν := (P.point k).widths
    have ok : Numeric.Satisfies q.scheme.ranges ν := fun _ hc => (List.not_mem_nil hc).elim
    let z := f.val ⟨_, q.scheme.body.erase ν⟩ (.mk ν ok)
    ⟨cast (congrArg (fun t => w.frag.Const ⟨_, t⟩) (S.labels.erase_ctorScheme i a ν)) z, by
      apply eq_of_heq; refine (cast_heq _ z).trans ?_
      unfold z; rw [f.property]; exact original_instance C E k c name ok⟩

def readOriginal : Constructor w.runtime (indexed E.layout k c) :=
  let z := originalSymbol C E k c name
  ⟨z.val, by rw [z.property]; exact (original C E k c name).law⟩

def readSpecialized : Constructor v.runtime (regular R.layout k c) :=
  let z := readSymbol (v.lookup (P.path ++ [x ++ P.suffix k])) (specialized_key C R k c name)
  ⟨z.val, by rw [z.property]; exact (specialized C R k c name).law⟩

variable {t u ss vs} (d : Standard.Linked t ss) (e : Standard.Linked u vs)
    (A : Indexed.Exported d.development.world S) (B : Variant.Exported e.development.world (schema C))
    (same : Agrees S.header.old e.development.world.types d.development.world.types)

/-- Application with a sized result hint may use the adapter's
introduction, a distinct symbol from the exported family instance. -/
def adapterCtor : Constructor d.development.world.runtime (indexed A.layout k c) :=
  letI := d.development.world.types
  let f := Indexed.imports d A.layout
  let z := Datatype.Indexed.Labels.Sym.ctor (L := S.labels) (P.origin k) (P.tags S.group k c) (P.point k).widths
  ⟨f.hom _ z, congrFun (congrFun f.agrees _) z⟩

theorem adapter_eq :
    d.development.world.runtime _ (adapterCtor C k c d A).sym =
      d.development.world.runtime _ (original C A k c name).sym :=
  (adapterCtor C k c d A).law.trans (original C A k c name).law.symm

def adapterRef (ν : Sizes (S.heads (P.origin k)).numArity) : Ref d.development.world.frag 0 :=
  ⟨_, Indexed.link d A.layout _ (.ctor (P.origin k) (P.tags S.group k c) ν), (P.point k).args⟩

def resultHead : Ty 0 → Ty 0
  | .arr _ t => resultHead t
  | t => t

/-- A recursive edge can compute the right width with a different
indexing function. Compare the symbol before transporting it along
extensional equality of width vectors. -/
def identifyAt? (w : World) (head : TypeCtor) (ν : Sizes head.numArity)
    (ref : Sizes head.numArity → Ref w.frag 0) (z : Ref w.frag 0) (atType : Ty 0) :
    Option (PLift (z = ref ν)) := do
  let xs ← Adapter.arguments? head atType
  if widths : ∀ i, xs.sizes i = ν i then
    let e ← Directives.Linker.sameRef w.symbolEq z (ref xs.sizes)
    return ⟨e.down.trans (congrArg ref (funext widths))⟩
  else none

def identifyAdapter? (z : Ref d.development.world.frag 0) :
    Option (PLift (z = (adapterCtor C k c d A).ref)) :=
  identifyAt? _ (S.heads (P.origin k)) (P.point k).widths (adapterRef C k c d A) z (resultHead z.type)

inductive Channel where
  | published
  | adapter

def binding (args : C.fields.group.Slot k c → Shape P.names.length)
    (ok : ∀ j, (args j).types (object same A.layout B.layout) = field same A.layout B.layout k c j) (channel : Channel) :
    Binding d.development.world e.development.world (Names.plan same A.layout B.layout) :=
  let mk := fun z => Binding.ctor same A.layout B.layout k c (Indexed.imports d A.layout)
    (includeThrough (Variant.basis e) (Adapter.inclusion B.layout))
    z (readSpecialized C B k c name) args ok
  match channel with
  | .published => mk (readOriginal C A k c name)
  | .adapter => { mk (adapterCtor C k c d A) with identify? := identifyAdapter? C k c d A }

end Silmaril.Logic.Lem.Standard.Variant.Indexed.Ground
