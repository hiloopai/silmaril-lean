module

public import Silmaril.Logic.Lem.Standard.Cmm.Adapter
public import Silmaril.Logic.Lem.Library.Numbers.Installation.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Defs

/-! # Cmm's four HOL4 requests in the original installation history -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Cmm.Whole
open Core Elaboration Reconstruction Linker.Whole.Printers
open Standard.Cmm (Printer)

def plain : Printer → Ty 1
  | .order => Standard.Cmm.sourceType
  | .prefixes => Standard.Cmm.nativeType

open Library.Collections (eqType setType project) in
/-- Only the methods of SetType are inactive. The two prefixes have
different orders and neither dictionary can be dropped. -/
def qualified (o : Printer) : Classes.Qualified :=
  let eq : Classes.Requirement 1 := ⟨eqType, 0⟩
  let st : Classes.Requirement 1 := ⟨setType, 0⟩
  project {erased := [setType]} ⟨⟨1, plain o⟩, match o with
    | .order => [eq, st]
    | .prefixes => [st, eq]⟩

abbrev written (id : Surface.Path) (pos : Surface.Span) (text : String) :=
  Surface.DeclNode.directive (.termRep .hol .function id [] (.replacement ⟨pos, .backend text⟩))

variable (p : Standard.Prepared .hol) {r : Rules} (inc : Component p.rules r p.types)
  {w v : World} (s : Scope)

def frozen (hr : w.rules = some r) (o : Printer) : Prop :=
  let info := Classes.Adapter.inventory ((p.classes.trans inc).readNotes hr) s.visible
  Classes.Adapter.Frozen info o.key (qualified o).lower (qualified o)

/-- The operand demands the public source type. For the order this
demand cannot be met by the raw HOL4 signature. -/
inductive Entry (hr : w.rules = some r) : {v : World} → Extension w v → Surface.Decl → Publication → Type 1 where
  | existing {l id pos} (o : Printer) : Standard.Cmm.Site s o (written id pos o.token) →
      frozen p inc s hr o → o.Evidence w →
      Entry hr (.id w) ⟨l, written id pos o.token⟩ o.publication
  | defined {v l id pos} {f : Extension w v} (o : Op) (i : Inputs w.frame) :
      Site s o (written id pos o.name) → s.pending.lookup o.name = some o.signature →
      w.familyAt o.key = none → Library.Numbers.Installation.Defines o.key (i.term o) f →
      Entry hr f ⟨l, written id pos o.name⟩ o.publication

def request (text : String) (ty : Ty 1) : Linker.Whole.Printers.Template p w s.visible ["a"] [] Fin.elim0 (.backend text) ty :=
  .token (ps := ["a"]) text ty

def operand (text : String) (ty : Ty 1) : Operand w s (.backend text) :=
  let u := request (w := w) p s text ty
  ⟨⟨["a"], [], Fin.elim0, ty, Form p w s.visible ["a"] u.needs⟩, u.tree⟩

variable {p inc s} {hr : w.rules = some r} {f : Extension w v} {d : Surface.Decl} {pub : Publication}

def Entry.operand : Entry p inc s hr f d pub → (i : Fin (Whole.operands d.val).length) →
    Operand w s ((Whole.operands d.val).get i).val
  | .existing (pos := pos) o _ _ _ =>
    onlyOperand (e := ⟨pos, .backend o.token⟩) (Whole.operand p s o.token (plain o))
  | .defined (pos := pos) o .. =>
    onlyOperand (e := ⟨pos, .backend o.name⟩) (Whole.operand p s o.name o.type)

def Entry.plan (a : Entry p inc s hr f d pub) : Whole.Plan d := fun i => .single (a.operand i).1

def contract (p : Standard.Prepared .hol) (inc : Component p.rules r p.types) : Whole.Contract :=
  fun {w v} f s d pub plan => w.types = p.types ∧ Authorized w v s d pub ∧ s.remaining.head? = some d ∧
    ∃ (hr : w.rules = some r) (a : Entry p inc s hr f d pub), plan = a.plan

def certificate (a : Entry p inc s hr f d pub) (hd : w.types = p.types)
    (auth : Authorized w v s d pub) (here : s.remaining.head? = some d) :
    Whole.Installation (contract p inc) f s d pub :=
  ⟨a.plan, ⟨hd, auth, here, hr, a, rfl⟩, fun i _ => (a.operand i).2⟩

def law (p : Standard.Prepared .hol) (inc : Component p.rules r p.types) : Whole.Contract.Law (contract p inc) :=
  fun {w _ f s d pub} x => ∃ (hr : w.rules = some r) (a : Entry p inc s hr f d pub), ∃ hd auth here,
    x = certificate a hd auth here

end Silmaril.Logic.Lem.Directives.Cmm.Whole
