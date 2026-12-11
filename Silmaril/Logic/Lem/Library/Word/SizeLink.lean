module

public import Silmaril.Logic.Lem.Library.Word.Prepared
public import Silmaril.Logic.Lem.Library.Word.SizeContext

/-! # Installing a qualified word primitive in the existing class inventory -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

open Core Elaboration

variable {b : Backend} {P : Profile} {D : TypeModel} {policy : Rules} {t : Surface.Target}
  (words : Component (rules b P D) policy (P.types D))
  (classes : Component (Classes.Adapter.rules t) policy (P.types D))

/-- Retain the constraint derivation in the actual preceding inventory. -/
def SizeHeader (s : Scope) (info : Classes.Adapter.Inventory) (o : SizeOp) (node : Surface.DeclNode) : Prop :=
  ∃ x ty, node = .spec x none ty ∧
    ∃ a : Classes.Source.SignatureIn s.visible (info.constraints s.visible) ty, a.qualified = o.qualified

def checkSize (b : Backend) (info : Classes.Adapter.Inventory) (s : Scope) (d : Surface.Decl) (p : Publication) :
    Check {o // Origin b.target s (.sized o) d.val ∧ p = (Symbol.sized o).publication ∧ SizeHeader s info o d.val} :=
  match d with
  | ⟨span, .spec x none ty⟩ =>
    match found : find? b.target (s.key x.val) with
    | some (.sized o) =>
      (Classes.Source.signatureIn s.visible (info.constraints s.visible)
        (1 + (span.stop.offset - span.start.offset)) ty).bind fun a =>
      if ok : s.path = ["Machine_word"] ∧ x.val = o.name ∧ o.enabled b.target = true ∧
          s.available o.name = true ∧ a.qualified = o.qualified ∧ p = (Symbol.sized o).publication then
        have src : Origin b.target s (.sized o) (.spec x none ty) :=
          .intro found ok.2.2.1 ok.1 ok.2.1 ok.2.2.2.1 (.sized info a ok.2.2.2.2.1)
            (congrArg Classes.Qualified.lower ok.2.2.2.2.1) (fun h => by cases h)
        .ok ⟨o, src, ok.2.2.2.2.2, x, ty, rfl, a, ok.2.2.2.2.1⟩
      else reject span "incorrect Size external signature or publication"
    | _ => reject span "unknown Size external"
  | _ => reject d.span "expected Size external val"

def installSizeOn {T} (kept : P.types D = T)
    (ws : Component (rules b P D) policy T) (cls : Component (Classes.Adapter.rules t) policy T)
    (w : World) (hr : w.rules = some policy) (hd : w.types = T)
    (s : Scope) (d : Surface.Decl) (p : Publication) : Check (Installation w s d p) :=
  letI := P.types D
  let info := Classes.Adapter.inventory (cls.readNotes hr) s.visible
  (checkSize b info s d p).bind fun ⟨o, src, pub, _⟩ =>
    match fresh : w.lookup o.key with
    | some _ => reject d.span "duplicate Size external"
    | none =>
      let i := inputs kept ws hr hd
      let e := Symbol.sized o
      let u := e.body.map i.hom
      let v := w.extend e.key e.scheme u
      let ext := Extension.add w e.key e.scheme u fresh
      let note := cls.note (ext.rules_eq.trans hr) (.definition o.key o.qualified)
      have law : Declaration b P D w.frame s d p (v.prepend note).frame :=
        pub.symm ▸ .symbol src fresh (e.realize i)
      .ok ⟨_, ext.comp (.note v note), policy, hr, ws.rules.2.2.1 _ _ _ _ _ law⟩

def installSize (w : World) (hr : w.rules = some policy) (hd : w.types = P.types D)
    (s : Scope) (d : Surface.Decl) (p : Publication) : Check (Installation w s d p) :=
  installSizeOn rfl words classes w hr hd s d p

/-- Run before the word and class installers. Word.plan supplies the same
publication used in the ordinary installation theorem. -/
def sizeHooksOn {T} (kept : P.types D = T) (ws : Component (rules b P D) policy T)
    (cls : Component (Classes.Adapter.rules t) policy T) : Hooks (some policy) T where
  install w hr hd s d p _ := do
    let .spec x .. := d.val | none
    let some (.sized _) := find? b.target (s.key x.val) | none
    return installSizeOn kept ws cls w hr hd s d p
  expression w hr _ ns ps _ ls Γ e hint := do
    guard (ps.length == 1 && hint.isSome)
    let ctx := (Classes.Adapter.inventory (cls.readNotes hr) ns).context
    let ⟨a, term, ht⟩ ← sizeExpression w ctx ns ps ls Γ e hint
    return .ok ⟨a, Checked.adapt term hr
      (cls.rules.2.1 _ _ _ _ _ _ _ _ (.mk w hr cls.notes ht))⟩

def sizeHooks : Hooks (some policy) (P.types D) :=
  sizeHooksOn rfl words classes

def sizeHooksAt (kept : P.Realizes D)
    (ws : Component (rules b P D) policy D)
    (cls : Component (Classes.Adapter.rules t) policy D) : Hooks (some policy) D :=
  sizeHooksOn kept.eq_types ws cls

/-- The same hooks as transporting the components and their results.
The executable path avoids casting a homomorphism. -/
theorem sizeHooksOn_eq {T} (kept : P.types D = T) (ws : Component (rules b P D) policy T)
    (cls : Component (Classes.Adapter.rules t) policy T) :
    sizeHooksOn kept ws cls = cast (congrArg (Hooks (some policy)) kept)
      (sizeHooks (P := P) (D := D)
        { ws with primitives := kept.symm ▸ ws.primitives }
        { cls with primitives := kept.symm ▸ cls.primitives }) := by
  cases kept; rfl

end Silmaril.Logic.Lem.Library.Word
