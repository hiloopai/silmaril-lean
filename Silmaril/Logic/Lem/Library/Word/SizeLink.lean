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

def installSize (w : World) (hr : w.rules = some policy) (hd : w.types = P.types D)
    (s : Scope) (d : Surface.Decl) (p : Publication) : Check (Installation w s d p) :=
  letI := P.types D
  let info := Classes.Adapter.inventory (classes.readNotes hr) s.visible
  match d with
  | ⟨span, .spec x none ty⟩ =>
    match found : find? b.target (s.key x.val) with
    | some (.sized o) =>
      (Classes.Source.signatureIn s.visible (info.constraints s.visible)
        (1 + (span.stop.offset - span.start.offset)) ty).bind fun a =>
      if ok : s.path = ["Machine_word"] ∧ x.val = o.name ∧ o.enabled b.target = true ∧
          s.available o.name = true ∧ a.qualified = o.qualified ∧ p = (Symbol.sized o).publication then
        match fresh : w.lookup o.key with
        | some _ => reject span "duplicate Size external"
        | none =>
          let i := includeThrough (words.includes hr hd) (Basis.onSelf (model b P D))
          let e := Symbol.sized o
          let u := e.body.map i.hom
          let v := w.extend e.key e.scheme u
          let ext := Extension.add w e.key e.scheme u fresh
          let note := classes.note (ext.rules_eq.trans hr) (.definition o.key o.qualified)
          have src : Origin b.target s e (.spec x none ty) :=
            .intro found ok.2.2.1 ok.1 ok.2.1 ok.2.2.2.1 (.sized info a ok.2.2.2.2.1)
              (congrArg Classes.Qualified.lower ok.2.2.2.2.1)
              (fun h => by cases (show Symbol.sized o = .nativeSize from h))
          have law : Declaration b P D w.frame s ⟨span, .spec x none ty⟩ p (v.prepend note).frame :=
            ok.2.2.2.2.2.symm ▸ .symbol src fresh (e.realize i)
          .ok ⟨_, ext.comp (.note v note), policy, hr, words.rules.2.2.1 _ _ _ _ _ law⟩
      else reject span "incorrect Size external signature or publication"
    | _ => reject span "unknown Size external"
  | _ => reject d.span "expected Size external val"

/-- Run before the word and class installers. Word.plan supplies the same
publication used in the ordinary installation theorem. -/
def sizeHooks : Hooks (some policy) (P.types D) where
  install w hr hd s d p _ := do
    let .spec x .. := d.val | none
    let some (.sized _) := find? b.target (s.key x.val) | none
    return installSize words classes w hr hd s d p
  expression w hr _ ns ps _ ls Γ e hint := do
    guard (ps.length == 1 && hint.isSome)
    let ctx := (Classes.Adapter.inventory (classes.readNotes hr) ns).context
    let ⟨a, term, ht⟩ ← sizeExpression w ctx ns ps ls Γ e hint
    return .ok ⟨a, Checked.adapt term hr
      (classes.rules.2.1 _ _ _ _ _ _ _ _ (.mk w hr classes.notes ht))⟩

def sizeHooksAt (kept : P.Realizes D)
    (ws : Component (rules b P D) policy D)
    (cls : Component (Classes.Adapter.rules t) policy D) : Hooks (some policy) D :=
  let hooks := sizeHooks (P := P) (D := D)
    { ws with primitives := kept.eq_types.symm ▸ ws.primitives }
    { cls with primitives := kept.eq_types.symm ▸ cls.primitives }
  { install w hr hd := hooks.install w hr (hd.trans kept.eq_types.symm)
    expression w hr hd := hooks.expression w hr (hd.trans kept.eq_types.symm) }

end Silmaril.Logic.Lem.Library.Word
