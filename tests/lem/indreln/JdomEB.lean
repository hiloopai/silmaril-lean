module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Shallow.Standard

/-! # OCaml Light witness fields and the active relation in the returned world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.JdomEB
open Source.Adapter

abbrev caml := ["Caml_typedef"]
abbrev ty (x : String) : Core.Ty 0 := named caml x

-- The order is that of the quantified variables, even in EB_pc and EB_tr.
def expected : List (List (Core.Ty 0)) :=
  [[], [ty "value_name", ty "typescheme"], [ty "constr_name", ty "typeconstr"],
   [.list (ty "typexpr"), ty "constr_name", ty "type_params_opt", ty "typeconstr"],
   [ty "typeconstr_name", .nat], [ty "type_params_opt", ty "typeconstr_name", ty "typexpr"],
   [.list (ty "field_name"), ty "typeconstr_name", .nat],
   [ty "field_name", ty "type_params_opt", ty "typeconstr_name", ty "typexpr"], [.nat, ty "typexpr"]]

def layout : Layout :=
  ⟨1, ⟨expected.length, fun j =>
    let ts := expected.get j
    ⟨0, ⟨ts.length, ts.get⟩, 0, Fin.elim0⟩⟩, 0⟩

def registered {t} (p : Standard.Prepared t) : Option Layout :=
  (p.layouts.lookup (nullary caml "JdomEBwitness")).map (·.layout)

def Active {t ss} (d : Standard.Linked t ss) : Prop :=
  ∃ ts r rules, r.name.val = "JdomEB" ∧ rules.length = 9 ∧ Elaboration.selected t ts ∧
    Elaboration.InSources d.source.inputs caml (.relations ts [r] rules) ∧
    Realized d.development.world caml [r] rules

theorem occurs_of_mem {d : Surface.Decl} {ds : List Surface.Decl} (h : d ∈ ds) :
    Elaboration.Occurs d.val caml ds caml := by
  induction h with
  | head => cases d; exact .head
  | tail _ _ ih => exact .tail ih

def certificate {t ss} (d : Standard.Linked t ss) : Option (PLift (Active d)) :=
  match hf : d.source.inputs.head? with
  | none => none
  | some f =>
    if hn : Elaboration.moduleName f = some "Caml_typedef" then
      f.decls.attach.findSome? fun site =>
        match hd : site.val.val with
        | .relations ts [r] rules =>
          if h : r.name.val = "JdomEB" ∧ rules.length = 9 ∧ Elaboration.selected t ts then
            have hit : Elaboration.InSources d.source.inputs caml (.relations ts [r] rules) :=
              ⟨f, List.mem_of_head? hf, _, hn, hd ▸ occurs_of_mem site.property⟩
            some ⟨ts, r, rules, h.1, h.2.1, h.2.2, hit, d.relations hit h.2.2⟩
          else none
        | _ => none
    else none

def Verified {ss} (_ : Shallow.Parsed ss) (t : Surface.Target) : Prop :=
  ∃ d, Standard.linkSources t ss (some Standard.fullPredicates) = .ok d ∧
    Active d ∧ registered d.prepared = some layout

theorem verified {ss} (p : Shallow.Parsed ss) (t : Surface.Target)
    (ok : (Standard.linkFiles t p.val (some Standard.fullPredicates)).toOption.isSome)
    (hit : (certificate (p.standardWith t _ ok)).isSome)
    (fields : decide (registered (p.standardWith t _ ok).prepared = some layout) = true) :
    Verified p t :=
  ⟨_, p.standardWith_ok ok, ((certificate _).get hit).down, of_decide_eq_true fields⟩

end Silmaril.Logic.Lem.Indreln.JdomEB
