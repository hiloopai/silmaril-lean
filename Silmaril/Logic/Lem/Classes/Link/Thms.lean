module

public import Silmaril.Logic.Lem.Classes.Link.Defs
public import Silmaril.Logic.Lem.Classes.Source.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Link
open Core
open Elaboration (Namespace World Resolved Lowers)
open Indreln.Binders

variable {w : World} {names : Globals w.frag} {ns : Namespace} {fuel : Nat}
  {B : Backend w.frag} {e : Surface.Expr} {u : Inference.Expr (source w.frag) 0}

theorem resolve_sound (h : resolve w names ns fuel e = some u) :
    Resolved (view w names) ns [] e.val u := by
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact v.property

/-- The source expression has a plain typing by the linker's lowering
rules. Every extra argument in the executable body has ordered evidence. -/
theorem check_lowers {lookup : Source.Lookup} {s : Surface.Scheme}
    (sig : Source.SignatureIn ns lookup s) {out : Body w.frag sig.qualified.lower}
    (hr : resolve w names ns fuel e = some u) (hc : B.check sig.qualified u = some out) :
    ∃ (t : Body (source w.frag) sig.sig.scheme)
      (v : Term w.frag sig.qualified.ctx sig.sig.result),
      Lowers (view w names) ns sig.sig.params [] Fin.elim0 e.val sig.sig.result t.erase ∧
      Translates B.data B.instances (outer Fin.elim0 (sig.qualified.domains Ty.param))
        sig.qualified.bindings t v ∧ abstractArgs (sig.qualified.domains Ty.param) v = out := by
  obtain ⟨_, v, ⟨t, ht, hv⟩, hout⟩ := B.check_sound hc
  exact ⟨t, v, (resolve_sound hr).lowers t.erase_typed ht, hv, hout⟩

/-- The very same principal source body supplies all the instances
at which the translation inserts dictionaries. -/
theorem infer_principal {out : Backend.Declaration w.frag}
    (hr : resolve w names ns fuel e = some u) (hi : B.infer u = some out) :
    ∃ (t : Body (source w.frag) out.1.plain)
      (v : Term w.frag out.1.ctx out.1.plain.body),
      Elaboration.Principal (view w names) ns e.val out.1.plain t ∧
      Translates B.data B.instances (outer Fin.elim0 (out.1.domains Ty.param))
        out.1.bindings t v ∧ abstractArgs (out.1.domains Ty.param) v = out.2 := by
  obtain ⟨_, v, ⟨t, rfl, hv⟩, hout⟩ := B.infer_sound hi
  exact ⟨t, v, ⟨resolve_sound hr, fun _ a => ⟨Backend.infer_plain_principal hi a,
    Backend.infer_unambiguous hi a⟩⟩, hv, hout⟩

/-- Specialize the source factory theorem to the linker's certified
resolver. No external source-lowering premise is required. -/
theorem factory_sound (v : Source.ParsedInstance) {out : Body w.frag v.profile.builder.lower}
    (h : v.factory B (fun _ => resolve w names ns fuel) = some out) :
    ∃ es, (∀ i, Resolved (view w names) ns [] (v.bodies i).val (es i)) ∧
      ImplementsInstance B v.profile es out :=
  v.factory_sound B _ _ (fun _ _ ok => resolve_sound ok) h

end Silmaril.Logic.Lem.Classes.Link
