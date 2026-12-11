module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
public import Silmaril.Logic.Lem.ToIsabelle.ParsedRelation.Defs

namespace Silmaril.Logic.Lem.ToIsabelle.ParsedRelation.Proofs

open Core Indreln Indreln.Source Generation
open Elaboration (World)

attribute [local instance] TypeModel.unit

variable {d : Surface.Decl} (a : Rules d) (i : Fin a.members.length)
  (h : ∀ j, (a.linked.sig i).types j = .bool)
  (eqs : EqualArgs TypeModel.unit a.linked.sig (assignment a)) (x y : Bool)

private def args :=
  ((query a i h x y).fact World.initial.model (assignment a) (fun k => k.elim0)).2

private def found :=
  (run World.initial.model eqs a.linked.block 2 i (ground (args a i h x y))).toOption.map (!·.isEmpty)

private theorem computed {answer : Bool} (ok : found a i h eqs x y = some answer) :
    valid a i h x y ↔ answer = true := by
  unfold found at ok
  cases hs : run World.initial.model eqs a.linked.block 2 i (ground (args a i h x y)) with
  | error err => rw [hs] at ok; cases ok
  | ok ws =>
    have he : (!ws.isEmpty) = answer := Option.some.inj (by rw [hs] at ok; exact ok)
    have hw (v : Witness TypeModel.unit (assignment a) a.linked.block i) :
        v ∈ ws ↔ a.linked.check World.initial.model eqs i v = some (args a i h x y) := by
      rw [run_iff World.initial.model eqs hs v]
      exact ⟨fun ⟨xs, hv, e⟩ => (show args a i h x y = xs from e).symm ▸ hv,
        fun hv => ⟨_, hv, rfl⟩⟩
    apply (check_valid_iff a.linked World.initial.model _ eqs (query a i h x y)).trans
    rw [← he]
    constructor
    · intro hh
      obtain ⟨v, hv⟩ := hh (fun k => k.elim0)
      cases ws
      · exact (List.not_mem_nil ((hw v).mpr hv)).elim
      · rfl
    · intro hh xs
      cases (show xs = (fun k => k.elim0) from funext fun k => k.elim0)
      cases ws with
      | nil => cases hh
      | cons v vs => exact ⟨v, (hw v).mp (List.mem_cons_self ..)⟩

private theorem transfer {f} (parsed : Surface.parseFileNamed "pairs.lem" source = .ok f)
    {decl} (one : f.decls = [decl]) {b : Rules decl}
    (linked : linkDecl {} World.initial scope .isabelle decl = .ok b)
    (nonempty : 0 < b.members.length)
    (shape : ∀ j, (b.linked.sig ⟨0, nonempty⟩).types j = .bool)
    (mono : b.linked.ps = []) (name : b.linked.key ⟨0, nonempty⟩ = ["Pairs", "flip"])
    (arity : (b.linked.sig ⟨0, nonempty⟩).arity = 2) (eq : (argumentEq b.linked.sig).isSome)
    (pos : found b ⟨0, nonempty⟩ shape ((argumentEq b.linked.sig).get eq _ _) true false = some true)
    (neg : found b ⟨0, nonempty⟩ shape ((argumentEq b.linked.sig).get eq _ _) true true = some false) :
    Verified :=
  ⟨f, decl, parsed, one, b, _, shape, linked, mono, name, arity,
    (computed _ _ _ _ _ _ pos).mpr rfl, fun h => Bool.false_ne_true ((computed _ _ _ _ _ _ neg).mp h)⟩

private theorem ok_get {α : Type _} (s : Elaboration.Check α) (h : s.toOption.isSome) :
    s = .ok (s.toOption.get h) := by
  cases s with
  | error => cases h
  | ok => rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
public theorem verified : Verified := by
  have parsed : Surface.parseFileNamed "pairs.lem" source = Surface.parseFileNamed "pairs.lem" source := rfl
  conv at parsed => rhs; cbv
  refine transfer parsed rfl (ok_get _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Silmaril.Logic.Lem.ToIsabelle.ParsedRelation.Proofs
