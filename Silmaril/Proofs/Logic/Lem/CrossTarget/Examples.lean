module

public import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
public import Silmaril.Logic.Lem.CrossTarget.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

namespace Silmaril.Logic.Lem.CrossTarget.Examples.Proofs
open scoped Shallow

private def h : Standard.Linked .hol sources := lem_standard% parsed .hol
private def i : Standard.Linked .isabelle sources := lem_standard% parsed .isabelle
private def cert := Shallow.success (compare h i true) (by decide +kernel)

private def both : Linked sources true := ⟨h, i, cert.val.down⟩

private theorem both_ok : linkSources sources true = .ok both :=
  (linkSources_iff both).mpr ⟨parsed.standard_ok _, parsed.standard_ok _⟩

public theorem linked : ∃ d, linkSources sources true = .ok d ∧
    observations d.hol = [(["Branch", "probe"], true), (["Branch", "stable"], true)] ∧
    observations d.isa = [(["Branch", "probe"], false), (["Branch", "stable"], true)] :=
  ⟨both, both_ok, by lem_rfl, by lem_rfl⟩

private def holFlag := lem_export% both.hol.development ["Branch", "flag"] ⟨0, .bool⟩
private def isaFlag := lem_export% both.isa.development ["Branch", "flag"] ⟨0, .bool⟩

public theorem flag : ∃ d, linkSources sources true = .ok d ∧
    ∃ (h : Shallow.Value d.hol.development ["Branch", "flag"] ⟨0, .bool⟩)
      (i : Shallow.Value d.isa.development ["Branch", "flag"] ⟨0, .bool⟩),
      h.key = ["Branch", "flag"] ∧ i.key = h.key ∧
        h.apply Fin.elim0 = true ∧ i.apply Fin.elim0 = false := by
  refine ⟨both, both_ok, ?_⟩
  exact ⟨holFlag, isaFlag, by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

namespace Common

open Core Elaboration
open Directives.Linker (compareBodiesWith)

-- Elaborate the dependent comparison once, before reducing either linked world.
private def matchesData {w : World} (c : Claim w) (t : ClosedBool Data.fragment) : Bool :=
  (compareBodiesWith w.symbolEq (s := ⟨0, .bool⟩) c.term (t.map w.data)).isSome

private theorem data_checked {ss m} (d : Linked ss m)
    (e : (world d.hol).types = (world d.isa).types)
    (a : Claim (world d.hol)) (b : Claim (world d.isa)) (t : ClosedBool Data.fragment)
    (left : matchesData a t) (right : matchesData b t) : a.run = b.run := by
  unfold matchesData at left right
  have hom : ∀ (w : World) {r D} (hr : w.rules = some r) (hd : w.types = D),
      @Pattern.Includes.hom D _ _ _ _ (w.dataIncludes hr hd) = w.data := by intros w r D hr hd; cases hd; rfl
  refine run_checked e rfl a b (@Data.model (world d.isa).types)
    ((world d.hol).dataIncludes d.hol.development.files.extension.rules_eq e)
    ((world d.isa).dataIncludes d.isa.development.files.extension.rules_eq rfl) t ?_ ?_
  · rwa [hom (world d.hol) d.hol.development.files.extension.rules_eq e]
  · exact right

private def cond : ClosedBool Data.fragment :=
  .app (.app (.app (Data.cond .bool) (.bool true)) (.bool true)) (.bool false)

private def h : Standard.Linked .hol shared := lem_standard% common .hol
private def i : Standard.Linked .isabelle shared := lem_standard% common .isabelle
private def cert := Shallow.success (compare h i true) (by decide +kernel)
private def pair : Linked shared true := ⟨h, i, cert.val.down⟩
private theorem ok : linkSources shared true = .ok pair :=
  (linkSources_iff pair).mpr ⟨common.standard_ok _, common.standard_ok _⟩

private def a := pair.hol.development.claims[0]'(by decide +kernel)
private def b := pair.isa.development.claims[0]'(by decide +kernel)
set_option maxRecDepth 8192 in
private theorem carriers : (world pair.hol).types = (world pair.isa).types :=
  ((pair.typesEq? ok).get (by decide +kernel)).down

set_option maxRecDepth 8192 in
private theorem ca : matchesData a cond := by decide +kernel
set_option maxRecDepth 8192 in
private theorem cb : matchesData b cond := by decide +kernel

private theorem am : a ∈ pair.hol.development.claims := List.getElem_mem (l := pair.hol.development.claims) (n := 0) _
private theorem bm : b ∈ pair.isa.development.claims := List.getElem_mem (l := pair.isa.development.claims) (n := 0) _

public theorem checked :
    ∃ d, linkSources shared true = .ok d ∧
    ∃ a ∈ d.hol.development.claims, ∃ b ∈ d.isa.development.claims,
      a.key = ["Common", "left"] ∧ b.key = ["Common", "right"] ∧ a.run = b.run := by
  refine ⟨pair, ok, a, am, b, bm, by lem_rfl, by lem_rfl, ?_⟩
  exact data_checked pair carriers a b cond ca cb

end Common

namespace Kept

set_option maxRecDepth 8192
private def h : Standard.Linked .hol keptSources := lem_standard% kept .hol
private def i : Standard.Linked .isabelle keptSources := lem_standard% kept .isabelle
private def pair : Linked keptSources true :=
  ⟨h, i, (Shallow.success (compare h i true) (by decide +kernel)).val.down⟩
private theorem ok : linkSources keptSources true = .ok pair :=
  (linkSources_iff pair).mpr ⟨kept.standard_ok _, kept.standard_ok _⟩

public theorem checks :
    ∃ d, linkSources keptSources true = .ok d ∧
    observations d.hol = [(["Kept", "probe"], true)] ∧
    observations d.isa = [(["Kept", "probe"], false)] ∧
    (d.checkFinal ["Kept", "pick"]).isOk :=
  ⟨pair, ok, by lem_rfl, by lem_rfl, by decide +kernel⟩

end Kept

namespace Hidden

set_option maxRecDepth 8192
private def h : Standard.Linked .hol hiddenSources := lem_standard% hidden .hol
private def i : Standard.Linked .isabelle hiddenSources := lem_standard% hidden .isabelle
private def pair : Linked hiddenSources true :=
  ⟨h, i, (Shallow.success (compare h i true) (by decide +kernel)).val.down⟩
private theorem ok : linkSources hiddenSources true = .ok pair :=
  (linkSources_iff pair).mpr ⟨hidden.standard_ok _, hidden.standard_ok _⟩

public theorem conflict :
    ∃ d, linkSources hiddenSources true = .ok d ∧
    observations d.hol = [(["Client", "test"], true)] ∧
    observations d.isa = [(["Client", "test"], true)] ∧
    (replay d.hol ["Client", "answer"]).toOption.bind Replay.boolean? = some false ∧
    (replay d.isa ["Client", "answer"]).toOption.bind Replay.boolean? = some false ∧
    (d.checkFinal ["Client", "answer"]).isOk = false :=
  ⟨pair, ok, by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl, by decide +kernel⟩

end Hidden

namespace Chain

set_option maxRecDepth 8192
private def h : Standard.Linked .hol agreeSources := lem_standard% agree .hol
private def i : Standard.Linked .isabelle agreeSources := lem_standard% agree .isabelle
private def pair : Linked agreeSources true :=
  ⟨h, i, (Shallow.success (compare h i true) (by decide +kernel)).val.down⟩
private theorem ok : linkSources agreeSources true = .ok pair :=
  (linkSources_iff pair).mpr ⟨agree.standard_ok _, agree.standard_ok _⟩
private theorem carriers : (world pair.hol).types = (world pair.isa).types :=
  ((pair.typesEq? ok).get (by decide +kernel)).down

private def x := lem_export% pair.hol.development ["Agree", "twice"] ⟨1, .arr (.param 0) (.param 0)⟩
private def y := lem_export% pair.isa.development ["Agree", "twice"] ⟨1, .arr (.param 0) (.param 0)⟩
private def p := Shallow.namedClaim pair.hol.development ["Agree", "probe"] (by decide +kernel)
private def q := Shallow.namedClaim pair.isa.development ["Agree", "probe"] (by decide +kernel)
private def chain := (pair.agreement? carriers [["Agree", "ident"], ["Agree", "twice"]]).get (by decide +kernel)

public theorem checks : ∃ d, linkSources agreeSources true = .ok d ∧
    ∃ (x : Shallow.Value d.hol.development ["Agree", "twice"] ⟨1, .arr (.param 0) (.param 0)⟩)
      (y : Shallow.Value d.isa.development ["Agree", "twice"] ⟨1, .arr (.param 0) (.param 0)⟩)
      (p : Shallow.NamedClaim d.hol.development ["Agree", "probe"])
      (q : Shallow.NamedClaim d.isa.development ["Agree", "probe"])
      (types : (world d.hol).types = (world d.isa).types),
      HEq x.apply y.apply ∧ p.claim.run = q.claim.run ∧
      (d.agreement? types [["Agree", "twice"]]).isNone ∧
      (d.agreement? types [["Agree", "flag"]]).isNone :=
  ⟨pair, ok, x, y, p, q, carriers, ((chain.property.value? x y).get (by decide +kernel)).down,
    ((chain.property.claim? p.claim q.claim).get (by decide +kernel)).down, by decide +kernel, by decide +kernel⟩

end Chain

end Silmaril.Logic.Lem.CrossTarget.Examples.Proofs
