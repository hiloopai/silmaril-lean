"""Certify the two rational projections on a dependency slice of the pinned sources."""

# Inclusive lines, in source order. Keep the original declarations, class
# instances, bodies and claims. The complete link runs separately.
SPANS = {
    "bool": [(15, 19)],
    "basic_classes": [(5, 5), (22, 25), (55, 55), (62, 63), (70, 73), (77, 78)],
    "num": [(10, 12), (33, 35), (43, 45), (72, 74), (137, 137), (150, 150), (184, 184),
            (587, 587), (593, 595), (647, 647), (653, 655), (1355, 1355), (1361, 1361),
            (1367, 1368), (1371, 1374), (1477, 1477), (1483, 1488), (1493, 1493),
            (1499, 1499), (2017, 2022)],
}

IMPORTS = """public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Directives.Linker.Output.Defs
import all Init.Data.String.Modify"""


def proof(lib, target):
    """Use the same closed fields as the full native certificate."""
    files = []
    for name, spans in SPANS.items():
        lines = (lib / (name + ".lem")).read_text().splitlines(True)
        text = "".join(line for first, last in spans for line in lines[first - 1:last])
        files.append(f'"{name}.lem" => r###"{text}"###')
    prover = "hol" if target == "hol" else "isabelle"
    selected = ",\n".join(files)
    agreement = "\n".join(paired(target, n, c) for n, c in [(28, "negative"), (29, "reduced")])
    if target == "hol":
        # Keep elaboration of the ground agreement statements from
        # normalizing the entire linked world and both open trees.
        agreement = ("attribute [local irreducible] d q28 q29 s28 s29 methods raw_negative raw_reduced\n"
                     + agreement)
    return f"""namespace Projection
open Shallow
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option Elab.async false
def files := lem_files% [{selected}]
noncomputable section

def d := lem_standard% files .{prover} with Standard.fullPredicates
theorem accepted : Standard.linkSources .{prover} _ (some Standard.fullPredicates) = .ok d :=
  files.standardWith_ok (by decide +kernel)

def q28 := namedClaim d.development Claim.negative.key (by lem_rfl)
def q29 := namedClaim d.development Claim.reduced.key (by lem_rfl)
def s28 := (Source.shape? d .negative q28).get (by lem_rfl)
def s29 := (Source.shape? d .reduced q29).get (by lem_rfl)
def methods := (Source.methods? d s28).get (by lem_rfl)
def fromInt := (Source.unary? d Source.I s29.right).get (by lem_rfl)

def paired28 : Paired d .negative fields_claim_rational_test28 :=
  ⟨q28,s28.recover methods (by lem_rfl) (by lem_rfl) (by lem_rfl),by lem_rfl⟩

def paired29 : Paired d .reduced fields_claim_rational_test29 :=
  ⟨q29,s29.recover methods (by lem_rfl) (by lem_rfl) ⟨fromInt,by lem_rfl,by lem_rfl⟩,by lem_rfl⟩

theorem named : q28.Holds ∧ q29.Holds := ⟨paired28.source.holds,paired29.source.holds⟩

{agreement}
end
end Projection"""


def paired(target, n, claim):
    row = f"row_rational_test{n}"
    if target == "hol":
        return f"""theorem agrees{n} (m : Joint.Hol.Meaning) (h : Joint.Hol.Supports m) :
    raw_{claim}.term.lower.closed ((Joint.Hol.kernel m).restrict Joint.Hol.signature) Rat.num denominator =
        Joint.original q{n}.claim ∧
      {row}.read.lower.closed ((Joint.Hol.kernel m).restrict Joint.Hol.signature) =
        Joint.original q{n}.claim :=
  raw_{claim}.instantiated paired{n} {row}.read h
"""
    return f"""theorem agrees{n} {{rows}} {{N : (Joint.Slots.room.{{0}} rows).Mod}} (h : Joint.Slots.Aligned N)
    (hit : {row}.val ∈ rows) {{v}} (e : {row}.val.term? true .bool = some v) :
    Silmaril.Logic.Isabelle.Pure.Valid N.obj.as (Joint.Slots.sentence hit e) ↔ Joint.original q{n}.claim = true :=
  Joint.Slots.source_iff (.projection paired{n}) q{n} h hit e
"""
