module
import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms
meta import Silmaril.Logic.Lem.Surface.Parser.Certificate.Thms
meta import Lean

/-! # Untrusted traces and mutations of the located candidate -/

namespace Silmaril.Logic.Lem.Surface.Parser.Certificate.Tests

private def nested :=
  "module A = struct module B = struct class inline (C 'a) val ~{hol} f [`z`] : 'a -> bool end;; end end"

private def steps :=
  [0,0,1,0,0,0,0,1,0,0,0,0,0,0,1,0,22,0,0,0,0,260,261,0,266,0,1,0,0,0,0,0,25,33,
   36,38,0,0,1,20,19,26,33,36,38,39,40,257,258,0,331,0,372,375,0,324,371,375,0,324,371,375,0,376]

-- Keep input bytes, outer structure and positions fixed. Alter one field
-- at a time, two modules deep, without sending the candidate to the parser.
private def mutations : Bool := Id.run do
  let some w := decode steps | return false
  let .ok selected := parseCertified "nested.lem" nested | return false
  let f := selected.val
  let [⟨s,.moduleDef a [⟨t,.moduleDef b [⟨u,.classDef true c p [m]⟩]⟩]⟩] := f.decls | return false
  let .arrow x y := m.ty.val | return false
  let candidate (i : Bool) (method : Method) : File :=
    {f with decls := [⟨s,.moduleDef a [⟨t,.moduleDef b [⟨u,.classDef i c p [method]⟩]⟩]⟩]}
  let pos := m.name.span.start
  let moved := {m.name with span := {m.name.span with start := {pos with column := pos.column + 1}}}
  return check w (candidate true m) && !check w (candidate false m) &&
    !check w (candidate true {m with ascii := none}) &&
    !check w (candidate true {m with targets := .only [.hol]}) &&
    !check w (candidate true {m with ty := ⟨m.ty.span,.arrow y x⟩}) &&
    !check w (candidate true {m with name := moved}) &&
    !check w {f with source := nested.replace "bool" "unit"} &&
    !check w {f with source := nested ++ " type extra"} &&
    !check w {f with source := nested ++ " (*"} &&
    !check w {f with filename := "other.lem"}

#guard mutations

private def derives (source : String) (trace : List Nat) : Bool :=
  (do
    let ts ← (Lexer.tokenize "" source).toOption
    reconstruct ts (← decode trace)).isSome

#guard derives nested steps
#guard !derives nested (steps.replace 266 265) -- same arity, wrong terminal
#guard !derives nested (steps.replace 33 39)   -- same arity, wrong nonterminal
#guard !derives nested (steps.dropLast)
#guard !derives nested (steps ++ [0])
#guard !derives nested [376]
#guard !derives nested [377]
#guard !derives (nested.replace "module B" "module b") steps
#guard !derives (nested.replace "hol" "bad") steps

private def star :=
  [0,263,0,0,0,9,20,19,0,1,20,19,62,73,78,79,195,0,0,50,103,115,122,129,133,139,145,
   149,155,167,171,175,180,206,311,323,371,375,0,376]

#guard derives "let ( * ) x = 01" star
#guard !derives "let (  * ) x = 01" star
#guard !derives "let ( * ) x = 0x1" star
#guard (do
  let w ← decode star
  let f ← parse "" "let ( * ) x = 01" w
  return !check w {f with source := "let ( * ) x = 02"}) = some true

-- Rule 286 has an empty RHS. The grammar permits the reduction before
-- Let_, but ocamlyacc shifts. The ordinary parser expects an 'in' here.
private def conflict := "declare hol target_rep function f = let x = true"
private def reduceFirst :=
  [0,0,260,0,0,268,0,1,20,19,291,0,286,301,335,0,263,0,1,20,19,62,77,79,195,0,0,48,103,
   115,122,129,133,139,145,149,155,167,171,175,180,206,311,323,371,373,375,0,376]

#guard (parseCertified "" conflict).toOption.isNone
#guard derives conflict reduceFirst
#guard (parseFileNamed "" conflict).toOption.isNone
#guard ((decode reduceFirst).bind (parse "" conflict)).isNone

run_elab do
  for n in [``replay_sound, ``replay_exists_iff, ``Builds.generates, ``Generates.bounds,
      ``reconstruct_iff, ``check_iff, ``check_exists_iff, ``check_decls_iff, ``parse_iff,
      ``parse_exists_iff, ``parse_unique, ``Builds.append, ``extent_eq, ``name_builds,
      ``path_builds, ``type_builds, ``length_builds, ``ty_certificate, ``Item.moduleDef,
      ``parseFileNamed_selected_iff, ``parseCertified, ``parseCertified_erase, ``parse_certificate_iff,
      ``parseFileNamed_builds, ``selected_iff, ``no_unit_token,
      ``scheme_builds, ``typeDef_builds, ``targets_builds, ``pattern_builds, ``expr_builds,
      ``field_builds, ``Item.ofProgram, ``program_builds, ``Item.ofModule, ``Item.spec, ``file_builds, ``parse_of_items, ``module_fragment_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Surface.Parser.Certificate.Tests
