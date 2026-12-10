module

public import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Regression policy for lexical effects and checked declaration premises -/

namespace Silmaril.Logic.Lem.Elaboration.JobTests
open Core

public abbrev boolSig : Signature := ⟨[], .bool⟩

public inductive Effect (s : Scope) : Surface.DeclNode → Publication → Prop where
  | spec {n ascii ty sig} : SpecifiesIn s.visible ty sig →
      Effect s (.spec n ascii ty) {pending := some (n.val, ascii, sig)}
  | alias {ts path name k} : s.visible.Resolves (components path) k →
      Effect s (.directive (.asciiRep ts .function path name)) {aliases := [(name, k)], subjects := [k]}

private def effect (s : Scope) (d : Surface.DeclNode) :
    Option (Check {p // Effect s d p}) :=
  match d with
  | .spec n ascii ty => some <| do
    let ⟨sig, h⟩ ← signatureIn s.visible 100 ty
    return ⟨{pending := some (n.val, ascii, sig)}, .spec h⟩
  | .directive (.asciiRep _ .function path name) => some <| do
    let ⟨k, hk⟩ ← s.visible.resolve path.root.span (components path)
    return ⟨{aliases := [(name, k)], subjects := [k]}, .alias hk⟩
  | _ => none

@[expose] public def rules : Rules where
  target := .hol
  Note := Key × Publication
  declaration w s d p v := Effect s d.val p ∧ w.frag = v.frag ∧ HEq w.runtime v.runtime
  declarationStep w s d p v cs :=
    ∃ ts b x rhs, ∃ (t : ClosedBool w.frag) (c : v.frag.Const boolSig.scheme),
      d.val = .value (.inline ts b) ∧ bindingRhs b = some (x, rhs) ∧
      p = {values := [x.val]} ∧ cs = [⟨s.visible, [], [], Fin.elim0, rhs.val, .bool, t⟩] ∧
      v.lookup (s.key x.val) = some ⟨_, c⟩ ∧
      v.runtime _ c Fin.elim0 = @Term.value _ w.types _ _ w.runtime t Fin.elim0

private def declarations : Adapter rules TypeModel.unit := fun _ i => {
  plan _ s d :=
    match d.val with
    | .value (.inline _ b) => (bindingRhs b).map fun (x, _) => .ok {values := [x.val]}
    | _ => (effect s d.val).map (·.map Subtype.val)
  install w hr _ s d p _ := (effect s d.val).map fun checked => checked.bind fun ⟨q, h⟩ => do
    if hp : q = p then
      let f := Extension.note w (i.note hr (s.path, p))
      return ⟨_, f, _, hr, i.rules.2.2.1 _ _ _ _ _ ⟨hp ▸ h, rfl, HEq.rfl⟩⟩
    else reject d.span "inconsistent lexical effect"
  installStep w hr _ s d p go :=
    match hd : d.val with
    | .value (.inline ts b) =>
      match hb : bindingRhs b with
      | none => none
      | some (x, rhs) => some <|
        ((go [] [] Fin.elim0 rhs (some .bool)).bind (requireType rhs.span .bool)).bind fun term => do
        if hp : p = {values := [x.val]} then
          if fresh : w.lookup (s.key x.val) = none then
            let f := Extension.add w (s.key x.val) boolSig.scheme term.term fresh
            let cs := [term.declPremise]
            let rule := i.declarationStep w.frame s d p (w.extend (s.key x.val) boolSig.scheme term.term).frame cs
              ⟨ts, b, x, rhs, term.term, .inr .fresh, hd, hb, hp, rfl,
                by simp [World.frame, World.extend], rfl⟩
            return Installation.step f hr cs rule (by simpa [cs, DeclPremise.Lowered, Checked.declPremise] using term.lowers)
          else reject x.span "repeated definition"
        else reject x.span "inconsistent publication"
    | _ => none}

private def combined := declarations.combine (a := rules) (b := {target := .hol, Note := Nat})
  (fun _ _ => {}) rfl

private def sample : Sources :=
  [("b.lem", "import A declare ascii_rep function A.x = `orig`
      let x = false assert old : orig assert current : x"),
   ("a.lem", "val x [`same`] : bool let id x = x let inline x = id true assert a : same")]

private def works : Bool := Id.run do
  let .ok b := linkSourcesWith _ _ combined.hooks sample | return false
  let dev := b.development
  let w := dev.world
  let some t := w.frame.bodyAt ["A", "x"] | return false
  let value : Bool := if he : t.scheme = boolSig.scheme then
    let expansion : Body w.frag boolSig.scheme := he ▸ t.term
    @Term.value _ w.types _ _ w.runtime expansion Fin.elim0
    else false
  let part := Component.left (D := TypeModel.unit) (a := rules) (b := {target := .hol, Note := Nat}) rfl
  let notes := part.readNotes (w := w) dev.files.extension.rules_eq
  let some m := dev.exports.lookup "B" | return false
  return dev.claims.map Claim.run == [true, true, false] && value &&
    notes.map Prod.fst == [["B"], ["A"]] && (w.lookup ["B", "orig"]).isNone &&
    m.exports.values.lookup "orig" == some ["A", "x"] &&
    (m.exports.symbols.sources.lookup ["A", "x"]).isSome &&
    (m.exports.symbols.sources.lookup ["B", "A", "x"]).isNone

#guard works

private def fails (text why : String) : Bool :=
  match linkSourcesWith _ _ combined.hooks [("test.lem", text)] with
  | .error e => e.message.contains why
  | .ok _ => false

#guard fails "val missing : bool module N = struct let missing = true end" "no active definition"
#guard fails "val x : bool val x : bool let x = true" "publication"
#guard fails "let x = true declare ascii_rep function x = `other` let other = false" "ASCII alias"
#guard fails "val x : bool declare ascii_rep function x = `other` let x = true" "no preceding"
#guard fails "let inline bad = missing" "unbound value"
#guard fails "val x : nat let inline x = true" "declared signature"

private def root : Scope := {path := ["Test"], visible := .mk [] [] []}
private def reserved := root.install {typeReservations := ["C"]} (.types [])

#guard (reserved.visible.typeAt ["C"]).isNone
#guard !({types := [⟨["Test"], "C", 0, 0⟩]} : Publication).valid reserved
#guard !({subjects := [[]]} : Publication).valid root
#guard !({aliases := [("alias", ["Test", ""])]} : Publication).valid root
#guard !({values := ["x"], pending := some ("x", none, boolSig)} : Publication).valid root
#guard !({pending := some ("x", none, ⟨["a", "a"], .bool⟩)} : Publication).valid root
#guard !({typeReservations := ["C"], types := [⟨["Test"], "C", 0, 0⟩]} : Publication).valid root
#guard !({pending := some ("x", some "other", boolSig),
          aliases := [("other", ["A", "x"])]} : Publication).valid root
#guard !({aliases := [("bad", ["Private", "x"])]} : Publication).provided root .initial .initial

end Silmaril.Logic.Lem.Elaboration.JobTests
