module

public import Silmaril.Logic.Lem.CrossTarget.Alternatives.Defs
import Silmaril.Proofs.Logic.Lem.CrossTarget.Alternatives

/-! # Recheck a body without selecting or installing it -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration
attribute [local instance] Elaboration.instDecidableEqSpan

variable {ss : Sources} {t : Surface.Target}

theorem declarations_mem {inputs f n path bs x} (hf : f ∈ inputs) (hn : moduleName f = some n)
    (src : BlockIn [n] f.decls path bs) (m : x ∈ bs) : (path, x) ∈ declarations inputs :=
  Proofs.source_mem hf hn src m

theorem fileSpecs_mem {t reg w fs out v} (c : Files t reg w fs out v) {a : SpecSite}
    (m : a ∈ fileSpecs c) : a.job ∈ c.jobs ∧ Nonempty (Extension w a.before) ∧ Nonempty (Extension a.before v) :=
  Proofs.file_sites c m

namespace Spine

/-- Look only at a live specification directly before this occurrence.
Return the linker's own diagnostic when the type or RHS does not check. -/
def checkOtherBody (d : Spine t ss) (k : Key) (l : Surface.Span) (rhs : Surface.Expr)
    (fuel := 512) : Check (OtherBody d k l rhs) :=
  let attempt (site : {a // a ∈ fileSpecs d.development.files}) : Option (Check (OtherBody d k l rhs)) :=
    let a := site.val
    if ok : a.key = k ∧ a.name.val ∈ a.publication.values ∧
        (a.scope.remaining[1]?).map (fun (x : Surface.Decl) => x.span) = some l then
      some do
        let ns := a.scope.visible
        let w := a.before
        let ⟨⟨sig, valid⟩⟩ ← (signatureIn ns fuel a.spec).map ULift.up
        if h : a.fresh ∧ (atSpan d.source.inputs l).length = 1 then
          if ty : TupleShape.clear sig.result ∧ profile d.development.world k = some (.value sig.scheme) then
            have ext := (fileSpecs_mem d.development.files site.property).2.1
            have hr : w.rules = some d.policy := ext.elim fun e => e.rules_eq
            have hd : w.types = d.types := ext.elim fun e => e.types_eq
            let ⟨body⟩ ← (checkBodyGroup fuel w (d.hooks.runGroup w hr hd) ns sig rhs).map ULift.up
            return ⟨a, site.property, ok.1, ok.2.1, h.1, h.2, ok.2.2, sig, valid, ty.1, body, ty.2⟩
          else reject l "expected one unambiguous plain scheme at the val and the final symbol"
        else reject l "shadowed spelling or ambiguous declaration location"
    else none
  ((fileSpecs d.development.files).attach.findSome? attempt).getD (reject l "expected an immediately preceding live val")

abbrev OtherPair (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key)
    (l : Surface.Span) (rhs : Surface.Expr) :=
  {p : OtherBody h k l rhs × OtherBody i k l rhs // p.1.sig.scheme = p.2.sig.scheme}

def checkOtherPair (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key)
    (l : Surface.Span) (rhs : Surface.Expr) : Check (OtherPair h i k l rhs) := do
  let a ← (checkOtherBody h k l rhs).mapError fun e => {e with message := "HOL4: " ++ e.message}
  let b ← (checkOtherBody i k l rhs).mapError fun e => {e with message := "Isabelle/HOL: " ++ e.message}
  if e : a.sig.scheme = b.sig.scheme then return ⟨(a, b), e⟩
  else reject l "different specification types on HOL4 and Isabelle/HOL"

def otherPair? (h : Spine .hol ss) (i : Spine .isabelle ss) (k : Key)
    (l : Surface.Span) (rhs : Surface.Expr) : Option (OtherPair h i k l rhs) :=
  (checkOtherPair h i k l rhs).toOption

end Spine

abbrev checkOtherBody (d : Standard.Linked t ss) := Spine.checkOtherBody (Spine.standard d)
abbrev OtherPair (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.OtherPair (Spine.standard h) (Spine.standard i)

abbrev checkOtherPair (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.checkOtherPair (Spine.standard h) (Spine.standard i)

abbrev otherPair? (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.otherPair? (Spine.standard h) (Spine.standard i)

def covered (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) : Key × Surface.Decl → Bool
  | (k, ⟨l, .value (.plain ts b)⟩) =>
    selected .hol ts || selected .isabelle ts ||
      (bindingRhs b).any fun (x, rhs) => (otherPair? h i (k ++ [x.val]) l rhs).isSome
  | (_, ⟨_, .value (.recursive ts _)⟩) => selected .hol ts || selected .isabelle ts
  | _ => true

def checkCoverage (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (p : Key × Surface.Decl) : Check (PLift (covered h i p)) :=
  if ok : covered h i p then .ok ⟨ok⟩
  else
    let names := (sites p.1 p.2).map Site.key
    let msg := s!"ordinary body selected by neither HOL4 nor Isabelle/HOL: {repr names}"
    match p.2.val with
    | .value (.plain _ b) =>
      match bindingRhs b with
      | some (x, rhs) =>
        match checkOtherPair h i (p.1 ++ [x.val]) p.2.span rhs with
        | .error e => .error {e with message := msg ++ ". " ++ e.message}
        | .ok _ => reject p.2.span msg
      | none => reject p.2.span msg
    | _ => reject p.2.span msg

end Silmaril.Logic.Lem.CrossTarget
