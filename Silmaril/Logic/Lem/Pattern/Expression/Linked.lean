module

public import Silmaril.Logic.Lem.Pattern.Expression.Thms
public import Silmaril.Logic.Lem.Elaboration.Thms

/-! # Pattern definitions over the shared Lem source linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern

open Core

variable {I : TypeModel} {O : @Observations I} {F G H : Fragment}
  {M : Model F} {N : Model G} {P : Model H}

/-- Transport library evidence along an interpretation-preserving embedding. -/
def Includes.trans (a : Includes M N) (b : Includes N P) : Includes M P :=
  ⟨b.hom.comp a.hom, (congrArg (Model.reduct b.hom) a.agrees).trans b.agrees⟩

namespace Expression

open Elaboration (World Extension Namespace Key Signature reject)

/-- Reuse all canonical symbols of an ordinary linked world. Pattern primitives
are private and introduce no visible names. -/
def withPatterns (w : World) : World where
  frag := w.frag.sum Primitives.fragment
  data := w.data.comp Hom.left
  lists := w.lists.comp Hom.left
  lookup k := (w.lookup k).map (Elaboration.Entry.map Hom.left)
  model := fun [_] => w.model.sum Primitives.model

variable {w v : World}

def imports (e : Extension w v) : Includes (@v.model I) w.model :=
  ⟨e.hom, e.reduct⟩

/-- Instantiate with `dev.files.extension` and the extensions since adding
the pattern library. The namespace is the one frozen by the source layout. -/
def linked (before : Extension World.initial w) (after : Extension (withPatterns w) v)
    (ns : Namespace) (ps : List String) (fuel : Nat) : Context (O := O) (@v.model I) ps.length :=
  let lib := (imports after).trans ((⟨Hom.left, rfl⟩ : Includes (@(withPatterns w).model I)
    w.model).trans (imports before))
  { resolver := {
      data := lib.trans ⟨Hom.left, rfl⟩
      primitives := (imports after).trans ⟨Hom.right, rfl⟩
      annotation? := fun ty => (Elaboration.lowerType ps fuel ty).toOption.map (·.val) }
    lists := lib.trans ⟨Hom.right, rfl⟩
    ns := ns
    lookup := v.lookup }

/-- A closed, checked, fresh definition ready for the existing world extension. -/
structure Definition (w : World) (key : Key) (spec : Option Signature) where
  sig : Signature
  body : Elaboration.Body w.frag sig.scheme
  agreement : Elaboration.Agrees spec sig
  fresh : w.lookup key = none

variable {key : Key} {spec : Option Signature}

def Definition.world (d : Definition w key spec) : World :=
  w.extend key d.sig.scheme d.body

def Definition.extension (d : Definition w key spec) : Extension w d.world :=
  .add w key d.sig.scheme d.body d.fresh

/-- Use the four fields of `Elaboration.Job.definition`. Without a signature
this entry point synthesizes a monomorphic result. -/
def definition (before : Extension World.initial w) (after : Extension (withPatterns w) v)
    (fuel : Nat) (key : Key) (ns : Namespace) (spec : Option Signature) (rhs : Surface.Expr) :
    Result {d : Definition v key spec //
      (linked (I := I) (O := O) before after ns d.sig.params fuel).synth fuel [] rhs
        (if spec.isSome then some d.sig.result else none) = .ok ⟨d.sig.result, d.body⟩} :=
  if fresh : v.lookup key = none then
    match spec with
    | some sig =>
      let c := linked (I := I) (O := O) before after ns sig.params fuel
      match h : c.check fuel sig.result [] rhs with
      | .error e => .error e
      | .ok t => .ok ⟨⟨sig, t, rfl, fresh⟩, Context.check_synth h⟩
    | none =>
      let c := linked (I := I) (O := O) before after ns [] fuel
      match h : c.synth fuel [] rhs none with
      | .error e => .error e
      | .ok ⟨a, t⟩ => .ok ⟨⟨⟨[], a⟩, t, rfl, fresh⟩, h⟩
  else reject rhs.span "definition key already installed"

theorem Definition.denotes (d : Definition w key spec) (e : Extension d.world v) :
    ∃ c : v.frag.Const d.sig.scheme, v.lookup key = some ⟨d.sig.scheme, c⟩ ∧
      ∀ δ, @v.model I _ c δ = d.body.value w.model δ := by
  refine ⟨e.hom _ (.inr .fresh), e.lookup (c := ⟨_, .inr .fresh⟩) (by simp [world, World.extend]), ?_⟩
  exact fun δ => congrFun (congrFun (congrFun (e.reduct (D := I)) _) (.inr .fresh)) δ

end Expression
end Silmaril.Logic.Lem.Pattern
