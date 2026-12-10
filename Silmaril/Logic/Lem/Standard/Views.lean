module

public import Silmaril.Logic.Lem.Standard.Carriers
public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Resolver
public import Silmaril.Logic.Lem.Numeric.Adapter.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Sugar.Adapter.Standard

/-! # The same pattern views in cases, bindings and collection generators -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard

open Core Elaboration

variable {t : Surface.Target} (p : Prepared t)

/-- Require both primitive interpretations in the actual preceding frame. -/
structure Views (f : Frame) where
  data : Datatype.Adapter.Views p.groups f
  vectors : Pattern.Linker.ImportAt f (Numeric.Vector.model p.types)

def vectorInfo {f : Frame} (v : Pattern.Linker.ImportAt f (Numeric.Vector.model p.types))
    (obs : @Pattern.Observations f.types) {n : Nat} (a : Ty n) :
    Option (@Pattern.VectorInfo f.types obs _ _ f.runtime a) := by
  obtain ⟨D, symbols⟩ := v
  cases f
  cases D
  letI := obs
  exact Numeric.Vector.info? symbols a

def Views.extend {p : Prepared t} {f : Frame} (v : Views p f) (ns : Namespace) {n : Nat}
    (r : @Pattern.Resolver f.types v.data.observations _ f.runtime n) :
    @Pattern.Resolver f.types v.data.observations _ f.runtime n :=
  letI := f.types
  letI := v.data.observations
  { v.data.covered ns r with vector? := vectorInfo p v.vectors v.data.observations }

def Prepared.patterns : Pattern.Linker.Profile where
  Evidence := Views p
  observations v := v.data.observations
  extend v ns _ := v.extend ns

def Prepared.sugar : Sugar.Adapter.Profile where
  views f obs := {v : Views p f // v.data.observations = obs}
  resolver f ns ps k :=
    let r := Sugar.Adapter.defaultResolver f ns ps k
    match k.views? with
    | none => r
    | some ⟨v, h⟩ => h ▸ v.extend ns (h.symm ▸ r)

def Prepared.viewRules : Rules :=
  (p.groups.rules t).union (Numeric.Adapter.rules t p.types) rfl

def Prepared.views {r : Rules} (i : Component p.viewRules r p.types)
    (w : World) (hr : w.rules = some r) (hd : w.types = p.types) : Views p w.frame :=
  have eq : (p.groups.rules t).target = (Numeric.Adapter.rules t p.types).target := rfl
  let v := (Component.right eq).trans i
  let h := hd.trans p.vectors.symm
  let op := Numeric.Adapter.operations (cast (congrArg (Component (Numeric.Adapter.rules t p.types) r) p.vectors.symm) v) hr h
  ⟨p.groups.views ((Component.left eq).trans i) w hr hd, ⟨h, op.vec⟩⟩

def Prepared.syntaxRules :=
  (p.viewRules.union (Pattern.Linker.rulesWith p.patterns t p.types) rfl).union
    (Sugar.Adapter.standardRules t p.sets p.sugar) rfl

/-- Compose the symbol maps without evaluating the interpretation of the
quantifier. The reduct equation is needed only in the proof. -/
def fullThrough {D : TypeModel} {F G} {M : @Model D F} {N : @Model D G}
    (i : @Pattern.Includes D _ _ M N) (q : @Sugar.Full D _ N) : @Sugar.Full D _ M :=
  ⟨q.hom.comp i.hom, (includeThrough i q).agrees⟩

/-- Both consumers see the same nominal observations and vector operators.
The enclosing component supplies their reference inclusions after every import. -/
def Prepared.viewHooks (a : Adapter p.viewRules p.types) {r}
    (i : Component p.syntaxRules r p.types) (full : Option (@Sugar.Full p.types _ (r.basis p.types).reference)) :
    Hooks (some r) p.types :=
  let patterns := Pattern.Linker.attach a p.patterns (fun j => p.views j)
  let eq₁ : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns t p.types).target := rfl
  let eq₂ : (p.viewRules.union _ eq₁).target = (Sugar.Adapter.standardRules t p.sets p.sugar).target := rfl
  let casesPart := (Component.left eq₂).trans i
  let collections := (Component.right eq₂).trans i
  (patterns r casesPart).orElse (Sugar.Adapter.hooks (p := p.sugar) (target := t) collections.rules fun w hr hd =>
    let v := p.views ((Component.left eq₁).trans casesPart) w hr hd
    let seed := includeThrough (collections.includes hr hd) (Basis.onSelf (Sugar.Adapter.seedModel p.sets))
    let k := Sugar.Adapter.worldKit (views := p.sugar.views) w hr hd p.sets seed
      (full.map (fullThrough (w.includes hr hd)))
    some {k with observations := v.data.observations, views? := some ⟨v, rfl⟩})

def Prepared.withViews (a : Adapter p.viewRules p.types) : Adapter p.syntaxRules p.types :=
  fun _ i => p.viewHooks a i none

end Silmaril.Logic.Lem.Standard
