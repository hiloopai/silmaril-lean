module

public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Code
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Value
public import Silmaril.Logic.Lem.Sugar.Source.Meaning.Operations
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

import Silmaril.Proofs.Logic.Lem.Sugar.Source.Meaning.Licensing
import Silmaril.Proofs.Logic.Lem.Sugar.Source.Meaning.Observed
import Silmaril.Proofs.Logic.Lem.Sugar.Source.Meaning.Value

/-! # Composition and exact recovery of original sugar steps -/

public section
namespace Silmaril.Logic.Lem.Sugar.Source.Meaning
open Core Pattern Reconstruction.Expression
open Elaboration (Frame Premise World Namespace Rules)

section
variable {ps : List String} {n : Nat} {qs : Fin n → Site ps} {l : Locals ps.length}
  {a b : Ty ps.length} {src : Surface.ExprNode} {T : TypeModel} [O : @Observations T]
  {F : Fragment} {M : Model F} {R : Config M ps.length} {cs : Terms F qs} {C : Child F ps.length}

/-- Equivalence at the source rule, even when the premise list reuses or
reorders children. The finite holes select exactly the terms admitted by C. -/
theorem form_iff {x : Expr M l a}
    (used : ∀ l e a t, C l e a t ↔ ∃ u : Use qs l e a, u.term cs = t) :
    (∃ tag : Form qs R l src a, tag.fill cs = x) ↔ Adapter.handles src = true ∧ From R C l src x :=
  ⟨fun ⟨tag, h⟩ => h ▸ Proofs.correspondence (fun u => (used ..).mpr ⟨u, rfl⟩) tag,
    fun ⟨ok, h⟩ => Proofs.recover (fun hx => (used ..).mp hx) ok h⟩

theorem onMatch_hit (δ : TyEnv ps.length) (p : Pat M a) (ρ : Env δ l.ctx) (x : Val δ a)
    (next : Env δ (p.scope l).ctx → Val δ b) (miss : Val δ b)
    {σ : Env δ (p.scope l).ctx} (h : p.Matches δ x l ρ σ) :
    onMatch δ p ρ x next miss = next σ :=
  Proofs.onMatch_hit δ p ρ x next miss h

theorem onMatch_miss (δ : TyEnv ps.length) (p : Pat M a) (ρ : Env δ l.ctx) (x : Val δ a)
    (next : Env δ (p.scope l).ctx → Val δ b) (miss : Val δ b)
    (h : ¬ ∃ σ, p.Matches δ x l ρ σ) : onMatch δ p ρ x next miss = miss := by
  rw [onMatch, dite_eq_right h]

/-- Children, bind and explicit completion may vary. At each encountered
tag, compare only its fixed operations on temporary variables. -/
theorem realizesIn (R : Config M ps.length) (N : Model F) (δ : TyEnv ps.length)
    (library : LibraryAt R.library N) :
    Realizes N δ (code R) (agrees R N δ) (valueIn R N δ) :=
  Proofs.realizesIn δ library

/-- All operation laws are carried by the configuration and its typed
witnesses. No relation on the children or law on the module's bind is assumed. -/
theorem realizes (R : Config M ps.length) (δ : TyEnv ps.length) (ok : Condition (forms R) F := ready R) :
    Realizes M δ (code R) ok (value R δ) :=
  Proofs.realizes δ R ok

variable {w : World} {ns : Namespace} {r : Rules} {target : Surface.Target} {p : Adapter.Profile}

/-- The policy admits sugar and the kit selects the module and pattern
resolver at this exact lexical scope. Child derivations can come from any rule. -/
theorem licensed (k : Adapter.Kit w.frame p.views)
    (policy : w.rules = some r) (incl : (Adapter.rules target p).Included r) :
    letI := w.types
    letI := k.observations
    let cfg := p.config w.frame ns ps k
    Licensed w ns (code cfg) (ready cfg) :=
  Proofs.licensed k policy incl

/-- Recover one tag for the given premises and exact implementation.
The witness is fixed before any type or term assignment is supplied. -/
theorem observed {f : Frame} {q : Site ps} {t : q.Code f.frag} {args : List (Premise f.frag ps)}
    (h : Adapter.Step p f ns ps q.locals q.ctx q.node q.type t args) :
    letI := f.types
    ∃ k : Adapter.Kit f p.views,
      letI := k.observations
      let cfg := p.config f ns ps k
      ∃ tag : forms cfg q (fun i => site (args.get i)),
        code cfg tag (fun i => (args.get i).term) = t :=
  Proofs.observed h

/-- Keep the original tag and all child scopes when embeddings preserve the
original frame. A checked extension discharges the reduct premise. -/
theorem installed {f : Frame} {q : Site ps} {t : q.Code f.frag} {args : List (Premise f.frag ps)}
    (h : Adapter.Step p f ns ps q.locals q.ctx q.node q.type t args) :
    letI := f.types
    ∃ k : Adapter.Kit f p.views,
      letI := k.observations
      let cfg := p.config f ns ps k
      ∃ tag : forms cfg q (fun i => site (args.get i)),
        ∀ {G} (g : Hom f.frag G) (N : Model G), N.reduct g = f.runtime →
        ∀ (δ : TyEnv ps.length) (children : ∀ i, (site (args.get i)).Code G),
          (∀ i, children i = (args.get i).term.map g) →
          (t.map g).eval N δ = value cfg δ tag (fun i => (children i).eval N δ) :=
  Proofs.installed h

end

section Transport
variable {w : World} {ps : List String} {T : TypeModel}
variable {obs : @Observations w.types} (cfg : @Config w.types obs _ w.runtime ps.length) (hd : w.types = T)

/-- Present the same source values on an equal carrier table. -/
@[expose] noncomputable def valueAt (δ : TyEnv ps.length) : Handler (forms (O := obs) cfg) (Site.Value δ) :=
  fun {q n qs} => hd ▸ @value ps w.types obs _ w.runtime cfg δ q n qs

theorem realizesAt (δ : TyEnv ps.length) :
    Realizes (w.runtimeAt hd) δ (code (O := obs) cfg) (ready (O := obs) cfg) (valueAt cfg hd δ) := by
  cases hd
  exact realizes (O := obs) cfg δ

/-- Reinterpret a lexical tag at the candidate's equal carrier table.
The resolved pattern relation still belongs to the original kit. -/
@[expose] noncomputable def valueInAt (N : @Model T w.frag) (δ : TyEnv ps.length) :
    Handler (forms (O := obs) cfg) (Site.Value δ) :=
  fun {q n qs} => hd ▸ @valueIn ps w.types obs _ w.runtime cfg (hd.symm ▸ N) δ q n qs

theorem realizesInAt (N : @Model T w.frag) (δ : TyEnv ps.length)
    (library : @LibraryAt _ w.types _ cfg.library (hd.symm ▸ N)) :
    Realizes N δ (code (O := obs) cfg) (agrees (O := obs) cfg (hd.symm ▸ N) δ) (valueInAt cfg hd N δ) := by
  cases hd
  exact realizesIn (O := obs) cfg N δ library

end Transport
end Silmaril.Logic.Lem.Sugar.Source.Meaning
