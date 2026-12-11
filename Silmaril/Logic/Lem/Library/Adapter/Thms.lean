module

public import Silmaril.Logic.Lem.Library.Adapter.Defs
public import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Proofs.Logic.Lem.Library.Adapter

/-! # Exact library values after linker extensions -/

public section
namespace Silmaril.Logic.Lem.Library.Adapter
open Core Elaboration

variable {w v : World} {base : TypeModel} {e : Symbol}

/-- Also applies after installations by other adapters. -/
theorem Symbol.Realized.map (f : Extension w v) (h : e.Realized base w.frame) :
    e.Realized base v.frame :=
  Proofs.realized f h

theorem Literal.map {n d : Nat} {Γ : Ctx n d} {node a} {u : Term w.frag Γ a}
    (f : Extension w v) (hd : w.types = Scalar.types base) (h : Literal (w.runtimeAt hd) Γ node a u) :
    Literal (v.runtimeAt (f.types_eq.trans hd)) Γ node a (u.map f.hom) :=
  Proofs.literal f hd h

/-- A permitted library theory import publishes metadata only and preserves the frame. -/
theorem Declaration.imports_iff {t s span ts names p before after} :
    Declaration t base before s ⟨span, .backendModules .openImport ts names⟩ p after ↔
      selected t ts = true ∧ theoryImports t s.path = some names ∧ p = importSite ∧ after = before :=
  Proofs.imports_iff

/-- No pinned library scope gains a client import or loses its previous policy. -/
theorem theoryImports_library (t : Surface.Target) {owner} (h : owner ∈ libraryOwners) :
    theoryImports t [owner] = primitiveImports t [owner] := by
  rw [theoryImports, ite_eq_left h]

/-- Client imports preserve the whole frame and require exactly the theory
named for this backend. Library files keep their scoped import policy. -/
theorem Declaration.clientImports_iff {t s span ts names p before after owner}
    (path : s.path = [owner]) (client : owner ∉ libraryOwners) :
    Declaration t base before s ⟨span, .backendModules .openImport ts names⟩ p after ↔
      selected t ts = true ∧ clientImports t = some names ∧ p = importSite ∧ after = before := by
  rw [imports_iff, path, theoryImports, ite_eq_right client]

/-- Use this when the installation came from the library component
of a larger policy. The tail can include jobs of any component. -/
theorem Declaration.named_after {t before s d p} (h : Declaration t base before s d p w.frame)
    (named : p.values ≠ []) (tail : Extension w v) :
    ∃ e, Origin t before s d e ∧ p = e.publication ∧ e.Realized base v.frame := by
  obtain ⟨e, source, pub, value⟩ := Proofs.named h named
  exact ⟨e, source, pub, value.map tail⟩

theorem Governed.self {t s d p} : Governed (rules t base) base s d p :=
  fun _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad

theorem Governed.union {a b : Rules} {s d p}
    (ha : Governed a base s d p) (hb : Governed b base s d p) (same : a.target = b.target) :
    Governed (a.union b same) base s d p :=
  Proofs.governedUnion same ha hb

/-- Only the rules for this installation need to be governed.
The rest of the file chain can use any components of the policy. -/
theorem installedIn {r D inputs s d p} (b : DevelopmentWith r D inputs)
    (only : Governed r base s d p)
    (job : Job.install s d p ∈ b.files.jobs) (namedValue : p.values ≠ []) :
    ∃ before e, Origin r.target before s d e ∧ p = e.publication ∧ e.Realized base b.world.frame :=
  Proofs.installedIn b only job namedValue

/-- Canonical keys are unique in the library catalog. Identify the
particular installed operation from its owner and publication. -/
theorem installedSymbol {r D inputs s d} (b : DevelopmentWith r D inputs)
    (only : Governed r base s d e.publication)
    (job : Job.install s d e.publication ∈ b.files.jobs)
    (owner : s.key e.name = e.key) :
    (∃ before, Origin r.target before s d e) ∧ e.Realized base b.world.frame :=
  Proofs.installedSymbol b only job owner

/-- Under this policy every named adapter job has a justified source
and that same canonical key and interpretation in the final runtime.
Metadata jobs never establish equations. -/
theorem installed {t inputs s d p} (b : DevelopmentWith (rules t base) (Scalar.types base) inputs)
    (job : Job.install s d p ∈ b.files.jobs) (namedValue : p.values ≠ []) :
    ∃ before e, Origin t before s d e ∧ p = e.publication ∧ e.Realized base b.world.frame :=
  installedIn b Governed.self job namedValue

theorem GovernedLiteral.self {t node} : GovernedLiteral (rules t base) base node :=
  fun _ _ _ _ _ _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad

theorem GovernedLiteral.union {a b : Rules} {node}
    (ha : GovernedLiteral a base node) (hb : GovernedLiteral b base node) (same : a.target = b.target) :
    GovernedLiteral (a.union b same) base node :=
  Proofs.literalUnion same ha hb

theorem checkedLiteralIn {w : World} {r} (hr : w.rules = some r)
    (hd : w.types = Scalar.types base) {ns ps ls Γ node a}
    (u : Checked w ns ps ls Γ node a) (h : reserved node = true) (only : GovernedLiteral r base node) :
    Literal (w.runtimeAt hd) Γ node a u.term :=
  Proofs.checkedLiteralIn hr hd u h only

/-- Every checked literal in the standalone policy has its exact scalar value,
even if lowering took place in an earlier world. -/
theorem checked_literal {w : World} {base : TypeModel} {t} (hr : w.rules = some (rules t base))
    (hd : w.types = Scalar.types base) {ns ps ls Γ node a}
    (u : Checked w ns ps ls Γ node a) (h : reserved node = true) :
    Literal (w.runtimeAt hd) Γ node a u.term :=
  checkedLiteralIn hr hd u h GovernedLiteral.self

namespace Symbol

variable {v : Frame} {base : TypeModel} {e : Symbol}

/-- Applies to public re-exports too. Use `installedSymbol` to obtain
realization from the job without assuming a native equation. -/
theorem shallow_eq {r inputs path} {b : DevelopmentWith r (Scalar.types base) inputs}
    (u : Shallow.Value b path e.scheme) (key : u.key = e.key) (h : e.Realized base b.world.frame)
    (δ : TyEnv e.scheme.arity) : u.apply δ = e.meaning base δ := by
  obtain ⟨_, c, found, law⟩ := h
  have eq := Option.some.inj (u.found.symm.trans ((congrArg b.world.lookup key).trans found))
  cases eq_of_heq (Sigma.mk.inj eq).2; exact law δ

/-- On a prepared table `D`, take `base := D` and
`hd := (Scalar.Realizes.eq_types kept).symm`. -/
theorem shallow_eq_at {r D inputs path} {b : DevelopmentWith r D inputs}
    (u : Shallow.Value b path e.scheme) (key : u.key = e.key) (h : e.Realized base b.world.frame)
    (hd : D = Scalar.types base) (δ : TyEnv e.scheme.arity) :
    cast (congrArg (fun T => @Val _ T δ e.scheme.body) hd) (u.apply δ) = e.meaning base δ := by
  subst D
  exact shallow_eq u key h δ

theorem reference_value {n} (hd : v.types = Scalar.types base)
    (c : v.frag.Const e.scheme) (h : e.Realized base v) (lookup : v.lookup e.key = some ⟨e.scheme, c⟩)
    (args : Fin e.scheme.arity → Ty n) (δ : TyEnv n) :
    letI := Scalar.types base
    (⟨e.scheme, c, args⟩ : Ref v.frag n).eval (v.runtimeAt hd) δ = e.instanceValue base args δ := by
  obtain ⟨_, c', h', law⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (h'.symm.trans lookup))).2
  simp only [Ref.eval, instanceValue, law]; rfl

/-- Exact evaluation of an installed global in sorted HOL, at any use-site
type instance and in any ambient local environment. -/
theorem hol_iff {n d} (hd : v.types = Scalar.types base) (Γ : Ctx n d)
    (c : v.frag.Const e.scheme) (h : e.Realized base v) (lookup : v.lookup e.key = some ⟨e.scheme, c⟩)
    (args : Fin e.scheme.arity → Ty n) (δ : TyEnv n) :
    letI := Scalar.types base
    letI := ToHOL.families v.frag δ
    letI := ToHOL.primitives (v.runtimeAt hd) δ
    let r : Ref v.frag n := ⟨e.scheme, c, args⟩
    ∀ free ρ z, HOL.Eval (ToHOL.ctx v.frag Γ) free (ToHOL.env v.frag δ ρ)
      (ToHOL.term (Linked.global r)) (ToHOL.ty v.frag r.type) z ↔
      z = ToHOL.encode v.frag δ r.type (e.instanceValue base args δ) := by
  let _ := Scalar.types base
  intro r free ρ z; rw [← reference_value hd c h lookup args δ]
  exact ToHOL.eval_iff (v.runtimeAt hd) δ free (.global r) ρ z

theorem failwith_point {n} (a : Ty n) (δ : TyEnv n) :
    letI := Scalar.types base
    Symbol.failwith.instanceValue base (fun _ => a) δ =
      (fun (_ : List UInt8) => (a.denote δ).point) := rfl

end Symbol
end Silmaril.Logic.Lem.Library.Adapter
