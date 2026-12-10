module

public import Silmaril.Logic.Lem.Library.Adapter.Defs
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

/-- Use this when the installation came from the library component
of a larger policy. The tail can include jobs of any component. -/
theorem Declaration.named_after {t before s d p} (h : Declaration t base before s d p w.frame)
    (named : p.values ≠ []) (tail : Extension w v) :
    ∃ e, Origin t before s d e ∧ p = e.publication ∧ e.Realized base v.frame := by
  obtain ⟨e, source, pub, value⟩ := Proofs.named h named
  exact ⟨e, source, pub, value.map tail⟩

/-- Under this policy every named adapter job has a justified source
and that same canonical key and interpretation in the final runtime.
Metadata jobs never establish equations. -/
theorem installed {t inputs s d p} (b : DevelopmentWith (rules t base) (Scalar.types base) inputs)
    (job : Job.install s d p ∈ b.files.jobs) (namedValue : p.values ≠ []) :
    ∃ before e, Origin t before s d e ∧ p = e.publication ∧ e.Realized base b.world.frame :=
  Proofs.installed b job namedValue

/-- Every checked literal in the standalone policy has its exact scalar value,
even if lowering took place in an earlier world. -/
theorem checked_literal {w : World} {base : TypeModel} {t} (hr : w.rules = some (rules t base))
    (hd : w.types = Scalar.types base) {ns ps ls Γ node a}
    (u : Checked w ns ps ls Γ node a) (h : reserved node = true) :
    Literal (w.runtimeAt hd) Γ node a u.term :=
  Proofs.checked_literal hr hd u h

namespace Symbol

variable {v : Frame} {base : TypeModel} {e : Symbol}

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
