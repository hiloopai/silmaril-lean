module

public import Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Defs
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Whole.Families.Heads
import Silmaril.Proofs.Logic.Lem.Pattern.Source.Whole.Families.Bindings

/-! # Meaning of installed patterns at the declaration and at uses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Families
open Core Elaboration Library Reconstruction.Whole

section

variable {D : TypeModel} [@Observations D] {F : Fragment} {M : Model F}
  {n d : Nat} {a b : Ty n} {c : Cases D a b} {k : Constant M a}
  {make : Closed F (.arr b a)} {v : View M (.ctor make)} (h : c.Inverse k v)
  {Γ : Ctx n d} (δ : TyEnv n) (ρ : Env δ Γ) (u : Term F Γ a)

include h in
theorem Cases.Inverse.matches_empty (l : Locals n) (τ σ : Env δ l.ctx) :
    k.pat.Matches δ (u.eval M δ ρ) l τ σ ↔ c.empty δ (u.eval M δ ρ) ∧ τ = σ := by
  have eq := (k.law δ ρ u).symm.trans (h δ ρ u).1
  exact ⟨fun ⟨_, h, keep⟩ => ⟨eq.mp h.1, keep⟩, fun ⟨h, keep⟩ => ⟨_, ⟨eq.mpr h, rfl⟩, keep⟩⟩

include h in
/-- The inner pattern receives the source payload. Its entire output
environment, including every binder, is retained. -/
theorem Cases.Inverse.matches_more (q : Pat M b) (l : Locals n) (τ : Env δ l.ctx)
    (σ : Env δ (q.scope l).ctx) :
    (Pat.via v q).Matches δ (u.eval M δ ρ) l τ σ ↔
      ∃ y, c.more δ (u.eval M δ ρ) y ∧ q.Matches δ y l τ σ :=
  exists_congr fun y => and_congr ((v.law δ ρ u y).trans ((h δ ρ u).2 y)) Iff.rfl

include h in
/-- A residual input takes neither branch, regardless of the selector default. -/
theorem Cases.Inverse.miss (z : ¬ c.empty δ (u.eval M δ ρ)) (m : ¬ ∃ y, c.more δ (u.eval M δ ρ) y) :
    (k.test u).eval M δ ρ = false ∧ (v.test u).eval M δ ρ = false :=
  ⟨Bool.eq_false_iff.mpr (fun hit => z ((h δ ρ u).1.mp hit)),
    Bool.eq_false_iff.mpr (fun hit => m ⟨_, ((h δ ρ u).2 _).mp ⟨hit, rfl⟩⟩)⟩

end

theorem bytes_exhaustive {D : TypeModel} {n} (δ : TyEnv n) (x : List UInt8) :
    (bytes D).empty δ x ∨ ∃ y, (bytes D).more δ x y := by
  cases x with
  | nil => exact .inl rfl
  | cons c cs => exact .inr ⟨(c, cs), rfl⟩

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules}
  (inc : Component p.rules r p.types) {w v : World} (hr : w.rules = some r) (hd : w.types = p.types)
  {s : Scope} {f : Extension w v} {d : Surface.Decl} {pub : Publication}
  {k : Kind} {e m : Surface.Path} {ns : Namespace}

/-- Applies in any later world satisfying the same component and model
equations, once the two names resolve to the registered family there. -/
theorem Registered.meaning (reg : Registered ns e m k) (on : k = .sets → p.collections?.isSome) :
    Meaning p inc hr hd ns e m k :=
  Proofs.meaning inc hr hd reg on

/-- All three definitions have saved bodies and the required schemes.
This fact alone supplies no equation for the named eliminator. -/
theorem Header.bindings {node} (h : Header p s f node k e m) : Bindings w.frame s k :=
  Proofs.bindings h

theorem Header.supports {node} (h : Header p s f node k e m) : k = .sets → p.collections?.isSome := by
  cases h <;> simp_all

theorem Header.unchanged {node} (h : Header p s f node k e m) : v = w := by cases h <;> rfl

theorem Header.empty {node} (h : Header p s f node k e m) : operands node = [] := by cases h <;> rfl

theorem Issued.empty (h : Issued p f s d pub) : operands d.val = [] := by
  obtain ⟨_, _, _, _, decl, _⟩ := h
  exact decl.empty

def certificate (h : Issued p f s d pub) : Reconstruction.Whole.Installation (contract p) f s d pub where
  plan i := Fin.elim0 (Fin.cast (congrArg List.length h.empty) i)
  authorized := h
  trees i := Fin.elim0 (Fin.cast (congrArg List.length h.empty) i)

include hr hd in
theorem certified (x : Reconstruction.Whole.Installation (contract p) f s d pub) : law p inc x := by
  obtain ⟨_, k, e, m, decl, reg⟩ := x.authorized
  exact ⟨decl.unchanged, hr, hd, k, e, m, decl, reg, reg.meaning inc hr hd decl.supports⟩

end Silmaril.Logic.Lem.Pattern.Source.Whole.Families
