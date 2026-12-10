module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Defs
import Silmaril.SSA.LambdaRTL.CFG.Thms

/-! # Outcomes of stateful Kleisli composition and iteration -/

public section

namespace Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization

open Silmaril.Isotope Silmaril.Isotope.Bridge.NamedFlat Silmaril.Isotope.Bridge.NamedFlat.Normalization
open Silmaril.SSA.LambdaRTL
open Silmaril.Elgot (iter)
open Silmaril.Elgot.Nondet
open LambdaSSA.Semantics.Erasure (Primitive)

universe u v
variable {σ A B α V K : Type u} {F : Type v}

theorem returns_ext {a b : May σ A}
    (h : ∀ s x t, returns a s x t ↔ returns b s x t) : a = b :=
  funext fun s => Silmaril.Elgot.Nondet.ext fun (x, t) => h s x t

theorem returns_pure {s t : σ} {a b : A} :
    returns (pure a) s b t ↔ b = a ∧ t = s :=
  mem_pure_iff.trans ⟨Prod.mk.inj, fun h => Prod.ext h.1 h.2⟩

theorem returns_bind {a : May σ A} {f : A → May σ B} {s t : σ} {b : B} :
    returns (a >>= f) s b t ↔ ∃ x u, returns a s x u ∧ returns (f x) u b t := by
  unfold returns
  rw [StateT.run_bind, mem_bind_iff]
  exact ⟨fun ⟨(x, u), h⟩ => ⟨x, u, h⟩, fun ⟨x, u, h⟩ => ⟨(x, u), h⟩⟩

theorem stuck_bind (k : A → May σ B) : (stuck >>= k) = stuck :=
  returns_ext fun _ _ _ => returns_bind.trans
    ⟨fun ⟨_, _, h, _⟩ => h, fun h => False.elim h⟩

theorem body_inl {f : A → May σ (B ⊕ A)} {a : A} {b : B} {s t : σ} :
    Sum.inl (b, t) ∈ₘ Silmaril.Elgot.StateT.body f (a, s) ↔ returns (f a) s (.inl b) t := by
  rw [Silmaril.Elgot.StateT.body, mem_bind_iff]
  constructor
  · rintro ⟨⟨x, u⟩, h, eq⟩
    cases x <;> cases mem_pure_iff.mp eq
    exact h
  · exact fun h => ⟨(.inl b, t), h, mem_pure _⟩

theorem body_inr {f : A → May σ (B ⊕ A)} {a a' : A} {s t : σ} :
    Sum.inr (a', t) ∈ₘ Silmaril.Elgot.StateT.body f (a, s) ↔ returns (f a) s (.inr a') t := by
  rw [Silmaril.Elgot.StateT.body, mem_bind_iff]
  constructor
  · rintro ⟨⟨x, u⟩, h, eq⟩
    cases x <;> cases mem_pure_iff.mp eq
    exact h
  · exact fun h => ⟨(.inr a', t), h, mem_pure _⟩

variable [DecidableEq V] [DecidableEq K] (raw : Primitive (May σ) F α)
  (source : CFG V K F) (store : V → Value α)

theorem paths_iff (s t : σ) (out : CFG.Cyclic.Transfer V K (Value α)) :
    paths raw source store s out t ↔ returns (CFG.Cyclic.run (erasureModel raw stuck) source store) s out t := by
  let M := erasureModel raw stuck
  have run : CFG.Cyclic.run M source store =
      (CFG.Cyclic.enter M source store >>= iter (CFG.Cyclic.step M source.blocks)) := by
    simp only [CFG.Cyclic.run, CFG.Cyclic.enter, CFG.Body.exec_eq_evalRTL, bind_assoc, pure_bind]
  rw [run, returns_bind]
  rfl

theorem rtlOutcomes_eq (exits : List K) :
    rtlOutcomes raw source exits store =
      (CFG.Cyclic.run (erasureModel raw stuck) source store >>= fun p => pure (treeExitNumber exits (obs p))) := by
  apply returns_ext
  intro s p t
  change (∃ out, paths raw source store s out t ∧ treeExitNumber exits (obs out) = p) ↔ _
  simp only [paths_iff, returns_bind, returns_pure]
  constructor
  · rintro ⟨out, path, eq⟩; exact ⟨out, t, path, eq.symm, rfl⟩
  · rintro ⟨out, _, path, eq, rfl⟩; exact ⟨out, path, eq.symm⟩

end Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Normalization
