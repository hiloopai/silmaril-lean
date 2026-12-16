module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Points
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Steps

/-! # Lifting and uniquely decoding paths of the native singleton dispatcher -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed
open LambdaSSA.Semantics (Env)
open LambdaSSA.Region (packedExitValue)

universe u v w z
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {α : Type w} {σ : Type z}
  {p : Profile} {b B e n j : Nat} {R : Fin B → τ} {D : Fin e → τ} {β : BoundCtx τ n}
  {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {faults : Φ → Value α → σ → σ → Prop}
  {env : Env α} {s t : σ} {x y : Point α σ} {a : Value α}

variable (d : Padding g h) (typed : h.HasType β R D)

include d in
theorem reach_iff :
    Reach (transfer instr env typed s) y ↔ ∃ x, Reach (Transfer instr env g s) x ∧ encode x = y := by
  constructor
  · intro reached
    induction reached with
    | refl => exact ⟨.entry, .refl, rfl⟩
    | tail _ step ih =>
      obtain ⟨x, hr, rfl⟩ := ih
      obtain ⟨z, hz, eq⟩ := (successors d typed (reach_inBounds hr)).mp step
      exact ⟨z, hr.tail hz, eq⟩
  · rintro ⟨x, hr, rfl⟩
    induction hr with
    | refl => exact .refl
    | tail prev step ih =>
      exact ih.tail ((successors d typed (reach_inBounds prev)).mpr ⟨_, step, rfl⟩)

include d in
theorem prefix_iff (path : Nat → Point α σ) (k : Nat) :
    Prefix (transfer instr env typed s) (encode ∘ path) k ↔ Prefix (Transfer instr env g s) path k := by
  constructor
  · intro hp
    refine ⟨encode_injective (show encode (path 0) = encode .entry from hp.1), fun i hi => ?_⟩
    obtain ⟨x, hr, eq⟩ := (reach_iff d typed).mp (hp.reach hi.le)
    have same := encode_injective eq
    subst x
    obtain ⟨y, step, hy⟩ := (successors d typed (reach_inBounds hr)).mp (hp.2 i hi)
    exact encode_injective hy ▸ step
  · intro hp
    exact ⟨congrArg encode hp.1, fun i hi =>
      (successors d typed (reach_inBounds (hp.reach hi.le))).mpr ⟨_, hp.2 i hi, rfl⟩⟩

/-- The fallback is never used at any position of a reachable prefix. -/
private def readPoint (x : Point α σ) := (decode x).getD .entry

include d in
private theorem encode_readPoint (hr : Reach (transfer instr env typed s) y) : encode (readPoint y) = y := by
  obtain ⟨x, _, rfl⟩ := (reach_iff d typed).mp hr
  simp only [readPoint, decode_encode, Option.getD_some]

include d in
theorem prefix_reflect {trace : Nat → Point α σ} {k : Nat}
    (hp : Prefix (transfer instr env typed s) trace k) :
    ∃ path, Prefix (Transfer instr env g s) path k ∧ ∀ i ≤ k, encode (path i) = trace i := by
  let path := readPoint ∘ trace
  have eq : ∀ i ≤ k, encode (path i) = trace i := fun i hi => encode_readPoint d typed (hp.reach hi)
  refine ⟨path, (prefix_iff d typed path k).mp ⟨(eq 0 (Nat.zero_le _)).trans hp.1, ?_⟩, eq⟩
  intro i hi
  simpa only [Function.comp_apply, eq i hi.le, eq (i + 1) hi] using hp.2 i hi

private theorem isPath_iff {R : Point α σ → Point α σ → Prop} {path : Nat → Point α σ} :
    IsPath R path ↔ ∀ k, Prefix R path k :=
  ⟨fun hp _ => ⟨hp.1, fun i _ => hp.2 i⟩,
    fun hp => ⟨(hp 0).1, fun i => (hp (i + 1)).2 i (Nat.lt_succ_self i)⟩⟩

include d in
theorem path_iff (path : Nat → Point α σ) :
    IsPath (transfer instr env typed s) (encode ∘ path) ↔ IsPath (Transfer instr env g s) path := by
  simp only [isPath_iff, prefix_iff d typed]

include d in
theorem path_unique (trace : Nat → Point α σ) :
    IsPath (transfer instr env typed s) trace ↔
      ∃! path, IsPath (Transfer instr env g s) path ∧ encode ∘ path = trace := by
  constructor
  · intro hp
    let path := readPoint ∘ trace
    have eq : encode ∘ path = trace := funext (fun i => encode_readPoint d typed (hp.reach i))
    refine ⟨path, ⟨(path_iff d typed path).mp (eq.symm ▸ hp), eq⟩, ?_⟩
    exact fun _ h => funext (fun i => encode_injective (congrFun (h.2.trans eq.symm) i))
  · rintro ⟨path, ⟨hp, rfl⟩, _⟩
    exact (path_iff d typed path).mpr hp

include d in
theorem fault_iff :
    LambdaSSA.Semantics.Region.Fault instr faults env (LambdaSSA.FiniteCFG.packedExecutionRegion typed) s t ↔
      Fails instr faults env g s t := by
  rw [execution_eq, cfg_fault_iff]
  constructor
  · rintro ⟨y, hr, stop⟩
    obtain ⟨x, reached, rfl⟩ := (reach_iff d typed).mp hr
    exact ⟨x, reached, (primitive d typed (reach_inBounds reached)).mp stop⟩
  · rintro ⟨x, hr, stop⟩
    exact ⟨encode x, (reach_iff d typed).mpr ⟨x, hr, rfl⟩, (primitive d typed (reach_inBounds hr)).mpr stop⟩

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed
