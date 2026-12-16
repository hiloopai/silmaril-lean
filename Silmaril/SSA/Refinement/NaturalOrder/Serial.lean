module

public import Silmaril.SSA.Refinement.NaturalOrder.Runs
public import Silmaril.SSA.Refinement.NoFault.Validity.Thms
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Serial
import Silmaril.Proofs.SSA.Refinement.NaturalOrder.Count

/-!
# The two locked increments equal a single write in the open order

Independent proof of **Neel Krishnaswami**'s conjecture about N8 in
*ssa-v2*, `notes/concurrent/invariant-safety.md` §1.3, revision
`a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.NaturalOrder.N8

open Nom SepAlg Pool Observations
open Outbox.N5 (part Resources)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {l : A}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "p₀" => part l (Val.num 0)

/-- The single write satisfies even invariant safety at the exact exit. -/
theorem serial_safe (hl : l ∈ D) :
    (M).SafeDRev sem (fun _ => {(.num 2, part l (.num 2))}) (fun _ => ∅) D (serial l) p₀ :=
  Proofs.serial_safe hl

/-- Equality with the single-thread program on the released safety domain,
including both divergence and infinitely many marked environment moves. -/
theorem equiv_serial (hl : l ∈ D) :
    EquivSRev M sem (fun _ => ∅) D (wide l) (serial l) p₀ :=
  Proofs.equiv_serial hl

/-- Substitution into a supported continuation, on the domain of the
released order. Both composites use the unrestricted return post. -/
theorem bind_serial {X : Type} [Nominal A X] {f : Val A → Program A X}
    (hl : l ∈ D) (hs : FunSupports (↑D : Set A) f)
    (hw : (M).SafeDRev sem (fun _ => Set.univ) Sp D ((wide l).bind f) p₀)
    (hc : (M).SafeDRev sem (fun _ => Set.univ) Sp D ((serial l).bind f) p₀) :
    EquivSRev M sem Sp D ((wide l).bind f) ((serial l).bind f) p₀ :=
  EquivRev.bind_left Heap.w1 (Ref.ModelD16.mt_persAct Std.localActD16 Heap.w1) Std.mt_equivariantD16
    Std.mt_noInventD16 (Std.thr A).sem_smul hs (Finset.Subset.refl _) (equiv_serial hl) hw hc

/-- Both trees exclude autonomous divergence and joint deadlock after
any finite open run. This includes environments that never cooperate. -/
theorem total :
    NoFault.RunTotal M sem Set.univ Sp D (wide l) p₀ ∧
      NoFault.RunTotal M sem Set.univ Sp D (serial l) p₀ :=
  Proofs.total

/-- Adding the fifth observation preserves both comparisons. -/
theorem joint_serial (hl : l ∈ D) :
    Order M sem {dead} (fun _ => ∅) D (wide l) (serial l) p₀ ∧
      Order M sem {dead} (fun _ => ∅) D (serial l) (wide l) p₀ :=
  Proofs.joint_serial hl

/-- The same equality on the proposed no-fault domain. -/
theorem noFault_serial (hl : l ∈ D) :
    NoFault.EquivS M sem (fun _ => ∅) D (wide l) (serial l) p₀ :=
  ⟨NoFault.of_observations (joint_serial hl).1, NoFault.of_observations (joint_serial hl).2⟩

variable {E : Pool.Env A (Heap A) (Std.Fml A) (Val A)} {q : E.Q}
  {T : Tbl A (Heap A) (Std.Fml A)} {t : A} {o : Option (Std.Fml A)}

/-- From every fitting start, the pool alone can publish the exact result
with the original table, token and environment state. -/
theorem finish_steps (hf : Fits sem (Cfg.one T t (wide l) p₀ o) (E.part q)) :
    ∃ K, (sys M sem E).SReach (D, Cfg.one T t (wide l) p₀ o, q)
      (K, Cfg.oneRet T t (.num 2) (part l (.num 2)) o, q) :=
  Proofs.finish_steps .start hf D

/-- At every reachable prefix the pool cannot diverge autonomously.
If live, it can take a step without the environment. -/
theorem progress {y : Finset A × Cfg A (Std.modelD16 A).sig (Heap A) (Std.Fml A) (Val A) × E.Q}
    (hf : Fits sem (Cfg.one T t (wide l) p₀ o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (wide l) p₀ o, q) y) :
    ¬ (sys M sem E).Div y ∧ (y.2.1.pool.dom ≠ ∅ → ∃ v, (sys M sem E).step y v) :=
  Proofs.progress .start hf hr

end SSA.Refinement.NaturalOrder.N8
