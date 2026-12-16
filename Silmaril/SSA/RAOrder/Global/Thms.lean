module

public import Silmaril.SSA.RAOrder.Global.Defs
public import Silmaril.SSA.RAOrder.Thms
public import Silmaril.SSA.SeparationComparison.Reachable.Thms
import Silmaril.Proofs.SSA.RAOrder.Global.Joins
import Silmaril.Proofs.SSA.RAOrder.Global.Moving
import Silmaril.Proofs.SSA.RAOrder.Global.Peer
import Silmaril.Proofs.SSA.RAOrder.Global.Tests

/-!
# Limits of global fixed-frame refinement

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-par.md` §§7.4(d), 9.5(c,d,g).
New Silmaril proofs on the unchanged `raW` machine. See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.RAOrder.Global
open Nom SepAlg Machine RA SeparationComparison.Reachable Silmaril.SSA.RAMovingFrame

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {h g k w : WStore A V} {c d e : Tree (raSig A V).R X} {s D B N : Finset A}
  {τ ρ σ : A} {U T Z : View A}

/-- Exact tree steps of a join. No names are bound and the merged view has the first key. -/
theorem join_step_iff (s : Tree.FinSupp A c) :
    (raW A V).Step (joinThen τ ρ c) h B d k ↔ B = ∅ ∧ d = c ∧ τ ≠ ρ ∧
      ∃ U T, h.val.val τ = some (.view U) ∧ h.val.val ρ = some (.view T) ∧
        k.val = (h.val.put ρ none).put τ (some (.view (U ⊔ T))) :=
  Proofs.join_step_iff s

/-- Both orientations of the join example have finite support. -/
theorem supported (τ ρ : A) : Tree.FinSupp A (joinBot (V := V) τ ρ) :=
  Proofs.supported τ ρ

/-- With two distinct present view keys there is divergence, no fault and no exit. -/
theorem joinBot_out (ne : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) :
    ¬ (raW A V).Faults (joinBot τ ρ) h ∧ (raW A V).Diverges (joinBot τ ρ) h ∧
      ∀ o, ¬ (raW A V).ExitsTo (joinBot τ ρ) h o :=
  Proofs.joinBot_out ne a b

/-- Reversing the join is invisible in every fixed frame of every well-formed store. -/
theorem global_agreement (τ ρ : A) :
    (raW A V).Agree (joinBot τ ρ) (joinBot ρ τ) Set.univ :=
  Proofs.global_agreement τ ρ

/-- Erase frame changes from a finite prefix of a nonfaulting thread. -/
theorem project_reaches {E : Env A (WStore A V)} {q q' : E.Q}
    (r : (raW A V).ARuns E D c h q B N e k q') (safe : ¬ (raW A V).Faults c h) :
    (raW A V).Reaches c h e k :=
  Proofs.project_reaches r safe

/-- If a run avoiding the test names can make space for a specific frame, a safe
specification in the nominal moving order must be able to make space for it too. -/
theorem room_of_refNom (r : (raW A V).RefNom s c d h) (safe : ¬ (raW A V).Faults d h)
    (path : (raW A V).ReachesD (s ∪ supp g) c h B e k) (fit : Join k g w) :
    ∃ d' k' w', (raW A V).Reaches d h d' k' ∧ Join k' g w' :=
  Proofs.room_of_refNom r safe path fit

/-- A two-state named environment detects which view key can be reused.
Swapping the operands refutes the reverse order as well. -/
theorem not_refNom (tr : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) (s : Finset A) :
    ¬ (raW A V).RefNom s (joinBot τ ρ) (joinBot ρ τ) h :=
  Proofs.not_refNom tr a b s

/-- Even with both trees safe and supported, global agreement does not imply
unrestricted moving-frame refinement. -/
theorem not_refAlong (tr : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) :
    ¬ (raW A V).RefAlong (joinBot τ ρ) (joinBot ρ τ) h :=
  fun r => not_refNom tr a b ∅ (along_nominal r)

/-- With three view keys, a peer collecting the third into the second can fault only
when the second key is consumed. The fault is reachable in the original scheduler. -/
theorem overlapping_peer (tr : τ ≠ ρ) (ts : τ ≠ σ) (rs : ρ ≠ σ)
    (a : h.val.val τ = some (.view U)) (b : h.val.val ρ = some (.view T))
    (z : h.val.val σ = some (.view Z)) :
    let M := raW A V
    let t := joinThen ρ σ (Tree.ret ())
    M.Faults (raWSched.inter (joinBot τ ρ) t) h ∧
      ¬ M.Faults (raWSched.inter (joinBot ρ τ) t) h ∧
      ¬ M.RefAt (raWSched.inter (joinBot τ ρ) t) (raWSched.inter (joinBot ρ τ) t) h :=
  Proofs.overlapping_peer tr ts rs a b z

/-- Partial triples alone cannot rule out additional divergence. -/
theorem partial_insufficient (h : WStore A V) :
    let M := raW A V
    (∀ P Q, M.Triple (⊥ : Tree (raSig A V).R Unit) P Q) ∧
      ¬ M.RefAt ⊥ (Tree.ret ()) h :=
  Proofs.partial_insufficient h

/-- A specification fault at the empty part can disappear in a compatible extension. -/
theorem bare_insufficient (tr : τ ≠ ρ) (a : h.val.val τ = some (.view U))
    (b : h.val.val ρ = some (.view T)) :
    Contracts (Tree.ret ()) (joinBot (V := V) τ ρ) emp ∧
      ¬ (raW A V).Refines (Tree.ret ()) (joinBot τ ρ) {emp} :=
  Proofs.bare_insufficient tr a b

/-- Three initialized view keys suffice to separate global agreement from both nominal
orders and from preservation of contracts beside a peer. No histories are needed. -/
theorem global_counterexample (tr : τ ≠ ρ) (ts : τ ≠ σ) (rs : ρ ≠ σ) :
    let M := raW A (Val A)
    let h := start {τ, ρ, σ} Heap.empty
    let c := joinBot (V := Val A) τ ρ
    let d := joinBot (V := Val A) ρ τ
    let t := joinThen ρ σ (Tree.ret ())
    Tree.FinSupp A c ∧ Tree.FinSupp A d ∧ Tree.FinSupp A t ∧
      M.Agree c d Set.univ ∧ ¬ M.Faults c h ∧ ¬ M.Faults d h ∧ ¬ M.Faults t h ∧
      (∀ s, ¬ M.RefNom s c d h ∧ ¬ M.RefNom s d c h) ∧
      ¬ Contracts (raWSched.inter c t) (raWSched.inter d t) h ∧
      ¬ M.Refines (raWSched.inter c t) (raWSched.inter d t) Set.univ :=
  Proofs.global_counterexample tr ts rs

/-- Every global order preserving contracts beside possibly overlapping peers is strictly
smaller than global fixed-frame refinement on supported, unit-returning programs.
Only test stores where the specification and peer individually cannot fault. -/
theorem strict_bound (R : Tree (raSig A (Val A)).R Unit → Tree (raSig A (Val A)).R Unit → Prop)
    (obs : ∀ c d, Tree.FinSupp A c → Tree.FinSupp A d → R c d →
      ∀ (Y : Type) [Nominal A Y] (t : Tree (raSig A (Val A)).R Y) (w : WStore A (Val A)),
        Tree.FinSupp A t → ¬ (raW A (Val A)).Faults d w → ¬ (raW A (Val A)).Faults t w →
        Contracts (raWSched.inter c t) (raWSched.inter d t) w) :
    (∀ c d, Tree.FinSupp A c → Tree.FinSupp A d → R c d →
      (raW A (Val A)).Refines c d Set.univ) ∧
    ∃ c d, Tree.FinSupp A c ∧ Tree.FinSupp A d ∧ (raW A (Val A)).Agree c d Set.univ ∧ ¬ R c d :=
  Proofs.strict_bound R obs

end SSA.RAOrder.Global
