module

public import Silmaril.SSA.AssertionIdeas.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Thms

/-! # Typing is stable under locality. Equality requires more. -/

public section
namespace Silmaril.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset
open _root_.SSA _root_.SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X Y : Type u} {c d : Beh H X} {k l : X → Beh H Y}
  {P : Set H} {Q : Post H X} {R : Post H Y}

theorem raw_iInter {ι : Type*} [Nonempty ι] (c : Beh H X) (B : ι → Post H X) :
    raw c (fun x => ⋂ i, B i x) = ⋂ i, raw c (B i) :=
  Proofs.SSA.AssertionIdeas.raw_iInter c B

theorem equation_iff_tests :
    Equation P c d Q ↔ P ⊆ raw c Q ∧ P ⊆ raw d Q ∧
      ∀ h ∈ P, ∀ z : X × H, Catastrophic.wp (· ≠ z) (c h) ↔ Catastrophic.wp (· ≠ z) (d h) :=
  Proofs.SSA.AssertionIdeas.equation_iff_tests

theorem seq_congr_at {h : H} (ok : h ∈ raw c Q)
    (same : ∀ x, Set.EqOn (k x) (l x) (Q x)) : seq c k h = seq c l h :=
  Proofs.SSA.AssertionIdeas.seq_congr_at ok same

theorem Equation.seq (eq : Equation P c d Q) (next : ∀ x, Equation (Q x) (k x) (l x) R) :
    Equation P (seq c k) (seq d l) R :=
  Proofs.SSA.AssertionIdeas.Equation.seq eq next

variable [SepAlg H]

/-- The two notions of weakest precondition coincide for every post
exactly when the original inclusion form of locality holds. -/
theorem local_iff (c : Beh H X) : Local c ↔ ∀ Q, raw c Q = wp c Q :=
  Proofs.SSA.AssertionIdeas.local_iff c

theorem unframe (eq : Equal P c d Q) : Equation P c d Q :=
  Proofs.SSA.AssertionIdeas.unframe eq

/-- Strict locality on the specified precondition suffices. -/
theorem Equation.exact (eq : Equation P c d Q) (ec : Exact P c) (ed : Exact P d) :
    Equal P c d Q :=
  Proofs.SSA.AssertionIdeas.Equation.exact eq ec ed

/-- Framed equality is precisely original equality stable under every
assertion frame. Singleton frames recover preservation of the very same heap. -/
theorem framed_iff :
    Equal P c d Q ↔ ∀ F, Equation (star P F) c d (fun x => star (Q x) F) :=
  Proofs.SSA.AssertionIdeas.framed_iff

end Silmaril.SSA.AssertionIdeas
