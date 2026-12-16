module

public import Silmaril.SSA.ControlFlow.Hoare.Defs
public import Silmaril.SSA.ControlFlow.Thms
import Silmaril.Proofs.SSA.ControlFlow.Hoare

public section
namespace Silmaril.SSA.ControlFlow.Window
open Silmaril.Logic.Hoare.Fragment
open Silmaril.Semantics.Region

variable {S L E H Y : Type*}

theorem liberal_iff (w : Window S L E H Y) (s : w.Start) (q : Y → Prop) :
    (w.behavior s).liberal q ↔ w.pre q s.val :=
  Proofs.SSA.ControlFlow.Hoare.liberal_iff w s q

theorem progress_iff (w : Window S L E H Y) (s : w.Start) :
    (w.behavior s).progress ↔ Finishes w.system w.support s.val :=
  Proofs.SSA.ControlFlow.Hoare.progress_iff w s

theorem total_iff (w : Window S L E H Y) (s : w.Start) (q : Y → Prop) :
    (w.behavior s).total q ↔ w.pre q s.val ∧ Finishes w.system w.support s.val :=
  Proofs.SSA.ControlFlow.Hoare.total_iff w s q

/-- A successful budget identifies the entire demonic behavior,
including absence of traps and nonprogress. -/
theorem driver_done {A B K} {d : Driver A B L K} (classify : B → Y) {n a b}
    (ok : d.run n a = some b) :
    (Window.ofDriver d classify).behavior ⟨.inl a, trivial⟩ = Behavior.done (classify b) :=
  Proofs.SSA.ControlFlow.Hoare.driver_done classify ok

open Silmaril.Logic.Hoare
universe u
variable {I : Type*} {F : I → Type u} {X : Type u} {i j k : I}
  (w : Window S L E H (F j ⊕ X)) (enter : F i → w.Start)

/-- The fragment logic's liberal precondition is the existing region
precondition, specialized to the original entry. -/
theorem wlp_fragment (q : F i → Set (F j ⊕ X)) :
    Typed.wlp (Kernel.semantics F X).logic (w.fragment enter) q =
      {a | w.pre (· ∈ q a) (enter a).val} :=
  Set.ext fun a => liberal_iff w (enter a) (· ∈ q a)

/-- Total correctness additionally requires accessibility and progress. -/
theorem wp_fragment (q : F i → Set (F j ⊕ X)) :
    Typed.wp (Kernel.semantics F X).logic (w.fragment enter) q =
      {a | w.pre (· ∈ q a) (enter a).val ∧ Finishes w.system w.support (enter a).val} :=
  Set.ext fun a => and_congr (liberal_iff w (enter a) (· ∈ q a)) (progress_iff w (enter a))

/-- Check all exits and halts. Only fallthrough values reach the sequel. -/
theorem partial_seq_iff (p : Set (F i)) (next : (Kernel.program F X).Code j k)
    (q : F i → Set (F k ⊕ X)) :
    Typed.PartialCorrectness (Kernel.semantics F X).logic p (Algebra.seq (w.fragment enter) next) q ↔
      ∀ a ∈ p, w.pre (Behavior.before next.run False True (· ∈ q a)) (enter a).val := by
  rw [Typed.partial_iff_le_wlp, Interpretation.wlp_seq, wlp_fragment]
  rfl

theorem total_seq_iff (p : Set (F i)) (next : (Kernel.program F X).Code j k)
    (q : F i → Set (F k ⊕ X)) :
    Typed.TotalCorrectness (Kernel.semantics F X).logic p (Algebra.seq (w.fragment enter) next) q ↔
      ∀ a ∈ p, w.pre (Behavior.before next.run False False (· ∈ q a)) (enter a).val ∧
        Finishes w.system w.support (enter a).val := by
  rw [Typed.total_iff_le_wp, Interpretation.wp_seq, wp_fragment]
  rfl

end Silmaril.SSA.ControlFlow.Window
