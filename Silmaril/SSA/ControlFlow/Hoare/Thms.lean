module

public import Silmaril.SSA.ControlFlow.Hoare.Defs
public import Silmaril.SSA.ControlFlow.Thms
public import Silmaril.SSA.ControlFlow.Regions.Thms
import Silmaril.Proofs.SSA.ControlFlow.Hoare

public section
namespace Silmaril.SSA.ControlFlow.Window
open Silmaril.Logic.Hoare.Fragment
open Silmaril.Semantics.Region

variable {S L E H Y : Type*}

/-- Use a sound CFG overapproximation for the normal boundary.
Reachable halts must satisfy their own postcondition. -/
theorem pre_of_tracks {G : Type*} [RegionParser G L] (g : G) (w : Window S L E H Y)
    (same : w.support = (· ∈ (RegionParser.flat g).internal))
    {inv : S → Prop} (tracks : RegionParser.Tracks g w.system inv) (closed : RegionParser.ClosedExits g)
    {s : S} (admit : inv s) (q : Y → Prop)
    (normal : ∀ es t, w.system.pc t ∈ (RegionParser.flat g).exits →
      Behavior.accepts False True q (some (w.normal (w.system.pc t) es t)))
    (halted : ∀ es t k, Inside w.system w.support s es t → w.system.halt t k →
      Behavior.accepts False True q (some (w.halted k es t))) :
    w.pre q s :=
  Proofs.SSA.ControlFlow.Hoare.pre_of_tracks g w same tracks closed admit q normal halted

theorem liberal_iff (w : Window S L E H Y) (s : w.Start) (q : Y → Prop) :
    (w.behavior s).liberal q ↔ w.pre q s.val :=
  Proofs.SSA.ControlFlow.Hoare.liberal_iff w s q

theorem progress_iff (w : Window S L E H Y) (s : w.Start) :
    (w.behavior s).progress ↔ Finishes w.system w.support s.val :=
  Proofs.SSA.ControlFlow.Hoare.progress_iff w s

theorem total_iff (w : Window S L E H Y) (s : w.Start) (q : Y → Prop) :
    (w.behavior s).total q ↔ w.pre q s.val ∧ Finishes w.system w.support s.val :=
  Proofs.SSA.ControlFlow.Hoare.total_iff w s q

/-- A concrete first exit in a deterministic system, classified as a
return, identifies the entire behavior even in the presence of cycles. -/
theorem done_of_exit (w : Window S L E H Y) (det : DeterministicSteps w.system)
    (s : w.Start) {es t y} (path : FirstExit w.system w.support s.val es t)
    (returns : w.normal (w.system.pc t) es t = .returned y) :
    w.behavior s = Behavior.done y :=
  Proofs.SSA.ControlFlow.Hoare.done_of_exit w det s path returns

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

section Handlers
variable {K : Type u} (dest : K → I)
    (w : Window S L E H (F j ⊕ Jump (fun l => F (dest l)))) (enter : F i → w.Start)
    (next : Kernel F X j k) (handle : ∀ l, Kernel F X (dest l) k)
    (p : Set (F i)) (q : F i → Set (F k ⊕ X))

/-- A typed jump has exactly the handler packet type. Discharge the
entry condition of the selected handler with the original input fixed. -/
theorem partial_link_iff :
    Typed.PartialCorrectness (Kernel.semantics F X).logic p
      (Kernel.link dest (w.fragment enter) next handle) q ↔
    ∀ a ∈ p, w.pre (· ∈ Kernel.beforeLink dest next handle False True q a) (enter a).val := by
  rw [Typed.partial_iff_le_wlp, Kernel.wlp_link, wlp_fragment]
  rfl

/-- Linking resumes a selected handler exactly once. In addition to
the handler obligations, the region itself must finish on every path. -/
theorem total_link_iff :
    Typed.TotalCorrectness (Kernel.semantics F X).logic p
      (Kernel.link dest (w.fragment enter) next handle) q ↔
    ∀ a ∈ p, w.pre (· ∈ Kernel.beforeLink dest next handle False False q a) (enter a).val ∧
      Finishes w.system w.support (enter a).val := by
  rw [Typed.total_iff_le_wp, Kernel.wp_link, wp_fragment]
  rfl

end Handlers

end Silmaril.SSA.ControlFlow.Window
