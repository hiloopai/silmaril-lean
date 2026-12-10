module

public import Silmaril.Machine.Block.Paths.Defs
public import Silmaril.Machine.Trace
import Silmaril.Proofs.Machine.Block.Paths.Composition

/-! # Finite path comparison on admitted inputs -/

@[expose] public section
namespace Silmaril.Machine.Block.Paths

variable {S A L I E T B R K : Type} {s t : S} {es : List E} {y : Outcome S T}

theorem effects_append {X : Type} (observes : E → X → Prop) (xs ys : List E) (x : X) :
    effects observes (xs ++ ys) x ↔ effects observes xs x ∨ effects observes ys x := by
  simp only [effects, List.mem_append, or_and_right, exists_or]

@[simp] theorem idle_seq (p : Op S E T) : seq idle p = p := Proofs.idle_seq p

@[simp] theorem seq_idle (p : Op S E T) : seq p idle = p := Proofs.seq_idle p

theorem seq_assoc (p q r : Op S E T) : seq (seq p q) r = seq p (seq q r) :=
  Proofs.seq_assoc p q r

theorem seq_mono {p p' q q' : Op S E T} (hp : p ≤ p') (hq : q ≤ q') :
    seq p q ≤ seq p' q' := Proofs.seq_mono hp hq

/-- Resume at the actual intermediate state, or retain the terminal prefix unchanged. -/
theorem sequence_append (op : K → Op S E T) (xs ys : List K) :
    sequence op (xs ++ ys) = seq (sequence op xs) (sequence op ys) :=
  Proofs.sequence_append op xs ys

namespace ISA

variable {M : ISA S A L I E T} {post : S → Prop} {code : List (Occurrence L I)}

/-- Syntactic expansion, independent of image agreement. -/
theorem blocks_expand (M : ISA S A L I E T) (src : B → Source L I) (bs : List B) :
    sequence (M.blocks src) bs =
      sequence M.occurrence (compile (fun b => (src b).code) bs) :=
  Proofs.blocks_expand M src bs

/-- A source occurrence agrees with lookup at the actual PC, even for aliased labels. -/
theorem valid_decoded {o : Occurrence L I} (h : M.Valid post (o :: code) s) :
    M.decoded (M.pc s) = some o := by
  simp [decoded, h.2.1, show M.label (M.pc s) = o.label from h.1]

/-- A prefix can be observed even when no execution completes the suffix. -/
theorem prefix_simulation {suffix : List (Occurrence L I)}
    (h : M.Valid post (code ++ suffix) s) :
    sequence M.occurrence code s = M.steps code.length s :=
  Proofs.prefix_simulation h

/-- A source prefix has a dispatch run with the same log and tagged endpoint. -/
theorem prefix_runs {suffix : List (Occurrence L I)}
    (h : M.Valid post (code ++ suffix) s) (run : sequence M.occurrence code s es y) :
    Trace.Runs (system M.here M.dispatch).step (.ok s) es y :=
  Proofs.steps_runs (prefix_simulation h ▸ run)

/-- Both directions for the specified number of dispatches, short-circuiting terminals. -/
theorem sequence_simulation (h : M.Valid post code s) :
    sequence M.occurrence code s = M.steps code.length s :=
  prefix_simulation (suffix := []) (by simpa using h)

/-- Every normally reached intermediate state is certified for the remainder. -/
theorem valid_cut {suffix : List (Occurrence L I)} (h : M.Valid post (code ++ suffix) s)
    (run : sequence M.occurrence code s es (.ok t)) : M.Valid post suffix t :=
  Proofs.valid_cut h run

theorem sequence_post (h : M.Valid post code s)
    (run : sequence M.occurrence code s es (.ok t)) : post t :=
  Proofs.sequence_post h run

/-- A single path that stays inside until its final transfer covers the first boundary. -/
theorem block_first (U : L → Prop) {b : Source L I}
    (h : M.Valid (fun t => ¬ U (M.here t)) b.code s)
    (sub : ∀ o ∈ b.code, U o.label) :
    first M.here U M.dispatch s = sequence M.occurrence b.code s :=
  Proofs.block_first U h sub

variable {src : B → Source L I} {b : B} {g : Region S L B}

theorem block_simulation (h : M.Valid post (src b).code s) :
    M.blocks src b s = M.steps (src b).code.length s :=
  sequence_simulation h

/-- Equality of finite first exits, including tagged terminal outcomes and all events. -/
theorem region_composition (w : M.Wired src g) (hs : g.admit s) :
    first M.here g.support (M.routed src g) s = first M.here g.support M.dispatch s :=
  Proofs.region_composition w hs

theorem regions_iff {rs : R → Region S L B} {id : R} (w : M.Wired src (rs id)) :
    M.regions src rs id s es y ↔
      (rs id).admit s ∧ first M.here (rs id).support M.dispatch s es y := by
  unfold regions
  exact and_congr_right fun h => by rw [region_composition w h]

/-- Forget the boundary restriction to compose dispatch runs at a common state. -/
theorem regions_runs {rs : R → Region S L B} {id : R}
    (w : M.Wired src (rs id)) (run : M.regions src rs id s es y) :
    Trace.Runs (system M.here M.dispatch).step (.ok s) es y :=
  Proofs.firstExit_runs ((regions_iff w).mp run).2

end ISA
end Silmaril.Machine.Block.Paths
