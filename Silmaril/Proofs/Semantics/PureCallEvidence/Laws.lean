module

public import Silmaril.Semantics.PureCallEvidence.Defs
import Mathlib.Data.Set.Lattice.Indexed

public section
namespace Silmaril.Proofs.Semantics.PureCallEvidence

open Silmaril.Semantics.PureCallEvidence
open Silmaril.Semantics.TranslationCeiling (SoundOn)

variable {Fact Input Obs : Type*} (d : FiniteDerivations Fact Input Obs)
variable {ι : Type*} (family : ι → Set Fact)

theorem accepts_mono : Monotone d.accepts :=
  fun _ _ le _ ⟨used, support, included⟩ => ⟨used, support, fun f hf => le (included f hf)⟩

theorem accepts_iSup
    (cover : ∀ a o used, d.supports a o used →
      (∀ f ∈ used, f ∈ ⨆ i, family i) → ∃ i, ∀ f ∈ used, f ∈ family i) :
    d.accepts (⨆ i, family i) = ⨆ i, d.accepts (family i) := by
  apply le_antisymm
  · rintro ⟨a, o⟩ ⟨used, support, included⟩
    obtain ⟨i, hi⟩ := cover a o used support included
    exact le_iSup (fun i => d.accepts (family i)) i ⟨used, support, hi⟩
  · exact iSup_le fun i => accepts_mono d (le_iSup family i)

theorem accepts_iSup_directed [Nonempty ι] (directed : Directed (· ≤ ·) family) :
    d.accepts (⨆ i, family i) = ⨆ i, d.accepts (family i) := by
  apply accepts_iSup d family
  intro _ _ used support
  clear support
  induction used with
  | nil => exact fun _ => ‹Nonempty ι›.elim fun i => ⟨i, by simp⟩
  | cons f rest ih =>
    intro included
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (included f List.mem_cons_self)
    obtain ⟨j, hj⟩ := ih fun g hg => included g (List.mem_cons_of_mem f hg)
    obtain ⟨k, hik, hjk⟩ := directed i j
    refine ⟨k, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hik hi
    · exact hjk (hj g hg)

theorem accepts_iInf [Nonempty ι]
    (unique : ∀ a o {xs ys}, d.supports a o xs → d.supports a o ys → xs = ys) :
    d.accepts (⨅ i, family i) = ⨅ i, d.accepts (family i) := by
  apply le_antisymm
  · exact le_iInf fun i => accepts_mono d (iInf_le family i)
  · rintro ⟨a, o⟩ accepted
    obtain ⟨j⟩ := ‹Nonempty ι›
    obtain ⟨used, support, _⟩ := iInf_le (fun i => d.accepts (family i)) j accepted
    refine ⟨used, support, fun f hf => Set.mem_iInter.mpr fun i => ?_⟩
    obtain ⟨other, otherSupport, included⟩ := iInf_le (fun i => d.accepts (family i)) i accepted
    exact included f (unique a o support otherSupport ▸ hf)

variable {ABI Effect Result Result' : Type} {b c : Binding ABI Effect}

theorem graph_agrees_iff {defs pure : b.Interpretation} {known : Set b.Pure} :
    b.Agrees (b.graph defs known) pure ↔
      ∀ s ∈ known, ∀ arg, pure s arg = defs s arg := by
  constructor
  · exact fun agree s hs arg => agree ⟨s, arg, defs s arg⟩ ⟨hs, rfl⟩
  · rintro pointwise ⟨s, arg, result⟩ ⟨hs, eq⟩
    exact (pointwise s hs arg).trans eq

theorem agrees_iSup_iff {pure : b.Interpretation} {tables : ι → Set b.Fact} :
    b.Agrees (⨆ i, tables i) pure ↔ ∀ i, b.Agrees (tables i) pure := by
  constructor
  · exact fun agree i f hf => agree f (le_iSup tables i hf)
  · intro agree f hf
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
    exact agree i f hi

theorem execute_reindex_iff (r : Reindexing b c) {left : OpenReplies b} {right : OpenReplies c}
    {p : Program b Result} {q : Program c Result'} {o : Result} {o' : Result'}
    (equivariant : ∀ ys, Supports right q o' ys ↔
      ∃ xs, Supports left p o xs ∧ ys = xs.map r.fact)
    (facts : Set c.Fact) :
    (p, o) ∈ execute left (r.fact ⁻¹' facts) ↔ (q, o') ∈ execute right facts := by
  constructor
  · rintro ⟨xs, support, included⟩
    refine ⟨xs.map r.fact, (equivariant _).mpr ⟨xs, support, rfl⟩, ?_⟩
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact included x hx
  · rintro ⟨ys, support, included⟩
    obtain ⟨xs, xsSupport, rfl⟩ := (equivariant _).mp support
    exact ⟨xs, xsSupport, fun f hf => included _ (List.mem_map_of_mem hf)⟩

theorem execute_soundOn {openReplies : OpenReplies b} {facts : Set b.Fact}
    {pure : b.Interpretation} (agree : b.Agrees facts pure)
    (profile : SetRel (Program b Result) Result) :
    SoundOn profile (concrete openReplies pure) (execute openReplies facts) := by
  rintro ⟨p, result⟩ ⟨admitted, used, support, included⟩
  clear admitted
  change Supports openReplies p result used at support
  change p.interpret openReplies pure result
  induction support with
  | ret => rfl
  | @pureCall s arg reply next result used _ ih =>
    have same : pure s arg = reply := agree ⟨s, arg, reply⟩ (included _ List.mem_cons_self)
    change (next (pure s arg)).interpret openReplies pure result
    rw [same]
    exact ih fun f hf => included f (List.mem_cons_of_mem _ hf)
  | malloc allowed _ ih => exact ⟨_, allowed, ih included⟩
  | free allowed _ ih => exact ⟨_, allowed, ih included⟩

end Silmaril.Proofs.Semantics.PureCallEvidence
