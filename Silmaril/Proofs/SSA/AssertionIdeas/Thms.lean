module

public import Silmaril.SSA.AssertionIdeas.Defs

/-! # Typing is stable under locality. Equality requires more. -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionPowerset
open _root_.SSA _root_.SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X Y : Type u} {c d : Beh H X} {k l : X → Beh H Y}
  {P : Set H} {Q : Post H X} {R : Post H Y}

theorem raw_iInter {ι : Type*} [Nonempty ι] (c : Beh H X) (B : ι → Post H X) :
    raw c (fun x => ⋂ i, B i x) = ⋂ i, raw c (B i) := by
  ext h
  simp only [raw, Set.mem_ofPred_eq, Set.mem_iInter, Catastrophic.wp_iff]
  exact ⟨fun ⟨hs, hp⟩ i => ⟨hs, fun z hz => hp z hz i⟩,
    fun a => ⟨(a (Classical.arbitrary ι)).1, fun z hz i => (a i).2 z hz⟩⟩

theorem equation_iff_tests :
    Equation P c d Q ↔ P ⊆ raw c Q ∧ P ⊆ raw d Q ∧
      ∀ h ∈ P, ∀ z : X × H, Catastrophic.wp (· ≠ z) (c h) ↔ Catastrophic.wp (· ≠ z) (d h) := by
  constructor
  · exact fun e => ⟨e.left, e.right, fun _ hh _ => by rw [e.agrees hh]⟩
  rintro ⟨left, right, test⟩
  refine ⟨left, right, fun h hh => ?_⟩
  have a := (Catastrophic.wp_iff _).mp (left hh)
  have b := (Catastrophic.wp_iff _).mp (right hh)
  rw [← Catastrophic.defined_forget a.1, ← Catastrophic.defined_forget b.1]
  apply congrArg
  ext z
  have hz := test h hh z
  simp only [Catastrophic.wp_iff, a.1, b.1, ne_eq, not_false_eq_true, true_and] at hz
  grind

theorem seq_congr_at {h : H} (ok : h ∈ raw c Q)
    (same : ∀ x, Set.EqOn (k x) (l x) (Q x)) : seq c k h = seq c l h := by
  apply wp_ext
  intro F
  simp only [seq, Catastrophic.wp_bind]
  rw [Catastrophic.wp_iff (c h), Catastrophic.wp_iff (c h)]
  obtain ⟨safe, good⟩ := (Catastrophic.wp_iff _).mp ok
  constructor <;> rintro ⟨_, hk⟩ <;> refine ⟨safe, fun z hz => ?_⟩
  · rw [← same z.1 (good z hz)]; exact hk z hz
  · rw [same z.1 (good z hz)]; exact hk z hz

theorem Equation.seq (eq : Equation P c d Q) (next : ∀ x, Equation (Q x) (k x) (l x) R) :
    Equation P (seq c k) (seq d l) R := by
  constructor
  · rw [raw_seq]
    exact fun _ h => Catastrophic.wp_mono (fun z hz => (next z.1).left hz) (eq.left h)
  · rw [raw_seq]
    exact fun _ h => Catastrophic.wp_mono (fun z hz => (next z.1).right hz) (eq.right h)
  · intro h hh
    exact (seq_congr_at (eq.left hh) (fun x => (next x).agrees)).trans
      (congrArg (fun v : Catastrophic (X × H) => Catastrophic.bind v (fun z => l z.1 z.2)) (eq.agrees hh))

variable [SepAlg H]

/-- The two notions of weakest precondition coincide for every post
exactly when the original inclusion form of locality holds. -/
theorem local_iff (c : Beh H X) : Local c ↔ ∀ Q, raw c Q = wp c Q := by
  constructor
  · intro loc Q
    refine Set.Subset.antisymm ?_ (wp_subset_raw c Q)
    intro h hh g w j
    obtain ⟨safe, post⟩ := (Catastrophic.wp_iff _).mp hh
    exact Catastrophic.wp_mono (fun z ⟨a, mem, join⟩ => ⟨a, post (z.1, a) mem, join⟩)
      (loc h safe g w j)
  · intro he h safe
    have hh : h ∈ raw c (fun x => {a | Out c h x a}) :=
      (Catastrophic.wp_iff _).mpr ⟨safe, fun _ hz => hz⟩
    rw [he] at hh
    exact hh

theorem unframe (eq : Equal P c d Q) : Equation P c d Q := by
  exact ⟨eq.1.trans (wp_subset_raw c Q), eq.2.1.trans (wp_subset_raw d Q),
    fun h hh => eq.2.2 h hh emp h (join_emp h)⟩

/-- Strict locality on the specified precondition suffices. -/
theorem Equation.exact (eq : Equation P c d Q) (ec : Exact P c) (ed : Exact P d) :
    Equal P c d Q := by
  refine ⟨exact_triple ec ?_, exact_triple ed ?_, ?_⟩
  · exact fun _ hh x a ha => ((Catastrophic.wp_iff _).mp (eq.left hh)).2 (x, a) ha
  · exact fun _ hh x a ha => ((Catastrophic.wp_iff _).mp (eq.right hh)).2 (x, a) ha
  · intro h hh g w j
    rw [(exact_iff ..).mp ec h hh g w j, (exact_iff ..).mp ed h hh g w j]
    simp only [Out, eq.agrees hh]

/-- Framed equality is precisely original equality stable under every
assertion frame. Singleton frames recover preservation of the very same heap. -/
theorem framed_iff :
    Equal P c d Q ↔ ∀ F, Equation (star P F) c d (fun x => star (Q x) F) := by
  refine ⟨fun eq F => unframe (equal_frame eq F), fun e => ?_⟩
  have unpack (g : H) (z : X × H) (m : z.2 ∈ star (Q z.1) {g}) :
      ∃ a ∈ Q z.1, Join a g z.2 := by
    obtain ⟨a, _, ha, rfl, j⟩ := m
    exact ⟨a, ha, j⟩
  exact ⟨fun h hh g w j => Catastrophic.wp_mono (unpack g) ((e {g}).left ⟨h, g, hh, rfl, j⟩),
    fun h hh g w j => Catastrophic.wp_mono (unpack g) ((e {g}).right ⟨h, g, hh, rfl, j⟩),
    fun h hh g w j => (e {g}).agrees ⟨h, g, hh, rfl, j⟩⟩

end Silmaril.Proofs.SSA.AssertionIdeas
