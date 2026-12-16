module

public import Silmaril.Proofs.SSA.RADKL.Abstract
public import Silmaril.SSA.RADKL.Bridge.Thms
import Silmaril.Proofs.SSA.RADKL.Trace

/-! Single-transition evaluation, including abstract local publications.
For Dilute we undo pulling on the opening memory, where the new interval
was free. Collapsing that whole interval is monotone even off the support. -/

@[expose] public section

namespace SSA.RADKL.Proofs

variable {n : ℕ} {V X : Type} {μ θ : Mem n V} {a b w : View n}
  {p : Code n V X} {t : Trace n V} {e : Msg n V} {r : X}

private def back (e : Msg n V) (a : View n) : View n :=
  fun i => if i = e.loc ∧ a i ≤ e.time then min (a i) e.start else a i

private theorem ordered (i : Fin n) (le : a i ≤ b i) : back e a i ≤ back e b i := by
  unfold back
  split <;> split
  · exact min_le_min_right _ le
  · exact (min_le_left ..).trans le
  · rename_i no yes
    exact (no ⟨yes.1, le.trans yes.2⟩).elim
  · exact le

private theorem undo (hs : ValidMem θ) (sub : μ ⊆ θ) (mem : e ∈ θ) (new : e ∉ μ)
    (ha : Down μ a) : back e (pull e a) = a := by
  funext i
  by_cases eq : i = e.loc
  swap
  · simp [back, pull, eq]
  subst i
  obtain ⟨m, hit, key, time, _⟩ := ha e.loc
  have ne : m ≠ e := fun h => new (h ▸ hit)
  rcases hs.apart m (sub hit) e mem key ne with early | late
  · rw [time] at early
    by_cases eq : a e.loc = e.start
    · simp [back, pull, eq, (hs.segment e mem).le]
    · simp [back, pull, eq, early, early.trans (hs.segment e mem).le]
  · have lt := (late.trans_lt (hs.segment m (sub hit))).trans_eq time
    simp [back, pull, not_le_of_gt lt, ne_of_gt ((hs.segment e mem).trans lt)]

private noncomputable def image (e : Msg n V) (μ : Mem n V) : Mem n V :=
  letI := Classical.decEq (Msg n V)
  μ.image (pulled e)

private theorem retreat (hm : ValidMem μ) (hs : ValidMem θ) (sub : μ ⊆ θ) (mem : e ∈ θ)
    (new : e ∉ μ) : Matches (back e) (image e μ) μ := by
  classical
  refine ⟨fun _ _ i le => ordered i le, ?_⟩
  intro d hit
  obtain ⟨m, mem', rfl⟩ := Finset.mem_image.mp hit
  refine ⟨m, mem', rfl, rfl, ?_⟩
  change m.time = back e (pull e m.view) m.loc ∧ m.view ≤ back e (pull e m.view)
  rw [undo hs sub mem new (hm.causal m mem')]
  exact ⟨rfl, le_rfl⟩

private noncomputable def out (s : Site n V) (ms : List (Msg n V)) : Mem n V :=
  letI := Classical.decEq (Msg n V)
  ms.toFinset ∪ s.rest

private theorem site_one {s : Site n V} {ms} (eq : (s.fill ms).steps = [(μ, θ)]) :
    s.pre = [] ∧ s.post = [] ∧ μ = s.before ∧ θ = out s ms := by
  have len := congrArg List.length eq
  simp only [Site.fill, List.length_append, List.length_cons, List.length_map, List.length_nil] at len
  have pre : s.pre = [] := List.length_eq_zero_iff.mp (by omega)
  have post : s.post = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨pre, post, by simpa [Site.fill, pre, post, out] using eq.symm⟩

private def Returns (t : Trace n V) (p : Code n V X) (r : X) : Prop :=
  ∀ μ θ, t.steps = [(μ, θ)] → ∃ b, Eval μ p t.first b r

private theorem unchanged {s : Site n V} {ms ns}
    (h : Returns (s.fill ms) p r) : Returns (s.fill ns) p r := by
  intro μ θ eq
  obtain ⟨pre, post, rfl, _⟩ := site_one eq
  exact h _ (out s ms) (by simp [Site.fill, pre, post, out])

private theorem returns (tr : Abstract p t r) : Returns t p r := by
  induction tr with
  | seed h =>
    intro μ θ eq
    obtain ⟨ρ, hit, b, ev, _⟩ := witness h
    have same : (ρ, ρ) ∈ [(μ, θ)] := eq ▸ List.mem_map.mpr ⟨ρ, hit, rfl⟩
    have key : ρ = μ := congrArg Prod.fst (List.mem_singleton.mp same)
    subst ρ
    exact ⟨b, ev⟩
  | step prev rule ok ih =>
    cases rule with
    | tighten => exact unchanged ih
    | absorb => exact unchanged ih
    | dilute s d e _ _ new _ _ =>
      classical
      intro μ θ eq
      obtain ⟨pre, post, rfl, rfl⟩ := site_one eq
      have tgt : (s.before, out s [d, e]) ∈ (s.fill [d, e]).steps := by rw [eq]; simp
      obtain ⟨hm, hs, sub⟩ := ok.mem _ tgt
      have ha := ok.first _ tgt
      have mem : e ∈ out s [d, e] := by simp [out]
      let src := (s.fill [d]).pulled e
      have eq' : src.steps = [(image e s.before, image e (out s [d]))] := by
        simp [src, Site.fill, Trace.pulled, pre, post, image, out]
      obtain ⟨b, ev⟩ := ih _ _ eq'
      have fromMem : (image e s.before, image e (out s [d])) ∈ src.steps := by rw [eq']; simp
      have v := abstract_valid prev
      have le : s.first ≤ back e (pull e s.first) := (undo hs sub mem new ha).ge
      obtain ⟨z, run, _⟩ := transport ev (v.mem _ fromMem).1 (retreat hm hs sub mem new)
        (v.first _ fromMem) le
      exact ⟨z, run⟩

theorem evaluation (tr : Abstract p ⟨a, [(μ, θ)], w⟩ r) : ∃ b, Eval μ p a b r :=
  returns tr μ θ rfl

theorem value_iff_exit [Nom.Nominal ℕ V] [Nom.Nominal ℕ X] [Finite V]
    {c : Tick n} {h : RA.WStore ℕ V} (rep : Represents c μ a h) :
    (∃ θ w, Abstract p ⟨a, [(μ, θ)], w⟩ r) ↔ ∃ l, (raW ℕ V).Exits (lower p) h ∅ r l := by
  constructor
  · rintro ⟨θ, w, tr⟩
    obtain ⟨b, ev⟩ := evaluation tr
    obtain ⟨l, run, _⟩ := realize rep ev
    exact ⟨l, run⟩
  · rintro ⟨l, run⟩
    obtain ⟨_, b, ev, _⟩ := (exits_iff rep).mp run
    exact ⟨μ, b, .seed (sound ev rep.valid rep.down)⟩

end SSA.RADKL.Proofs
