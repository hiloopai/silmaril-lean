module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names
import Silmaril.Proofs.SSA.PoolScripts.Pass
import Silmaril.Proofs.SSA.PoolScripts.Sequence
import Mathlib.Tactic.Choose

public section
namespace SSA.PoolScripts.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

variable {w : Script A W F X} {D : Finset A} {i : ℕ} {π ρ : FinPerm A}

variable {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {s t : Core A S W F X} {g : Part A W F} {e : Line A W F X}
  {allow : FinPerm A → Prop} {xs : ℕ → Core A S W F X} {ps : ℕ → FinPerm A}
  {q : ℕ → Side S E}

variable {v v' : Apart S E} {u₀ u₁ : Whole S E}

omit [Nominal A X] in
private theorem capture {a : ℕ → Apart S E} {live : ℕ → Prop} {keep : ℕ → Option Bool → Prop}
    (h : ∀ i, live i → ∃ r, Relation.ReflTransGen (W3 M sem E).a (a i) r ∧
      (((W3 M sem E).b r (a (i+1)) ∧ keep i none) ∨
        ∃ b, (W3 M sem E).m r b (a (i+1)) ∧ keep i (some b))) :
    ∃ w : Script A W F X, w.active = live ∧
      Recording M sem E w (fun i => ((a i).1, (a i).2.1)) (fun i => (a i).2.2) ∧
      ∀ i, live i → keep i (w.line i).outside := by
  let xs i := ((a i).1, (a i).2.1)
  let q i := (a i).2.2
  let g i := (q i).2.1
  have line : ∀ i, ∃ e, live i → Source M sem E (q i) e (q (i+1)) ∧
      Pass M sem (xs i) (g i) e (xs (i+1)) (g (i+1)) ∧ keep i e.outside := by
    intro i
    by_cases hi : live i
    · obtain ⟨r, hs, event⟩ := h i hi
      rcases event with ⟨hm, hk⟩ | ⟨b, hm, hk⟩
      · obtain ⟨B, N, l, he, hp⟩ := (pass_iff (s := xs i) (t := xs (i+1))
          (fun x : Side S E => x.2.1) (BsThr M sem E) none (a := q i) (a' := q (i+1))).mp ⟨r, hs, hm⟩
        exact ⟨⟨B, N, l, none⟩, fun _ => ⟨he, hp, hk⟩⟩
      · obtain ⟨B, N, l, he, hp⟩ := (pass_iff (s := xs i) (t := xs (i+1))
          (fun x : Side S E => x.2.1) (fun x B N l y => BsEnv sem E x B N l b y)
          (some b) (a := q i) (a' := q (i+1))).mp ⟨r, hs, hm⟩
        exact ⟨⟨B, N, l, some b⟩, fun _ => ⟨he, hp, hk⟩⟩
    · exact ⟨⟨∅, ∅, .quiet, none⟩, fun a => (hi a).elim⟩
  choose l hl using line
  exact ⟨⟨g, l, live⟩, rfl, ⟨⟨fun _ => rfl, fun i hi => (hl i hi).1⟩,
    fun i hi => (hl i hi).2.1⟩, fun i hi => (hl i hi).2.2⟩

omit [Nominal A X] in
theorem record_word (h : (W3 M sem E).joined.Reach v v') :
    ∃ w n, Word M sem E v v' w n := by
  obtain ⟨n, a, b, h₀, hl, ht⟩ := finite_sequence (Sys3.reach_apart_iff (F := fun _ => False) |>.mpr h)
  obtain ⟨w, live, rc, _⟩ := capture (a := a) (live := fun i => i < n) (keep := fun _ _ => True)
    (fun i hi => by
      obtain ⟨r, hs, ev⟩ := hl i hi
      rcases ev with ⟨hm, _⟩ | hm
      · exact ⟨r, hs, .inl ⟨hm, trivial⟩⟩
      · exact ⟨r, hs, .inr ⟨_, hm, trivial⟩⟩)
  obtain ⟨he, hs⟩ := steps_drop ht
  rw [rc.frame n] at hs
  exact ⟨w, n, _, _, _, rc, fun _ => by rw [live], h₀, hs, by simp [Core.withEnv, ← he]⟩

omit [Nominal A X] in
theorem record_inf (h : (W3 M sem E).joined.Inf v) :
    ∃ w, Stream M sem E v w ∧ w.marked := by
  obtain ⟨a, b, h₀, hl, marks⟩ := infinite_sequence (Sys3.inf_apart_false_iff.mpr h)
  obtain ⟨w, live, rc, keep⟩ := capture (a := a) (live := fun _ => True)
    (keep := fun i o => b i = true → o = some true) (fun i _ => by
      obtain ⟨r, hs, ev⟩ := hl i
      rcases ev with ⟨hm, no⟩ | hm
      · exact ⟨r, hs, .inl ⟨hm, fun h => (no h).elim⟩⟩
      · exact ⟨r, hs, .inr ⟨_, hm, fun h => congrArg some h⟩⟩)
  have all : ∀ i, w.active i := by rw [live]; exact fun _ => trivial
  refine ⟨w, ⟨_, _, rc, all, h₀⟩, ?_⟩
  intro i
  obtain ⟨j, hj, hb⟩ := marks i
  exact ⟨j, hj, all j, keep j trivial hb⟩

/-- With the ambient moves turned off we count just sibling steps. -/
private def siblings (T : Sys3 (Apart S E)) : Sys (Apart S E) where
  step := T.a
  move x b y := b = true ∧ T.b x y
  bot := T.bot₁

omit [Nominal A X] in
private theorem sibling_reach (h : (W3 M sem E).joined.SReach v v') :
    (siblings (W3 M sem E)).Reach v v' := by
  exact Sys.rtg_mono (fun _ _ e => e.imp_right (fun hb => ⟨true, rfl, hb⟩)) h

omit [Nominal A X] in
private theorem sibling_word (h : (W3 M sem E).joined.SReach v v') :
    ∃ w n, Word M sem E v v' w n ∧ ∀ i < n, (w.line i).outside = none := by
  obtain ⟨n, a, b, h₀, hl, ht⟩ := finite_sequence (sibling_reach h)
  obtain ⟨w, live, rc, keep⟩ := capture (a := a) (live := fun i => i < n) (keep := fun _ o => o = none)
    (fun i hi => by
      obtain ⟨r, hs, _, hm⟩ := hl i hi
      exact ⟨r, hs, .inl ⟨hm, rfl⟩⟩)
  obtain ⟨he, hs⟩ := steps_drop ht
  rw [rc.frame n] at hs
  exact ⟨w, n, ⟨_, _, _, rc, fun _ => by rw [live], h₀, hs, by simp [Core.withEnv, ← he]⟩, keep⟩

omit [Nominal A X] in
private theorem sibling_stream (h : (W3 M sem E).InfB v) :
    ∃ w, Stream M sem E v w ∧ ∀ i, (w.line i).outside = none := by
  obtain ⟨I, h₀, next⟩ := h
  have hi : (siblings (W3 M sem E)).Inf v := by
    refine ⟨I, h₀, fun x hx => ?_⟩
    obtain ⟨_, _, st, hm, hn⟩ := next x hx
    exact ⟨_, _, sibling_reach st, ⟨rfl, hm⟩, hn⟩
  obtain ⟨a, b, h₀, hl, _⟩ := infinite_sequence hi
  obtain ⟨w, live, rc, keep⟩ := capture (a := a) (live := fun _ => True) (keep := fun _ o => o = none)
    (fun i _ => by
      obtain ⟨r, hs, _, hm⟩ := hl i
      exact ⟨r, hs, .inl ⟨hm, rfl⟩⟩)
  exact ⟨w, ⟨_, _, rc, by rw [live]; exact fun _ => trivial, h₀⟩, fun i => keep i trivial⟩

omit [Nominal A X] in
theorem record_div (h : (W3 M sem E).joined.Div v) : Divergent M sem E v := by
  rcases Sys3.div_cases (fun _ => False) h with ⟨r, hr, hd⟩ | ⟨r, hr, hb⟩ | hi
  · obtain ⟨w, n, word, sib⟩ := sibling_word hr
    exact .inl ⟨r, w, n, word, sib, .inl hd⟩
  · obtain ⟨w, n, word, sib⟩ := sibling_word hr
    exact .inl ⟨r, w, n, word, sib, .inr hb⟩
  · exact .inr (sibling_stream hi)

theorem cut_word (hw : NomSepAlg.W1 A W) (hs : Sound M sem E u₀)
    (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) (hr : (sys M sem E).Reach u₀ u₁) :
    ∃ v' w n, Word M sem E v v' w n ∧ JRel sem E u₁ v' ∧ u₁.1 = v'.1 := by
  obtain ⟨r, hr, hj, hd, _⟩ := (split_sim_sound hw).reach ⟨hj, hd, hs⟩ hr
  obtain ⟨w, n, word⟩ := record_word hr
  exact ⟨r, w, n, word, hj, hd⟩

theorem cut_inf (hw : NomSepAlg.W1 A W) (hs : Sound M sem E u₀)
    (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) (hr : (sys M sem E).Inf u₀) :
    ∃ w, Stream M sem E v w ∧ w.marked := by
  exact record_inf ((split_sim_sound hw).inf ⟨hj, hd, hs⟩ hr)

theorem cut_div (hw : NomSepAlg.W1 A W) (hs : Sound M sem E u₀)
    (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) (hr : (sys M sem E).Div u₀) :
    Divergent M sem E v := by
  exact record_div ((split_sim_sound hw).div ⟨hj, hd, hs⟩ hr)

end SSA.PoolScripts.Proofs
