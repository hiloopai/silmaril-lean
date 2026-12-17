module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Names
import Silmaril.Proofs.SSA.PoolScripts.Pass
import Silmaril.Proofs.SSA.PoolScripts.Relabel
import Silmaril.Proofs.SSA.PoolScripts.Recover
import Silmaril.Proofs.SSA.PoolScripts.Join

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

variable {σ σ' : Cfg A S W F X} {out : Finish A S W F X} {n : ℕ}

theorem test_order (hv : Visible w D) {d : Finset A} {T : Tbl A W F} {a : A} {o : Option F}
    {c c' : Tree (thrSigF A F S).R X} {p : Part A W F} {Sp : Finset A → Set (Part A W F)}
    (h : LeR M sem Sp d c c' p) (hd : d ⊆ D) (ha : a ∈ D) (ht : Supports (↑D : Set A) T)
    (hp : supp p ⊆ D) (ho : ∀ f, o = some f → supp f ⊆ D) (hs : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T a c p o) (w.frame 0)) :
    PoolLeR M sem (w.test D) D (Cfg.one T a c p o) (Cfg.one T a c' p o) (w.atPos D 0) := by
  exact h.poolLeR_one _ hd ⟨named hv, ha, ht, hp, ho, supports_at (i := 0) hv.initial⟩ hs hf

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem finite_order {u v : E.Q} (h : PoolLeR M sem E D σ σ' u)
    (hr : (sys M sem E).Reach (D, σ, u) (t.withEnv v)) (hf : out.holds M sem E (t.withEnv v)) :
    ∃ t' : Core A S W F X, (sys M sem E).Reach (D, σ', u) (t'.withEnv v) ∧
      out.holds M sem E (t'.withEnv v) := by
  cases out with
  | cover =>
    obtain ⟨d, τ, hr⟩ := h.le.covers v ⟨_, _, hr⟩
    exact ⟨(d, τ), hr, trivial⟩
  | ended last =>
    obtain ⟨empty, rfl⟩ := hf
    obtain ⟨_, d, hr⟩ := h.le.ends _ v ⟨empty, _, hr⟩
    exact ⟨(d, _), hr, empty, rfl⟩
  | diverges =>
    obtain ⟨d, τ, hr, hf⟩ := h.le.divAt v ⟨_, _, hr, hf⟩
    exact ⟨(d, τ), hr, hf⟩
  | stuck =>
    obtain ⟨d, τ, hr, hf⟩ := h.stuck v ⟨_, _, hr, hf⟩
    exact ⟨(d, τ), hr, hf⟩

omit [∀ k, Nominal A (S.Arg k)] in
theorem match_word (h : PoolLeR M sem (w.test D) D σ σ' (w.atPos D 0))
    (len : ∀ i, w.active i ↔ i < n) (hs : xs 0 = (D, σ))
    (hl : ∀ i, w.active i → Pass M sem (xs i) (w.frame i) (w.line i) (xs (i+1)) (w.frame (i+1)))
    (ht : Steps M sem (w.frame n) (xs n) t) (hf : out.holds M sem (w.test D) (t.withEnv (w.atPos D n))) :
    ∃ ys ps t', ys 0 = (D, σ') ∧ Play M sem w D (fun π => ∀ a ∈ D, π a = a) ys ps ∧
      ps n • w.atPos D n = w.atPos D n ∧ Steps M sem (w.frame n) (ys n) t' ∧
      out.holds M sem (w.test D) (t'.withEnv (w.atPos D n)) := by
  have hr : (sys M sem (w.test D)).Reach (D, σ, w.atPos D 0) (t.withEnv (w.atPos D n)) :=
    (reach_iff (s := (D, σ)) len rfl).mpr
      ⟨xs, fun _ => 1, hs, raw_play D (fun _ _ => rfl) hl, one_smul _ _, ht⟩
  obtain ⟨t', hr', ho⟩ := finite_order h hr hf
  obtain ⟨ys, ps, st, hp, he, ht⟩ := (reach_iff (s := (D, σ')) len rfl).mp hr'
  exact ⟨ys, ps, t', st, hp, he, ht, ho⟩

omit [∀ k, Nominal A (S.Arg k)] in
theorem match_stream (h : PoolLe M sem (w.test D) D σ σ' (w.atPos D 0))
    (live : ∀ i, w.active i) (hs : xs 0 = (D, σ))
    (hl : ∀ i, Pass M sem (xs i) (w.frame i) (w.line i) (xs (i+1)) (w.frame (i+1))) :
    ∃ ys ps, ys 0 = (D, σ') ∧ Play M sem w D (fun π => ∀ a ∈ D, π a = a) ys ps := by
  have hi : Infs M sem (w.test D) D σ (w.atPos D 0) :=
    (inf_iff (s := (D, σ))).mpr ⟨live, xs, _, hs, raw_play D (fun _ _ => rfl) (fun i _ => hl i)⟩
  exact ((inf_iff (s := (D, σ'))).mp (h.infs hi)).2

variable [MulAction (FinPerm A) E.Q]

theorem replace_word (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (rc : Recording M sem E w xs q) (h₀ : Supports (↑D : Set A) (q 0))
    (len : ∀ i, w.active i ↔ i < n) (hs : xs 0 = (D, σ))
    (ord : PoolLeR M sem (w.test D) D σ σ' (w.atPos D 0)) (hj : JRel sem E u₀ (D, σ', q 0))
    (ht : Steps M sem (w.frame n) (xs n) t) (ho : out.holds M sem (w.test D) (t.withEnv (w.atPos D n))) :
    ∃ (ys : ℕ → Core A S W F X) (ps : ℕ → FinPerm A) (t' : Core A S W F X) (u₁ : Whole S E),
      ys 0 = (D, σ') ∧ Recording M sem E (w.relabel ps) ys (fun i => ps i • q i) ∧
      Steps M sem (w.frame n) (ys n) t' ∧
      (∀ i ≤ n, ps i • q i = q i) ∧ (∀ i < n, ((w.relabel ps).line i).label = (w.line i).label ∧
        ((w.relabel ps).line i).made = (w.line i).made) ∧
      JRel sem E u₁ (t'.withEnv (q n)) ∧ (sys M sem E).Reach u₀ u₁ ∧
      out.holds M sem (w.test D) (t'.withEnv (w.atPos D n)) := by
  obtain ⟨ys, ps, t', hy, play, eq, tailSteps, endPost⟩ := match_word ord len hs rc.pass ht ho
  have down := fun j i (lt : j < i) (hi : w.active i) => (len j).mpr (lt.trans ((len i).mp hi))
  have hv := visible hw hm hn hen rc.toBacking h₀ down
  have ha := reconstruct hw hm hn he hf hen rc.toBacking h₀ down play
  have on := fun i (hi : i < n) => (len i).mpr hi
  have fixed : ∀ i ≤ n, ps i • q i = q i := by
    intro i hi
    exact support_prefix hw hm hn hen rc.toBacking h₀ (fun j hj => on j (lt_of_lt_of_le hj hi))
      _ (play_fixes play on eq hi)
  have word : Word M sem E (D, σ', q 0) (t'.withEnv (q n)) (w.relabel ps) n := by
    refine ⟨ys, fun i => ps i • q i, t', ha, len, ?_, ?_, ?_⟩
    · simp only [hy, fixed 0 (Nat.zero_le n), Core.withEnv]
    · rw [← ha.frame n, fixed n le_rfl, rc.frame n]
      exact tailSteps
    · simp only [fixed n le_rfl]
  obtain ⟨u, hu, hr, _⟩ := join_word hw hm hj word
  refine ⟨ys, ps, t', u, hy, ha, tailSteps, fixed, ?_, hu, hr, endPost⟩
  intro i hi
  have eqs := play_literal play hv on eq hi
  exact ⟨eqs.2.2.2.1, eqs.2.2.1⟩

theorem replace_stream (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hn : M.NoInvent)
    (he : M.Equivariant) (hf : ∀ (π : FinPerm A) f p, p ∈ sem f → π • p ∈ sem (π • f))
    (hen : E.Named D) (rc : Recording M sem E w xs q) (h₀ : Supports (↑D : Set A) (q 0))
    (live : ∀ i, w.active i) (hs : xs 0 = (D, σ))
    (ord : PoolLe M sem (w.test D) D σ σ' (w.atPos D 0)) (hj : JRel sem E u₀ (D, σ', q 0)) :
    ∃ (ys : ℕ → Core A S W F X) (ps : ℕ → FinPerm A) (us : ℕ → Whole S E),
      ys 0 = (D, σ') ∧ us 0 = u₀ ∧ Play M sem w D (fun π => ∀ a ∈ D, π a = a) ys ps ∧
      (∀ i, JRel sem E (us i) ((ys i).withEnv (ps i • q i)) ∧
        Joined M sem E (us i) ((w.relabel ps).line i) (us (i+1))) ∧
      (w.marked → (sys M sem E).Inf u₀) ∧
      ((∀ i, (w.line i).outside = none) → (sys M sem E).Div u₀) := by
  obtain ⟨ys, ps, hy, hp⟩ := match_stream ord live hs (fun i => rc.pass i (live i))
  have r := reconstruct hw hm hn he hf hen rc.toBacking h₀ (fun j _ _ _ => live j) hp
  have start : (ys 0).withEnv (ps 0 • q 0) = (D, σ', q 0) := by
    rw [hy, hp.start, one_smul]
    rfl
  have hnew : JRel sem E u₀ ((ys 0).withEnv (ps 0 • q 0)) := start.symm ▸ hj
  obtain ⟨us, hu, ht⟩ := stitch hw hm r hnew
  have stream : Stream M sem E (D, σ', q 0) (w.relabel ps) := ⟨ys, _, r, live, start⟩
  refine ⟨ys, ps, us, hy, hu, hp, fun i => ?_, fun marks => join_inf hw hm hj stream marks,
    fun only => join_div hw hm hj (.inr ⟨_, stream, only⟩)⟩
  obtain ⟨a, b⟩ := ht i (fun k _ => live k)
  exact ⟨a, b (live i)⟩

end SSA.PoolScripts.Proofs
