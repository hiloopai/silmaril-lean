module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Pass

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

omit [Nominal A X]

/-- A simulation need only preserve *true* marks. Restrict the ambient
relation for one move so that even a false mark and the two name sets
are preserved by the author's merge simulation. -/
private def only (E : Pool.Env A W F X) (e : Line A W F X) (b : Bool) : Pool.Env A W F X :=
  ⟨E.Q, E.part, fun q B N l acc q' => acc = b ∧ E.move q B N l b q' ∧
    B = e.made ∧ N = e.learnt ∧ Projects l e.label⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem jrel_move (hj : JRel sem E u₀ v)
    (mv : E.Q → Finset A → Finset A → MvLbl A W F X → Bool → E.Q → Prop) :
    JRel sem ⟨E.Q, E.part, mv⟩ u₀ v := by
  cases hj with
  | mk h1 h2 h3 h4 h5 => exact .mk h1 h2 h3 h4 h5

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem jrel_only {b : Bool} : JRel sem (only E e b) u₀ v ↔ JRel sem E u₀ v := by
  exact ⟨fun h => jrel_move (E := only E e b) h E.move, fun h => jrel_move h (only E e b).move⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem source_only {x y : Side S E} {B N : Finset A} {l : MvLbl A W F X} {b : Bool}
    (h : BsEnv sem E x B N l b y) : BsEnv sem (only E ⟨B, N, l, some b⟩ b) x B N l b y := by
  cases h with
  | env mv hn ho hj => exact .env ⟨rfl, mv, rfl, rfl, .inl rfl⟩ hn ho hj
  | take mv hout ht hj hg => exact .take ⟨rfl, mv, rfl, rfl, .inr ⟨rfl, _, _, _, _, rfl⟩⟩ hout ht hj hg

theorem merge_stretch (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hj : JRel sem E u₀ v) (hs : Relation.ReflTransGen (W3 M sem E).a v v') :
    ∃ u₁, (sys M sem E).SReach u₀ u₁ ∧ JRel sem E u₁ v' := by
  induction hs with
  | refl => exact ⟨_, .refl, hj⟩
  | tail _ hs ih =>
    obtain ⟨u, hr, hj⟩ := ih
    obtain ⟨_, st, hj⟩ := (merge_sim hw hm).step _ _ _ hj (.inl hs)
    exact ⟨_, hr.tail st, hj⟩

theorem merge_event (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) {x y : Side S E}
    (hs : Source M sem E x e y) (hp : Pass M sem s x.2.1 e t y.2.1)
    (hj : JRel sem E u₀ (s.withEnv x)) :
    ∃ u₁, Joined M sem E u₀ e u₁ ∧ JRel sem E u₁ (t.withEnv y) := by
  obtain ⟨B, N, l, b⟩ := e
  cases b with
  | none =>
    obtain ⟨r, hr, hb⟩ := (pass_iff (fun v : Side S E => v.2.1) (BsThr M sem E) none).mpr
      ⟨B, N, l, hs, hp⟩
    obtain ⟨u, st, hj⟩ := merge_stretch hw hm hj hr
    obtain ⟨z, step, hj'⟩ := (merge_sim hw hm).step r u _ hj (.inr hb)
    exact ⟨z, ⟨u, st, step⟩, hj'⟩
  | some b =>
    let H := only E ⟨B, N, l, some b⟩ b
    obtain ⟨r, hr, he⟩ := (pass_iff (fun v : Side S E => v.2.1)
      (fun x B N l y => BsEnv sem H x B N l b y) (some b)).mpr ⟨B, N, l, source_only hs, hp⟩
    obtain ⟨u, st, hj⟩ := merge_stretch hw hm hj hr
    have hjH : JRel sem H u r := jrel_only.mpr hj
    obtain ⟨b', z, mv, _, hj'⟩ := (merge_sim (E := H) hw hm).move r u b _ hjH he
    refine ⟨z, ⟨u, st, ?_⟩, jrel_only.mp hj'⟩
    cases mv with
    | mk fit legal move fit' hd => exact .mk fit legal.2 move fit' hd

theorem stitch (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (h : Recording M sem E w xs q) (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) :
    ∃ us : ℕ → Whole S E, us 0 = u₀ ∧ ∀ i, (∀ k < i, w.active k) →
      JRel sem E (us i) ((xs i).withEnv (q i)) ∧
      (w.active i → Joined M sem E (us i) (w.line i) (us (i+1))) := by
  let good i u := JRel sem E u ((xs i).withEnv (q i))
  have next : ∀ i u, ∃ v, good i u → w.active i →
      Joined M sem E u (w.line i) v ∧ good (i+1) v := by
    intro i u
    by_cases hx : good i u ∧ w.active i
    · have hp := h.pass i hx.2
      rw [← h.frame i, ← h.frame (i+1)] at hp
      obtain ⟨y, hy⟩ := merge_event hw hm (h.source i hx.2) hp hx.1
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨u, fun a b => (hx ⟨a,b⟩).elim⟩
  let us : ℕ → Whole S E := Nat.rec u₀ (fun i u => (next i u).choose)
  have ok : ∀ i, (∀ k < i, w.active k) → good i (us i) := by
    intro i
    induction i with
    | zero => exact fun _ => hj
    | succ i ih =>
      intro hi
      exact ((next i (us i)).choose_spec (ih (fun k hk => hi k (Nat.lt_succ_of_lt hk)))
        (hi i (Nat.lt_succ_self _))).2
  exact ⟨us, rfl, fun i hi => ⟨ok i hi, fun hk => ((next i (us i)).choose_spec (ok i hi) hk).1⟩⟩

omit [∀ k, Nominal A (S.Arg k)] in
theorem joined_move (h : Joined M sem E u₀ e u₁) {b : Bool} (hb : e.outside = some b) :
    ∃ r, (sys M sem E).SReach u₀ r ∧ (sys M sem E).move r b u₁ := by
  obtain ⟨r, hs, hv⟩ := h
  rw [hb] at hv
  refine ⟨r, hs, ?_⟩
  cases hv with
  | mk fit legal move fit' hd => exact .mk fit legal.1 move fit' hd

omit [∀ k, Nominal A (S.Arg k)] in
theorem joined_step (h : Joined M sem E u₀ e u₁) (hb : e.outside = none) :
    ∃ r, (sys M sem E).SReach u₀ r ∧ (sys M sem E).step r u₁ := by
  obtain ⟨r, hs, hv⟩ := h
  rw [hb] at hv
  exact ⟨r, hs, hv⟩

omit [∀ k, Nominal A (S.Arg k)] in
private theorem joined_reach (h : Joined M sem E u₀ e u₁) : (sys M sem E).Reach u₀ u₁ := by
  cases ho : e.outside with
  | none =>
    obtain ⟨_, hs, ht⟩ := joined_step h ho
    exact hs.reach.trans (.step ht)
  | some b =>
    obtain ⟨_, hs, ht⟩ := joined_move h ho
    exact hs.reach.trans (.move ht)

omit [∀ k, Nominal A (S.Arg k)] in
private theorem reaches {us : ℕ → Whole S E} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → Joined M sem E (us k) (w.line k) (us (k+1))) :
    (sys M sem E).Reach (us i) (us j) := by
  induction j, hij using Nat.le_induction with
  | base => exact .refl _
  | succ j hj ih =>
    exact (ih (fun k hi hk => h k hi (Nat.lt_succ_of_lt hk))).trans
      (joined_reach (h _ hj (Nat.lt_succ_self _)))

theorem join_word (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) {n : ℕ}
    (hj : JRel sem E u₀ v) (word : Word M sem E v v' w n) :
    ∃ u₁, JRel sem E u₁ v' ∧ (sys M sem E).Reach u₀ u₁ ∧
      ((∀ i < n, (w.line i).outside = none) → (sys M sem E).SReach u₀ u₁) := by
  obtain ⟨xs, q, t, h, len, rfl, tailSteps, rfl⟩ := word
  obtain ⟨us, rfl, hit⟩ := stitch hw hm h hj
  have ok := (hit n (fun k hk => (len k).mpr hk)).1
  obtain ⟨z, st, hz⟩ := merge_stretch hw hm ok
    (steps_lift (f := fun y : Side S E => y.2.1) (a := q n) (h.frame n) tailSteps)
  have on : ∀ k < n, Joined M sem E (us k) (w.line k) (us (k+1)) :=
    fun k hk => (hit k (fun l hl => (len l).mpr (hl.trans hk))).2 ((len k).mpr hk)
  refine ⟨z, hz, (reaches (Nat.zero_le n) (fun i _ hi => on i hi)).trans st.reach, fun hb => ?_⟩
  have hsteps : ∀ k ≤ n, (sys M sem E).SReach (us 0) (us k) := by
    intro k
    induction k with
    | zero => exact fun _ => .refl
    | succ k ih =>
      intro hk
      obtain ⟨_, hs, ht⟩ := joined_step (on k hk) (hb k hk)
      exact ((ih (Nat.le_of_lt hk)).trans hs).tail ht
  exact (hsteps n le_rfl).trans st

omit [∀ k, Nominal A (S.Arg k)] in
theorem joined_inf {us : ℕ → Whole S E} (marks : w.marked)
    (h : ∀ i, Joined M sem E (us i) (w.line i) (us (i+1))) : (sys M sem E).Inf (us 0) := by
  refine ⟨fun u => ∃ i, u = us i, ⟨0, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hij, _, hm⟩ := marks i
  obtain ⟨r, hs, hv⟩ := joined_move (h j) hm
  exact ⟨r, _, (reaches hij (fun k _ _ => h k)).trans hs.reach, hv, j+1, rfl⟩

theorem join_inf (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hj : JRel sem E u₀ v) (stream : Stream M sem E v w) (marks : w.marked) :
    (sys M sem E).Inf u₀ := by
  obtain ⟨xs, q, h, live, rfl⟩ := stream
  obtain ⟨us, rfl, hit⟩ := stitch hw hm h hj
  exact joined_inf marks (fun i => (hit i (fun k _ => live k)).2 (live i))

theorem join_div (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hj : JRel sem E u₀ v) (h : Divergent M sem E v) : (sys M sem E).Div u₀ := by
  rcases h with ⟨r, w, n, word, sib, tailDiv⟩ | ⟨w, ⟨xs, q, h, live, rfl⟩, sib⟩
  · obtain ⟨u, hu, _, st⟩ := join_word hw hm hj word
    refine Sys.Div.of_sreach (st sib) ((merge_sim hw hm).div hu ?_)
    rcases tailDiv with hd | hb
    · exact Sys3.div_joined_of_apart hd
    · exact ⟨fun y => y = r, rfl, fun _ eq => eq.symm ▸ .inl (.inr hb)⟩
  · refine (merge_sim hw hm).div hj (Sys3.div_joined_of_infB ?_)
    refine ⟨fun v => ∃ i, v = (xs i).withEnv (q i), ⟨0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hp := h.pass i (live i)
    have he := h.source i (live i)
    rw [← h.frame i, ← h.frame (i+1)] at hp
    unfold Source at he
    rw [sib] at he
    obtain ⟨r, st, hv⟩ := (pass_iff (fun x : Side S E => x.2.1) (BsThr M sem E) (w.line i).outside).mpr
      ⟨_, _, _, he, hp⟩
    exact ⟨r, _, Sys.rtg_mono (fun _ _ a => .inl a) st, hv, i+1, rfl⟩

end SSA.PoolScripts.Proofs
