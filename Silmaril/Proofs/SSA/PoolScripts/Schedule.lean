module

public import Silmaril.SSA.PoolScripts.Defs
import Silmaril.Proofs.SSA.PoolScripts.Join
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

variable {l : Option (PoolTraces.Letter E)}

omit [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F] [Nominal A X] in
private theorem gate_move {x y : E.Q} {B N : Finset A} {a : MvLbl A W F X} {b : Bool}
    (h : (gate E l).move x B N a b y) : E.move x B N a b y := by
  obtain ⟨e, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact e.legal

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem gate_sys {b : Bool} (h : (sys M sem (gate E l)).move u₀ b u₁) :
    (sys M sem E).move u₀ b u₁ := by
  change EMove sem E.part _ u₀ u₁ at h
  cases h with
  | mk fit mv act fit' hd => exact .mk fit (gate_move mv) act fit' hd

private theorem sound_gate (hs : Sound M sem E u₀) : Sound M sem (gate E l) u₀ := by
  intro v hr
  have reach : (sys M sem E).Reach u₀ v := Sys.rtg_mono (fun _ _ e => by
    rcases e with st | ⟨b, mv⟩
    · exact .inl st
    · exact .inr ⟨b, gate_sys mv⟩) hr
  exact ⟨(hs v reach).fits, (hs v reach).nofault, (hs v reach).sup⟩

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem gate_rel : JRel sem (gate E l) u₀ v ↔ JRel sem E u₀ v := by
  exact ⟨fun h => jrel_move (E := gate E l) h E.move, fun h => jrel_move h (gate E l).move⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem tick_reach (h : Tick M sem E u₀ l u₁) : (sys M sem E).Reach u₀ u₁ := by
  cases l with
  | none => exact .step h
  | some e => exact .move (gate_sys h)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem tick_of_move {b : Bool} (h : (sys M sem E).move u₀ b u₁) :
    ∃ e : PoolTraces.Letter E, e.mark = b ∧ Tick M sem E u₀ (some e) u₁ := by
  cases h with
  | mk fit mv act fit' hd =>
    let e : PoolTraces.Letter E := ⟨_, _, _, _, b, _, mv⟩
    exact ⟨e, rfl, .mk fit ⟨e, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ act fit' hd⟩

omit [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
private theorem original {x y : Side S E} {B N : Finset A} {a : MvLbl A W F X}
    {b : Bool} (h : BsEnv sem E x B N a b y) :
    ∃ l, E.move x.2.2 B N l b y.2.2 ∧ Projects l a := by
  cases h with
  | env h _ _ _ => exact ⟨_, h, .inl rfl⟩
  | take h _ _ _ _ => exact ⟨_, h, .inr ⟨rfl, _, _, _, _, rfl⟩⟩

private theorem cut_one (hw : NomSepAlg.W1 A W) (hs : Sound M sem E u₀)
    (hj : JRel sem E u₀ v) (hd : u₀.1 = v.1) (h : Tick M sem E u₀ l u₁) :
    ∃ v', CutTick M sem E v l v' ∧ JRel sem E u₁ v' ∧ u₁.1 = v'.1 := by
  cases l with
  | none =>
    obtain ⟨_, st, hj, hd, _⟩ := (split_sim_sound hw).step _ _ _ ⟨hj, hd, hs⟩ h
    exact ⟨_, st, hj, hd⟩
  | some e =>
    obtain ⟨b, r, mv, _, hJ, hD, _⟩ := (split_sim_sound (E := gate E (some e)) hw).move
      _ _ _ _ ⟨gate_rel.mpr hj, hd, sound_gate hs⟩ h
    have eq : b = e.mark := by
      cases mv with
      | mk _ he _ _ _ =>
        obtain ⟨_, ⟨e', eq, _, _, _, _, hb, _⟩, _⟩ := original (E := gate E (some e)) he
        exact hb.trans (congrArg PoolTraces.Letter.mark (Option.some.inj eq).symm)
    subst b
    exact ⟨r, mv, gate_rel.mp hJ, hD⟩

theorem cut_schedule (hw : NomSepAlg.W1 A W) {us : ℕ → Whole S E} {live : ℕ → Prop}
    {events : ℕ → Option (PoolTraces.Letter E)} (hs : Sound M sem E (us 0))
    (hj : JRel sem E (us 0) v) (hd : (us 0).1 = v.1)
    (hr : ∀ i, live i → Tick M sem E (us i) (events i) (us (i+1))) :
    ∃ vs : ℕ → Apart S E, vs 0 = v ∧ ∀ i, (∀ j < i, live j) →
      JRel sem E (us i) (vs i) ∧ (us i).1 = (vs i).1 ∧
      (live i → CutTick M sem E (vs i) (events i) (vs (i+1))) := by
  let ok i x := JRel sem E (us i) x ∧ (us i).1 = x.1 ∧ Sound M sem E (us i)
  obtain ⟨vs, h₀, h⟩ := follow (ok := ok) (live := live) (x := v)
    (edge := fun i x y => CutTick M sem E x (events i) y) ⟨hj, hd, hs⟩ (by
      rintro i x ⟨a, b, s⟩ hi
      obtain ⟨y, hy, ha, hb⟩ := cut_one hw s a b (hr i hi)
      exact ⟨y, hy, ha, hb, s.reach (tick_reach (hr i hi))⟩)
  exact ⟨vs, h₀, fun i hi => ⟨(h i hi).1.1, (h i hi).1.2.1, (h i hi).2⟩⟩

omit [Nominal A X] in
private theorem join_one (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    (hj : JRel sem E u₀ v) (h : CutTick M sem E v l v') :
    ∃ u₁, Tick M sem E u₀ l u₁ ∧ JRel sem E u₁ v' := by
  cases l with
  | none => exact (merge_sim hw hm).step _ _ _ hj h
  | some e =>
    obtain ⟨b, x, mv, _, hj⟩ := (merge_sim (E := gate E (some e)) hw hm).move _ _ _ _ (gate_rel.mpr hj) h
    have eq : b = e.mark := by
      cases mv with
      | mk _ legal _ _ _ =>
        obtain ⟨e', eq, _, _, _, _, hb, _⟩ := legal
        exact hb.trans (congrArg PoolTraces.Letter.mark (Option.some.inj eq).symm)
    subst b
    exact ⟨x, mv, gate_rel.mp hj⟩

omit [Nominal A X] in
theorem join_schedule (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    {vs : ℕ → Apart S E} {live : ℕ → Prop} {events : ℕ → Option (PoolTraces.Letter E)}
    (hj : JRel sem E u₀ (vs 0))
    (hr : ∀ i, live i → CutTick M sem E (vs i) (events i) (vs (i+1))) :
    ∃ us : ℕ → Whole S E, us 0 = u₀ ∧ ∀ i, (∀ j < i, live j) →
      JRel sem E (us i) (vs i) ∧ (live i → Tick M sem E (us i) (events i) (us (i+1))) := by
  refine follow (ok := fun i u => JRel sem E u (vs i))
    (edge := fun i x y => Tick M sem E x (events i) y) hj ?_
  exact fun i _ h hi => join_one hw hm h (hr i hi)

omit [Nominal A X]

private theorem source_unrestrict {x y : Side S E}
    (h : Source M sem (gate E l) x e y) : Source M sem E x e y := by
  have env : ∀ {x y : Side S (gate E l)} {B N a b},
      BsEnv sem (gate E l) x B N a b y → BsEnv sem E x B N a b y := by
    intro _ _ _ _ _ _ h
    cases h with
    | env mv hn ho hj => exact .env (gate_move mv) hn ho hj
    | take mv ho ht hj hg => exact .take (gate_move mv) ho ht hj hg
  have thr : ∀ {x y : Side S (gate E l)} {B N a},
      BsThr M sem (gate E l) x B N a y → BsThr M sem E x B N a y := by
    intro _ _ _ _ _ h
    cases h with
    | mk st hj => exact .mk st hj
  unfold Source at h ⊢
  cases hb : e.outside <;> rw [hb] at h
  · exact thr h
  · exact env h

theorem boundary_iff {x y : Side S E} :
    Boundary M sem E (s.withEnv x) l (t.withEnv y) ↔
      ∃ e, e.outside = l.map PoolTraces.Letter.mark ∧
        Source M sem (gate E l) x e y ∧ Pass M sem s x.2.1 e t y.2.1 := by
  let f := fun x : Side S E => x.2.1
  constructor
  · rintro ⟨r, hr, hm⟩
    cases l with
    | none =>
      obtain ⟨B, N, a, h, hp⟩ := (pass_iff f (BsThr M sem E) none).mp ⟨r, hr, hm⟩
      refine ⟨⟨B, N, a, none⟩, rfl, ?_, hp⟩
      cases h with
      | mk st prod => exact .mk st prod
    | some el =>
      obtain ⟨B, N, a, h, hp⟩ := (pass_iff f (fun x B N l y => BsEnv sem (gate E (some el)) x B N l el.mark y)
        (some el.mark)).mp ⟨r, hr, hm⟩
      exact ⟨⟨B, N, a, some el.mark⟩, rfl, h, hp⟩
  · rintro ⟨⟨B, N, a, b⟩, eq, h, hp⟩
    change b = _ at eq
    subst b
    cases l with
    | none =>
      exact (pass_iff f (BsThr M sem E) none).mpr ⟨B, N, a, source_unrestrict h, hp⟩
    | some el =>
      exact (pass_iff f (fun x B N l y => BsEnv sem (gate E (some el)) x B N l el.mark y)
        (some el.mark)).mpr ⟨B, N, a, h, hp⟩

theorem record_trace {live : ℕ → Prop} {events : ℕ → Option (PoolTraces.Letter E)} :
    (∀ i, live i → Boundary M sem E ((xs i).withEnv (q i)) (events i)
        ((xs (i+1)).withEnv (q (i+1)))) ↔
      ∃ w, w.active = live ∧ Recording M sem E w xs q ∧ Prescribed M sem E w q events := by
  constructor
  · intro h
    have get : ∀ i, ∃ e, live i → e.outside = (events i).map PoolTraces.Letter.mark ∧
        Source M sem (gate E (events i)) (q i) e (q (i+1)) ∧
        Pass M sem (xs i) (q i).2.1 e (xs (i+1)) (q (i+1)).2.1 := by
      intro i
      by_cases hi : live i
      · obtain ⟨e, he⟩ := boundary_iff.mp (h i hi)
        exact ⟨e, fun _ => he⟩
      · exact ⟨⟨∅, ∅, .quiet, none⟩, fun hh => (hi hh).elim⟩
    choose f hf using get
    exact ⟨⟨fun i => (q i).2.1, f, live⟩, rfl, ⟨⟨fun _ => rfl,
      fun i hi => source_unrestrict (hf i hi).2.1⟩, fun i hi => (hf i hi).2.2⟩,
      fun i hi => ⟨(hf i hi).1, (hf i hi).2.1⟩⟩
  · rintro ⟨w, rfl, h, spec⟩ i hi
    exact boundary_iff.mpr ⟨_, (spec i hi).1, (spec i hi).2, by rw [h.frame, h.frame]; exact h.pass i hi⟩

theorem stitch_trace (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a)
    {events : ℕ → Option (PoolTraces.Letter E)} (h : Recording M sem E w xs q)
    (trace : Prescribed M sem E w q events) (hj : JRel sem E u₀ ((xs 0).withEnv (q 0))) :
    ∃ us : ℕ → Whole S E, us 0 = u₀ ∧ ∀ i, (∀ j < i, w.active j) →
      JRel sem E (us i) ((xs i).withEnv (q i)) ∧
      (w.active i → ∃ r, (sys M sem E).SReach (us i) r ∧ Tick M sem E r (events i) (us (i+1))) := by
  refine follow (ok := fun i u => JRel sem E u ((xs i).withEnv (q i)))
    (edge := fun i u v => ∃ r, (sys M sem E).SReach u r ∧ Tick M sem E r (events i) v) hj ?_
  intro i u hu hi
  obtain ⟨r, hs, ht⟩ := record_trace.mpr ⟨w, rfl, h, trace⟩ i hi
  obtain ⟨z, st, hz⟩ := merge_stretch hw hm hu hs
  have tick : CutTick M sem E r (events i) ((xs (i+1)).withEnv (q (i+1))) := by
    cases e : events i <;> rw [e] at ht
    · exact .inr ht
    · exact ht
  obtain ⟨y, hv, hy⟩ := join_one hw hm hz tick
  exact ⟨y, ⟨z, st, hv⟩, hy⟩

end SSA.PoolScripts.Proofs
