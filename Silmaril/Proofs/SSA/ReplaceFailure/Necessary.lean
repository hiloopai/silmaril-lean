module

public import Silmaril.Proofs.SSA.ReplaceFailure.Observation

/-! Propagate the test through all typings. Equality premises of grade
transfer may use every rule. The original typing premise carries the test. -/

@[expose] public noncomputable section
namespace SSA.ReplaceFailure.Proofs
open Nom Ref SepAlg BaseStructure
open scoped Pointwise
variable {Γ : Ctx S} {l k : S.LTy} {L : LTyR I Γ l} {M : LTyR I Γ k}
  {t : RTm I Γ l (.lab k)} {r : RTm I Γ l .reg} {γ : I.env Γ} {P F : Assn I Γ}

theorem sound {j : Judg I E} (d : Der sg E j) : j.Valid := Weakening.sound d

private theorem guard_of_hit {w} (h : Hit r γ () w) :
    Drains (r.den γ) w ∨ w = emp ∧ Guard r γ := by
  cases r <;> first | exact h.elim | exact .inl h.1 | exact .inr ⟨h.1, h.2.1⟩

private theorem empty_of_hit {x w} (h : Hit t γ x w) : w = emp := by
  cases t <;> first | exact h.elim | exact h.1

private theorem frame_r (ht : TypReg L r P) (h : RegTest L r P) :
    RegTest (L.star F) r (P.star F) := by
  rintro γ w ⟨p, q, hp, hq, hj⟩ g
  have he : q = emp := (guard_of_hit g).elim (no_frame (ht γ) hp hj) (fun k => emp_right (k.1 ▸ hj))
  subst q
  obtain rfl := join_func hj (join_emp p)
  exact more_frame (h γ _ hp g) hq

private theorem frame_l (h : LabTest L t M) : LabTest (L.star F) t (M.star F) := by
  intro γ a w hw g
  rw [LTyR.at_star] at hw
  obtain ⟨p, q, hp, hq, hj⟩ := hw
  obtain rfl := emp_right (empty_of_hit g ▸ hj)
  obtain rfl := join_func hj (join_emp p)
  exact more_frame (h γ a _ hp g) hq

private theorem bind_r {s : RTm I Γ k .reg} (ht : LabTest L t M) (hs : RegTest M s P)
    (vt : TypLab L t M) (vs : TypReg M s P) : RegTest L (.slet t s) P := by
  rintro γ w hw ⟨rfl, _, h|⟨p, v⟩⟩
  · obtain ⟨B, x, hx, hd, g⟩ := h (supp γ)
    exact ht γ x emp (reached (vs γ) hw hx hd) g
  · obtain ⟨y, u, hu, hn⟩ := hs γ emp hw p
    obtain ⟨B, x, w, he, hne⟩ := v y u hn
    obtain ⟨D, z, f, hf, e, hd⟩ := he.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant) (supp γ)
    exact ⟨z, f, reached (vt γ y) hu hf hd, fun eq => hne (outcome_empty (eq ▸ e.symm))⟩

private theorem guard_false {m ε} (d : Der sg E (.reg m L r P ε)) (ro : E.pred .ro ε)
    (hp : emp ∈ P.sat γ) (g : Guard r γ) : False := by
  have test {s : RTm I Γ l .reg} (h : Der sg E (.reg m L s P ε)) : I.M.Ro (s.den γ) {emp} := by
    rintro _ rfl
    exact ((sound h γ).2 .ro ro).1 _ hp
  exact g.elim (fun h => h (test d)) (fun ⟨x, h⟩ => h (test (Weakening.redirect_der d x)))

private theorem new_name (γ : I.env Γ) : ∃ x : I.ty N, (emp : W) ∈ Assn.fresh.sat (γ, x) := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) γ)
  exact ⟨n, show Disjoint (supp (𝔸 := ℕ) n) (supp γ) from by rwa [supp_name, Finset.disjoint_singleton_left]⟩

set_option maxHeartbeats 2000000 in
theorem necessary {j : Judg I E} (d : Der sg E j) : Test j := by
  induction d
  all_goals try exact True.intro
  all_goals try assumption
  case lam ih => exact fun γ a w hw h => more_wk (ih (γ, a) w hw h.2)
  case sletReg t s ht hs => exact bind_r ht hs (sound t).typ (sound s).typ
  case subLab sub h => exact fun γ a w hw => h γ a w (sub.sound.1 γ a hw)
  case narrowLab sub h => exact fun γ a w hw g => more_sub sub (h γ a w hw g)
  case meet h h' =>
    intro γ a w hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (h γ a w) (h' γ a w)
  case frameLab h => exact frame_l h
  case exLab t _ h =>
    intro γ a w hw g
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    exact more_wk (h (γ, b) a w hb (hit_wk t γ b a w g))
  case thenLab h => simpa only [Test, LabTest, More, LTyR.at_seq] using h
  case eqEffectLab _ he _ _ h _ _ => simpa only [Test, LabTest, LTyR.at_eq_of_set_eq he] using h
  case observe s _ => exact observe_test (sound s).typ
  case bot => exact fun _ _ hw => hw.elim
  case conseq hp h => exact fun γ w hw => h γ w (hp γ hw)
  case narrowReg sub h => exact fun γ w hw g => more_sub sub (h γ w hw g)
  case or h g => exact fun γ w hw => hw.elim (h γ w) (g γ w)
  case exReg r _ _ h =>
    rintro γ w ⟨a, ha⟩ g
    exact more_wk (h (γ, a) w ha (hit_wk r γ a () w g))
  case thenReg h => simpa only [Test, RegTest, More, LTyR.at_seq] using h
  case frameReg s _ h => exact frame_r (sound s).typ h
  case roInv s ro _ _ _ _ =>
    rintro γ w ⟨p, q, ⟨hp, _⟩, _, hj⟩ g
    rcases guard_of_hit g with d|⟨rfl, k⟩
    · exact (not_ro d (((sound s γ).2 .ro ro).1 p hp q w hj)).elim
    · obtain rfl := emp_right (join_comm hj)
      exact (guard_false s ro hp k).elim
  case inhale h | inhaleTotal h =>
    rintro γ w hw ⟨rfl, _, a, u, hq, g⟩
    exact more_wk (h (γ, a) u ⟨u, emp, hq, hw, join_emp _⟩ g)
  case new h =>
    rintro γ w hw ⟨rfl, _, g⟩
    obtain ⟨x, hx⟩ := new_name γ
    exact more_wk (h (γ, x) emp ⟨hw, hx⟩ (g x))
  case exhale e _ _ h =>
    rintro γ w ⟨p, q, _, hq, j⟩ ⟨rfl, _, g⟩
    obtain rfl := emp_right j
    exact more_wk (h (γ, I.val e γ) emp ⟨hq, rfl⟩ (g _))
  case refillTotal e _ _ _ h =>
    rintro γ w ⟨p, q, _, hq, j⟩ ⟨rfl, _, g⟩
    obtain rfl := emp_right j
    obtain ⟨_, _, a, u, hu, k⟩ := g (I.val e γ)
    exact more_wk (more_wk (h ((γ, I.val e γ), a) u ⟨⟨u, emp, hu, hq, join_emp _⟩, rfl⟩ k))
  case newInhaleTotal h =>
    rintro γ w hw ⟨rfl, _, g⟩
    obtain ⟨x, hx⟩ := new_name γ
    obtain ⟨_, _, a, u, hu, k⟩ := g x
    exact more_wk (more_wk (h ((γ, x), a) u ⟨⟨u, emp, hu, hw, join_emp _⟩, hx⟩ k))
  all_goals first | exact fun _ _ _ g => False.elim g | exact fun _ _ _ _ g => False.elim g

end SSA.ReplaceFailure.Proofs
