module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Typed
public import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Simulation

public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs

open _root_.SSA

open Ref Nom SepAlg AssertionCompleteness

local notation "I" => ActiveLoop.model
local notation "p" => select ActiveLoop.model.M
variable {Γ : Ctx sig} {l k j j' : sig.LTy}

variable {K : LTyR I Γ k} {M : LTyR I Γ j} {b : ℕ}
    {s s' : RTm I Γ l (.lab k)} {t t' : RTm I Γ (.prod k j) (.lab j)}

private def Input (M : LTyR I Γ j) (γ : model.env Γ) (b : ℕ) (x : model.lab j) (i : ℕ) :=
  (M.at γ x).Nonempty ∧ b ≤ i ∧ Small i γ ∧ Small i x

private theorem back {γ : model.env Γ} (ht : TypLab (.prod K M) t M)
    (x i a n) (hp : Input M γ b x i) (q : Path p (t.den γ x) i (some (.inr a)) n) :
    Input M γ b a n := by
  obtain ⟨⟨w, hw⟩, hi, hg, hx⟩ := hp
  obtain ⟨hv, hv'⟩ := post (L := .prod K M) (x := .inr a) hg (lab_supp t hg hx) (ht γ x) hw q
  exact ⟨hv, hi.trans (mono q), small_mono (mono q) hg, small_inr.mp hv'⟩

theorem cong_fix (ht : TypLab (.prod K M) t M)
    (hs : LabelSame b s s' K) (h : LabelSame b t t' M) :
    LabelSame b (.fix s t) (.fix s' t') M := by
  intro γ x w hw i hi hg hx
  have ho a u y v (ha : Input M γ b a u) (q : Path p (t.den γ a) u (some (.inl y)) v) :
      Input K γ b y v := by
    obtain ⟨⟨w, hw⟩, hu, hg, hx⟩ := ha
    obtain ⟨hh, hy⟩ := post (L := .prod K M) (x := .inl y) hg (lab_supp t hg hx) (ht γ a) hw q
    exact ⟨hh, hu.trans (mono q), small_mono (mono q) hg, small_inl.mp hy⟩
  have start : Input M γ b x i := ⟨⟨w, hw⟩, hi, hg, hx⟩
  apply bind (loop_congr (back ht) (fun a u ⟨⟨w, hw⟩, hi, hg, hx⟩ => h γ a w hw u hi hg hx) start)
  intro y n q
  obtain ⟨⟨w, hw⟩, hi, hg, hx⟩ := loop_post (back ht) ho start q
  exact hs γ y w hw n hi hg hx

theorem unique {O : sig.Ty} {M : LTyR I (O :: Γ) j} {u : RTm I Γ l (.lab j)}
    (ρ : model.ty O → model.ty O → Prop)
    (hρ : ∀ (π : FinPerm ℕ) m n, ρ m n → ρ (π • m) (π • n))
    (wf : WellFounded ρ) (ht : TypLab (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : LabelSame b u (t.ssubst (.pair s u)) M.ex)
    (big : capacity Γ + width j.erase + 2 * width O ≤ b) :
    LabelSame b u (.fix s t) M.ex := by
  intro γ x w hw i hi hg hx
  rw [LTyR.at_ex] at hw
  obtain ⟨n, hn⟩ := hw
  obtain ⟨π, _, hn', hm⟩ := variant_witness ∅ (by simp) (by simp) hg hx (big.trans hi) hn
  suffices ∀ n x w i, b ≤ i → Small i γ → Small i x → Small i n → w ∈ M.at (γ, n) x →
      Same p (u.den γ x) ((RTm.fix s t).den γ x) i from this _ _ _ _ hi hg hx hn' hm
  intro n
  induction n using wf.induction with
  | h n ih =>
    intro x w i hi hg hx hn hw
    have hm : w ∈ M.ex.at γ x := by rw [LTyR.at_ex]; exact ⟨n, hw⟩
    refine trans (hu γ x w hm i hi hg hx) ?_
    rw [RTm.den_fix_beta, RTm.den_ssubst, RTm.den_ssubst]
    apply bind refl
    rintro (z | a) i' q
    · exact refl
    · have he := ht (γ, n) x
      rw [RTm.den_wk] at he
      obtain ⟨⟨v, hv⟩, ha⟩ := post (L := .prod K.wk (M.lower ρ hρ)) (x := .inr a)
        (small_pair hg hn) (lab_supp t hg hx) he hw q
      change v ∈ (M.lower ρ hρ).at (γ, n) a at hv
      rw [LTyR.at_lower] at hv
      obtain ⟨m, hmn, hma⟩ := hv
      have hg' := small_mono (mono q) hg
      have hi' := hi.trans (mono q)
      have ha' := small_inr.mp ha
      obtain ⟨π, fix, small, mem⟩ := variant_witness (supp n) (small_mono (mono q) hn)
        (size O n) hg' ha' (big.trans hi') hma
      have dec := hρ π _ _ hmn
      rw [smul_eq_of_fixes_supp fix] at dec
      exact ih _ dec a v i' hi' hg' ha' small mem

theorem sim {M' : LTyR I Γ j'} {t' : RTm I Γ (.prod k j') (.lab j')}
    {h : RTm I Γ j' (.lab j)} {φh : Fx}
    (ht : TypLab (.prod K M) t M) (hh : ValidLab .tot (M'.set .one) h (M.set φh))
    (he : LabelSame b (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    LabelSame b (.fix s t) (h.ssubst (.fix s t')) M := by
  intro γ x w hw i hi hg hx
  have fin n : ∃ s : Finset (model.lab j), ∀ a u, Input M γ b a u → u ≤ n → a ∈ s := by
    obtain ⟨s, hs⟩ := local_finite j.erase n
    exact ⟨s, fun a _ ha le => hs a (small_mono le ha.2.2.2)⟩
  have ht' a u (ha : Input M γ b a u) : ∃ z v, Path p (h.den γ a) u (some z) v := by
    obtain ⟨⟨v, hv⟩, _, hg, hx⟩ := ha
    obtain ⟨g, hj⟩ := frame v (cell u)
    have tr := (hh γ a).1
    rw [LTyR.at_set] at tr
    obtain ⟨nd, nb⟩ := tr.2 v hv g _ hj
    exact total (lab_supp h hg hx) (tr.1 v hv g _ hj).1 nd nb
  have eq a u (ha : Input M γ b a u) :
      Same p ((t.den γ a).bind (Machine.hat (h.den γ))) ((h.den γ a).bind (t'.den γ)) u := by
    obtain ⟨⟨v, hv⟩, hi, hg, hx⟩ := ha
    have hr := he γ a v hv u hi hg hx
    rw [RTm.den_sim_left, RTm.den_ssubst] at hr
    exact hr
  have H := loop_sim fin (back ht) ht' eq (x := x) (i := i) ⟨⟨w, hw⟩, hi, hg, hx⟩
  simp only [RTm.den_ssubst, RTm.den]
  rw [← Tree.bind_assoc]
  exact bind H (fun _ _ _ => refl)

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Proofs
