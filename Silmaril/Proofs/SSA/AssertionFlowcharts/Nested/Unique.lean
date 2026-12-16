module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Variant

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

variable {O : S.Ty} {M : LTyR I (O :: Γ) j}

private theorem one_ex (h : One M) : One M.ex := by
  induction M <;> simp_all only [One, LTyR.ex, and_self]

private theorem one_lower (h : One M) (ρ : I.ty O → I.ty O → Prop)
    (sm : ∀ (π : FinPerm N) m n, ρ m n → ρ (π • m) (π • n)) : One (M.lower ρ sm) := by
  induction M <;> simp_all only [One, LTyR.lower, and_self]

variable {t : RTm I Γ (.prod k j) (.lab j)} {z : RTm I Γ l .reg} {J : LTyR I Γ j}

private theorem can_dagger (z : RTm I Γ l .reg) (t : RTm I Γ (.prod k j) (.lab j)) :
    ∃ M : LTyR I Γ j, ∀ γ x w, w ∈ M.at γ x ↔ Can z (Tree.dagger (t.den γ) x) := by
  obtain ⟨M, _, h⟩ := can_record z (.fix .stoup t)
  exact ⟨M, fun γ x w => by simpa only [RTm.den, Tree.bind_ret] using h γ x w⟩

/-- The constant solution is unique on accessible inputs. The guard
bounds recursive edges, not the execution time of an inner loop. -/
theorem finite_fix (E : PureEffects e) (ht : Pure t) (ha : Absorb sg e t) (hz : Pure z)
    (h : ∀ γ x w, w ∈ J.at γ x → FiniteAt t γ x ∧ Can z (Tree.dagger (t.den γ) x)) :
    LabEq sg e (.fix (const z k) t) (const z j) J := by
  obtain ⟨O, f, ρ, sm, equi, wf, dec⟩ := variant t
  obtain ⟨C, hc⟩ := can_dagger z t
  obtain ⟨M, hm, spec⟩ := record (k := j) (fun (δ : I.env (O :: Γ)) x w =>
    δ.2 = f (δ.1, x) ∧ FiniteAt t δ.1 x ∧ w ∈ C.at δ.1 x) (by
      rintro π ⟨γ, n⟩ x w ⟨he, fin, ok⟩
      exact ⟨(congrArg (π • ·) he).trans (sm π _).symm, move_finite π fin, C.at_smul_mem π γ x w ok⟩)
  let K := free I Γ k
  have guarded : Der sg e (.lab .part (.prod K.wk (M.lower ρ equi)) t.wk M) := by
    apply typed_lab (L := .prod K.wk (M.lower ρ equi)) E (pure_wk ht) ⟨(one_set _).wk, one_lower hm ρ equi⟩ hm
    rintro ⟨γ, n⟩ x w hw (y | y) he
    · change w ∈ K.wk.at (γ, n) y
      rw [LTyR.at_wk]; exact any γ y w
    · change w ∈ (M.lower ρ equi).at (γ, n) y
      rw [LTyR.at_lower]
      rw [RTm.den_wk] at he
      obtain ⟨en, fin, ok⟩ := (spec ..).mp hw
      change n = f (γ, x) at en
      have cy := (hc γ x w).mp ok
      rw [Tree.dagger_of_silent_step he] at cy
      exact ⟨f (γ, y), en.symm ▸ dec γ x y fin he,
        (spec ..).mpr ⟨rfl, fin.inv he, (hc ..).mpr cy⟩⟩
  have step γ x w (hw : w ∈ M.ex.at γ x) : Can z (t.den γ x) := by
    rw [LTyR.at_ex] at hw
    obtain ⟨_, hw⟩ := hw
    have hx := (hc γ x w).mp ((spec ..).mp hw).2.2
    rw [Tree.dagger_fix] at hx
    exact hx.first
  have d : Der sg e (.lab .part (free I Γ l) (.fix (const z k) t) M.ex) :=
    lab E ⟨pure_const hz k, ht⟩ (one_ex hm)
  have hsol := lab_rev (ha z M.ex hz (one_ex hm) step)
  have eq : LabEq sg e (const z j) (.fix (const z k) t) M.ex :=
    ⟨_, hsol.choose_spec.fixUnique (ρ := ρ) (hρ := equi) (h1 := wf) (d2 := guarded) (d3 := d)⟩
  apply (lab_rev eq).sub
  intro γ x w hw
  obtain ⟨hx, hy⟩ := h γ x w hw
  rw [LTyR.at_ex]
  exact ⟨f (γ, x), (spec ..).mpr ⟨rfl, hx, (hc ..).mpr hy⟩⟩

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
