module

public import Silmaril.SSA.ForkPastTyping.Defs
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Rules.Thms
import Silmaril.SSA.ConcurrentSyntax.Thms
import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms
import Silmaril.SSA.OuterSoundness.Thms

/-! Silmaril proofs for Neel Krishnaswami's original threaded typing rules.
See [the attribution notice](../../../../NOTICES/KrishnaswamiSSA/README.md). -/

public section
noncomputable section

namespace SSA.ForkPastTyping.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

private abbrev World (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :=
  LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml

private def parent (i : Var Γ Loc) : CTm (thr 𝔸) (Tid :: Γ) Output .reg :=
  .detach (.var .z) (.app .stoup (.pair (.var (.s i)) (.var .z)))

/-- Instantiate the parent premise at the location's own name. Safety is
used *after* the fork, on detach and the direct jump only. -/
private theorem parent_diagonal {L : LTyR (thr 𝔸).parts Γ Output} {F : CAssn (thr 𝔸) Γ}
    {μ : Mode} {ε : Fx} {i : Var Γ Loc}
    (d : D (.reg μ L.wk (parent i) ((handle (.var .z) (empty Γ).wk).star F.wk) ε))
    (γ : (model 𝔸).env Γ) (w : World 𝔸) (hw : w ∈ F.sat γ) (sub : Sub w emp) :
    ∃ x : 𝔸, w ∈ L.at γ (x, x) := by
  let x : 𝔸 := (model 𝔸).val (.var i) γ
  let H := hdl (Heap 𝔸) x ((empty (𝔸 := 𝔸) Γ).at γ)
  obtain ⟨f, hf⟩ := sub
  have no : w.2 = Obs.none := by
    rcases Obs.join_iff.mp hf.2 with h | h
    · exact h.2.symm
    · exact h.1
  obtain ⟨p, hp, _⟩ := join_assoc hf.1 (join_comm (join_emp H))
  let δ : (model 𝔸).env (Tid :: Γ) := (γ, x)
  have hv : (thr 𝔸).tidN.nm ((model 𝔸).val (.var .z) δ) = x := by
    erw [Std.val_var_z]
  have hin : (p, w.2) ∈ ((handle (.var .z) (empty Γ).wk).star F.wk).sat δ :=
    ⟨(H, .none), w, ⟨by rw [hv]; rfl, rfl⟩, hw, join_comm hp, join_comm (join_emp _)⟩
  have safe := (OuterSoundness.standard (d.toMode_reg (.part μ))).1
    δ (p, w.2) hin (supp δ ∪ supp p) Finset.subset_union_left Finset.subset_union_right
  rw [parent, CTm.den_detach] at safe
  obtain ⟨Q, p', hj, _, ret⟩ := (Machine.SafeD.unfold safe).detach _ _ rfl
  rw [hv] at hj
  have eq : Q = (empty Γ).at γ := by
    have same := (hdl_sub ⟨_, hj⟩).symm.trans (hdl_sub ⟨_, hp⟩)
    cases same
    rfl
  subst Q
  have := join_cancel hj hp
  subst p'
  obtain ⟨O, h⟩ := (Machine.SafeD.unfold ret).ret ((model 𝔸).val (.pair (.var (.s i)) (.var .z)) δ) rfl
  erw [LTyR.at_wk, Std.val_pair, Std.val_var_s, Std.val_var_z] at h
  refine ⟨x, ?_⟩
  rw [no, Obs.set_none, ← no] at h
  exact h

-- These shapes are closed under weakening, including weakening beneath
-- the two binders in the stoup-let. Each forces some exit satisfying R.
private inductive Test : {Γ : Ctx sig} → {l : sig.LTy} → {k : sig.CTy} →
    CTm (thr 𝔸) Γ l k → ((model 𝔸).lab l → Prop) → Prop
  | name {Γ : Ctx sig} : Test (generate Γ) (fun _ => True)
  | fork {Γ : Ctx sig} (i : Var Γ Loc) (c : CTm (thr 𝔸) Γ (.arr .unit) .reg) :
      Test (.fork (empty Γ) (empty Γ) c (parent i)) (fun a => a.1 = a.2)
  | lam {Γ : Ctx sig} {l : sig.LTy} {A : sig.Ty} {R : (model 𝔸).lab l → Prop}
      {r : CTm (thr 𝔸) (A :: Γ) l .reg} : Test r R → Test (.lam r) R
  | slet {Γ : Ctx sig} {l k : sig.LTy} {R : (model 𝔸).lab l → Prop}
      {t : CTm (thr 𝔸) Γ l (.lab k)} {s : CTm (thr 𝔸) Γ k .reg} :
      Test t R → Test s (fun _ => True) → Test (.slet t s) R

private theorem Test.ren {l k R} {r : CTm (thr 𝔸) Γ l k} (h : Test r R)
    {Δ : Ctx sig} (ρ : Ren Γ Δ) : Test (r.ren ρ) R := by
  induction h generalizing Δ with
  | name => exact .name
  | fork i c => exact .fork (ρ i) (c.ren ρ)
  | lam _ ih => exact .lam (ih ρ.lift)
  | slet _ _ ih it => exact .slet (ih ρ) (it ρ)

private def Permits : CJudg (thr 𝔸) (eff 𝔸) → Prop
  | .reg _ L r P _ => ∀ R, Test r R → ∀ γ w, Sub w emp → w ∈ P.sat γ → ∃ x, R x ∧ w ∈ L.at γ x
  | .lab _ L t M => ∀ R, Test t R → ∀ γ a w, Sub w emp → w ∈ M.at γ a → ∃ x, R x ∧ w ∈ L.at γ x
  | _ => True

private theorem permits {j : CJudg (thr 𝔸) (eff 𝔸)} (d : D j) : Permits j := by
  induction d <;> try exact trivial
  all_goals try assumption
  all_goals intro R t
  case new L P r ε d _ =>
    cases t
    intro γ w _ hw
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) γ)
    cases L
    rename_i H φ
    have h := ConcurrentSyntax.direct_jump d (γ, (model 𝔸).ofName x) ⟨hw,
      Finset.disjoint_of_subset_left (supp_ofName_subset (I := model 𝔸) x)
        (Finset.disjoint_singleton_left.mpr hx)⟩
    change w ∈ H.sat (γ, (thr 𝔸).parts.val (.var .z) (γ, (model 𝔸).ofName x)) at h
    erw [(thr 𝔸).val_eq, Std.val_var_z] at h
    exact ⟨x, trivial, h⟩
  case fork d _ _ | forkTotal d _ _ =>
    cases t
    intro γ w sub hw
    rw [empty, fml_emp_assn, emp_star] at hw
    obtain ⟨x, hx⟩ := parent_diagonal d γ w hw sub
    exact ⟨(x, x), rfl, hx⟩
  case lam ih =>
    cases t with
    | lam h =>
      intro γ a w sub hw
      obtain ⟨x, ok, hx⟩ := ih R h (γ, a) w sub hw
      exact ⟨x, ok, by simpa only [LTyR.wk, LTyR.at_map] using hx⟩
  case sletReg f g =>
    cases t with
    | slet a b =>
      intro γ w sub hw
      obtain ⟨x, _, hx⟩ := g _ b γ w sub hw
      exact f R a γ x w sub hx
  case bot => exact fun _ _ _ h => h.elim
  case conseq hp ih => exact fun γ w sub h => ih R t γ w sub (hp γ h)
  case or f g => exact fun γ w sub h => h.elim (f R t γ w sub) (g R t γ w sub)
  case narrowReg h ih =>
    intro γ w sub hw
    obtain ⟨x, ok, hx⟩ := ih R t γ w sub hw
    exact ⟨x, ok, h.sound.1 γ x hx⟩
  case frameReg ih =>
    rintro γ w sub ⟨p, f, hp, hf, hj⟩
    obtain ⟨x, ok, hx⟩ := ih R t γ p (Sub.trans ⟨f, join_comm hj⟩ sub) hp
    refine ⟨x, ok, ?_⟩
    rw [LTyR.at_star]
    exact ⟨p, f, hx, hf, hj⟩
  case roInv ih =>
    rintro γ w sub ⟨p, f, ⟨hp, h'⟩, hf, hj⟩
    obtain ⟨x, ok, hx⟩ := ih R t γ p (Sub.trans ⟨f, join_comm hj⟩ sub) hp
    refine ⟨x, ok, ?_⟩
    rw [LTyR.at_seq, LTyR.at_star, LTyR.at_and]
    exact ⟨p, f, ⟨hx, h'⟩, hf, hj⟩
  case exReg ih =>
    rintro γ w sub ⟨a, ha⟩
    obtain ⟨x, ok, hx⟩ := ih R (t.ren Ren.wk) (γ, a) w sub ha
    exact ⟨x, ok, by simpa only [LTyR.wk, LTyR.at_map] using hx⟩
  case thenReg ih =>
    intro γ w sub hw
    obtain ⟨x, ok, hx⟩ := ih R t γ w sub hw
    exact ⟨x, ok, by rw [LTyR.at_seq]; exact hx⟩
  case subLab h ih => exact fun γ a w sub hw => ih R t γ a w sub (h.sound.1 γ a hw)
  case narrowLab h ih =>
    intro γ a w sub hw
    obtain ⟨x, ok, hx⟩ := ih R t γ a w sub hw
    exact ⟨x, ok, h.sound.1 γ x hx⟩
  case meet f g =>
    intro γ a w sub hw
    rw [LTyR.at_meet] at hw
    exact hw.elim (f R t γ a w sub) (g R t γ a w sub)
  case frameLab ih =>
    intro γ a w sub hw
    rw [LTyR.at_star] at hw
    obtain ⟨p, f, hp, hf, hj⟩ := hw
    obtain ⟨x, ok, hx⟩ := ih R t γ a p (Sub.trans ⟨f, join_comm hj⟩ sub) hp
    refine ⟨x, ok, ?_⟩
    rw [LTyR.at_star]
    exact ⟨p, f, hx, hf, hj⟩
  case exLab ih =>
    intro γ a w sub hw
    rw [LTyR.at_ex] at hw
    obtain ⟨b, hb⟩ := hw
    obtain ⟨x, ok, hx⟩ := ih R (t.ren Ren.wk) (γ, b) a w sub hb
    exact ⟨x, ok, by simpa only [LTyR.wk, LTyR.at_map] using hx⟩
  case thenLab ih =>
    intro γ a w sub hw
    rw [LTyR.at_seq] at hw
    obtain ⟨x, ok, hx⟩ := ih R t γ a w sub hw
    exact ⟨x, ok, by rw [LTyR.at_seq]; exact hx⟩
  case eqEffectLab h _ _ ih _ _ =>
    intro γ a w sub hw
    rw [← LTyR.at_set _ Fx.none, ← h, LTyR.at_set] at hw
    exact ih R t γ a w sub hw
  all_goals cases t

theorem late_diagonal {μ : Mode} {ε : Fx} {L : LTyR (thr 𝔸).parts Γ Output}
    {P : CAssn (thr 𝔸) Γ} (d : D (.reg μ L (late Γ) P ε))
    {γ : (model 𝔸).env Γ} (h : emp ∈ P.sat γ) : ∃ x : 𝔸, emp ∈ L.at γ (x, x) := by
  have t : Test (late (𝔸 := 𝔸) Γ) (fun a => a.1 = a.2) :=
    .slet (.lam (.fork .z _)) .name
  obtain ⟨⟨x, y⟩, hxy, hy⟩ := permits d _ t γ emp ⟨emp, join_emp _⟩ h
  change x = y at hxy
  subst y
  exact ⟨x, hy⟩

theorem late_untypable (γ : (model 𝔸).env Γ) (μ : Mode) (ε : Fx) :
    ¬ D (.reg μ (apart Γ) (late Γ) .emp ε) := by
  intro d
  obtain ⟨x, hx⟩ := late_diagonal d (γ := γ) rfl
  change Disjoint (supp (𝔸 := 𝔸) x) (supp (γ, x)) at hx
  simp [supp_prod, Nom.supp_name] at hx

end SSA.ForkPastTyping.Proofs
