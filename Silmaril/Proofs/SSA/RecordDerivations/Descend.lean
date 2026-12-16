module

public import Silmaril.Proofs.SSA.RecordDerivations.Scopes
public import Silmaril.Proofs.SSA.RecordDerivations.Rank
public import Silmaril.Proofs.SSA.RecordDerivations.Reassemble
public import Silmaril.Proofs.SSA.RecordDerivations.Simulation

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

variable {Y A : sig.Ty} {X : LTyR (model N) (Y :: Γ) l} {B : LTyR (model N) (Y :: Γ) k}
    {v w : RTm (model N) (Y :: Γ) l (.lab k)}

private theorem wk_pair (a : RTm (model N) Γ l (.lab k)) (b : RTm (model N) Γ l (.lab j)) :
    (a.pair b).wk (A := Y) = .pair a.wk b.wk := rfl

private theorem eta (v : RTm (model N) Γ l (.lab (.arr A))) :
    (RTm.lam (.app v.wk (.var .z))).wk (A := Y) = .lam (.app v.wk.wk (.var .z)) := by
  rw [wk_eq_subst, RTm.subst, RTm.subst, subst_wk, ← wk_eq_subst]
  simp [Tm.subst, Subst.lift]

local macro "invertLabel " x:ident " at " e:ident : tactic => `(tactic|
  (cases ($x:ident) <;> simp only [RTm.wk, RTm.ren] at $e:ident <;> injection $e <;> subst_vars
   try simp only [heq_eq_eq] at *
   try subst_vars))

private theorem pairParts {z : RTm (model N) Γ l (.lab (.prod k j))}
    {b : RTm (model N) (Y :: Γ) l (.lab k)} {c : RTm (model N) (Y :: Γ) l (.lab j)}
    (h : z.wk = .pair b c) : ∃ r s, z = .pair r s ∧ b = r.wk ∧ c = s.wk := by
  invertLabel z at h
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem fixParts {b : RTm (model N) (Y :: Γ) l (.lab j)}
    {c : RTm (model N) (Y :: Γ) (.prod j k) (.lab k)}
    (h : t.wk = .fix b c) :
    ∃ (r : RTm (model N) Γ l (.lab j)) (s : _), t = .fix r s ∧ b = r.wk ∧ c = s.wk := by
  invertLabel t at h
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem letParts {b : RTm (model N) (Y :: Γ) l (.lab j)}
    {c : RTm (model N) (Y :: Γ) j (.lab k)}
    (h : t.wk = .slet b c) :
    ∃ (r : RTm (model N) Γ l (.lab j)) (s : _), t = .slet r s ∧ b = r.wk ∧ c = s.wk := by
  invertLabel t at h
  exact ⟨_, _, rfl, rfl, rfl⟩

private theorem node {b : Rule} (ok : NoCut b) (h : Step (specs N) (HeapTypicality.effects N)
    Checked b (.eqLab X v w B)) (d : Holds X v w B)
    (y : (model N).ty Y) (e : t.wk = v) (f : u.wk = w) : Holds X.ex t u B.ex := by
  cases h with
  | symmLab a => exact (a.2 y u t f e).symmLab
  | transLab => exact (ok rfl).elim
  | subEq a p => exact .subEq (a.2 y t u e f) (ex_mono p)
  | narrowEqLab a p => exact .narrowEqLab (a.2 y t u e f) (ex_mono p)
  | frameEqLab a F => exact hidden_frame (e ▸ f ▸ d) (a.2 y t u e f)
  | effEqLab a p q => exact .effEqLab (a.2 y t u e f) (ex_grade p) (ex_grade q)
  | reflLab a =>
    have g := wk_inj y (e.trans f.symm)
    subst u
    exact .reflLab (hidden_type (e ▸ a.1))
  | congFst a =>
    invertLabel t at e
    invertLabel u at f
    exact .congFst (a.2 y _ _ rfl rfl)
  | congSnd a =>
    invertLabel t at e
    invertLabel u at f
    exact .congSnd (a.2 y _ _ rfl rfl)
  | congPair a c =>
    invertLabel t at e
    invertLabel u at f
    exact .congPair (a.2 y _ _ rfl rfl) (c.2 y _ _ rfl rfl)
  | congSletLab a c =>
    invertLabel t at e
    invertLabel u at f
    exact .congSletLab (a.2 y _ _ rfl rfl) (c.2 y _ _ rfl rfl)
  | congFix a c =>
    invertLabel t at e
    invertLabel u at f
    exact .congFix (a.2 y _ _ rfl rfl) (c.2 y _ _ rfl rfl)
  | congLam a =>
    invertLabel t at e
    invertLabel u at f
    exact hide_lam a.1
  | andEta a b =>
    rw [← f] at e
    have g : t = .pair (.fst u) (.snd u) := wk_inj y e
    subst t
    exact .andEta (hidden_type (by rw [e, f]; exact a.1)) (hidden_type (f ▸ b.1))
  | topEta a b =>
    have g : u = .top := wk_inj y f
    subst u
    exact .topEta (hidden_type (e ▸ a.1)) (hidden_type b.1)
  | arrEta a b =>
    rw [← f, ← eta] at e
    have g := wk_inj y e
    subst t
    exact .arrEta (hidden_type (by rw [eta, f]; exact a.1)) (hidden_type (f ▸ b.1))
  | andBeta1 a b =>
    invertLabel t at e
    rename_i g
    obtain ⟨m, n, rfl, i, rfl⟩ := pairParts g
    have := wk_inj y i
    subst m
    exact .andBeta1 (hidden_type a.1) (hidden_type b.1)
  | andBeta2 a b =>
    invertLabel t at e
    rename_i g
    obtain ⟨m, n, rfl, rfl, i⟩ := pairParts g
    have := wk_inj y i
    subst n
    exact .andBeta2 (hidden_type a.1) (hidden_type b.1)
  | stoupBetaLab a b =>
    obtain ⟨s, r, rfl, rfl, rfl⟩ := letParts e
    have i : u = r.ssubst s := wk_inj y (f.trans (ssubst_wk ..).symm)
    subst u
    exact .stoupBetaLab (hidden_type a.1) (hidden_type (f ▸ b.1))
  | fixBeta a b =>
    obtain ⟨s, r, rfl, rfl, rfl⟩ := fixParts e
    have i : u = r.ssubst (.pair s (.fix s r)) :=
      wk_inj y (f.trans (ssubst_wk r (.pair s (.fix s r))).symm)
    subst u
    exact .fixBeta (hidden_type a.1) (hidden_type (f ▸ b.1))
  | fixDiag a b =>
    obtain ⟨s, r, rfl, rfl, h⟩ := fixParts e
    obtain ⟨z, m, rfl, h₁, rfl⟩ := fixParts h.symm
    have i : z = .stoup := wk_inj y h₁.symm
    subst z
    have i : u = .fix s (m.ssubst (.pair .stoup (.snd .stoup))) :=
      wk_inj y (f.trans (congrArg (RTm.fix s.wk) (ssubst_wk m (.pair .stoup (.snd .stoup))).symm))
    subst u
    exact .fixDiag (hidden_type a.1) (hidden_type (f ▸ b.1))
  | fixNat a b =>
    obtain ⟨z, r, rfl, h, rfl⟩ := fixParts e
    obtain ⟨s, m, rfl, rfl, i⟩ := fixParts f
    obtain ⟨v, rfl⟩ := unplug _ s.wk ⟨z, h.symm⟩
    have g : z = v.ssubst s := wk_inj y (h.symm.trans (ssubst_wk ..).symm)
    subst z
    have g : m = r.ssubst (.pair (v.ssubst (.fst .stoup)) (.snd .stoup)) :=
      wk_inj y (by rw [ssubst_wk, wk_pair, ssubst_wk]; exact i.symm)
    subst m
    exact .fixNat (hidden_type (e ▸ a.1)) (hidden_type (f ▸ b.1))
  | fixUnique ρ hρ wf a b c =>
    subst v
    obtain ⟨s, r, rfl, rfl, rfl⟩ := fixParts f
    exact unique _ ρ hρ wf a.1 b.1 (c.2 y t (r.ssubst (.pair s t)) rfl (ssubst_wk ..))
  | fixSim he a b c p q g =>
    obtain ⟨s, r, rfl, rfl, rfl⟩ := fixParts e
    by_cases live : Active B
    swap
    · obtain ⟨dt, du⟩ := hidden_types (t := .fix s r) (u := u) (f ▸ d)
      exact empty_equation dt du (inactive_hidden live)
    obtain ⟨z, hz⟩ := recover_total c.1 live (ρ := Ren.wk) ⟨u, f⟩
    obtain ⟨_, aux, _, _, rfl⟩ := fixParts hz
    obtain ⟨med, rfl⟩ := unplug _ (.fix s.wk aux.wk) (ρ := Ren.wk) ⟨u, f⟩
    have i : u = med.ssubst (.fix s aux) := wk_inj y (f.trans (ssubst_wk med (.fix s aux)).symm)
    subst u
    have d₁ := hidden_type a.1
    have d₂ := hidden_type b.1
    have d₃ := hidden_type c.1
    simp only [set_ex, LTyR.ex] at d₁ d₂ d₃
    refine .fixSim he d₁ d₂ d₃ (hidden_type p.1) (hidden_type (f ▸ q.1)) ?_
    refine g.2 y _ _ ?_ (ssubst_wk ..)
    rw [ssubst_wk, wk_pair, ssubst_wk]
    rfl

private theorem descend {i : Site.J N} (d : Scoped i) : Descent i := by
  induction d with
  | reg | lab | eqReg => trivial
  | eqLab ok hs hk ih =>
    have h := step_mono (Y := Checked) (fun i z => ⟨erase (hk i z), ih i z⟩) hs
    have g := erase (.eqLab ok hs hk)
    cases ‹Ctx sig› with
    | nil => trivial
    | cons Y Γ => exact fun y _ _ e f => node ok h g y e f
  | record h =>
    cases ‹Ctx sig› with
    | nil => trivial
    | cons Y Γ => exact fun y _ _ e f => hide_record y (e ▸ f ▸ h)
  | cut m _ _ a c =>
    cases ‹Ctx sig› with
    | nil => trivial
    | cons Y Γ =>
      intro y t u e f
      obtain ⟨v, g⟩ := m
      exact (a y t v e g).transLab (c y v u g f)

theorem hide (d : Scoped (.eqLab X t.wk u.wk B)) : Holds X.ex t u B.ex := by
  by_cases h : Nonempty ((model N).ty Y)
  · exact descend d h.some t u rfl rfl
  · obtain ⟨a, b⟩ := hidden_types (erase d)
    exact empty_equation a b (inactive_hidden (fun ⟨γ, _⟩ => h ⟨γ.2⟩))

end SSA.RecordDerivations.Proofs
