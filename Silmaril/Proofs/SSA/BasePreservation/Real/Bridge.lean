module

public import Silmaril.SSA.BasePreservation.Context.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Thms

/-! Reflect a refined contraction on embedded code into a λ_lab equation. -/

public section

namespace SSA.BasePreservation.Proofs

open Nom Ref BaseStructure Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {X : S.CTy}

private theorem reflect_aux {r s : RTm I Γ l X} (c : Contract r s) (u : LTm S Γ l X)
    (hu : embed I u = r) : ∃ v, LEqv u v ∧ embed I v = s := by
  induction c
  case same => exact ⟨u, .refl u, hu⟩
  case reg b =>
    cases b <;> cases u <;> simp only [embed] at hu <;> cases hu
    case let_.let_ => exact ⟨_, .let_beta _ _, embed_subst _ _⟩
    case prod.letpair => exact ⟨_, .letpair_beta _ _ _, embed_subst _ _⟩
    case inl.case => exact ⟨_, .case_beta_l _ _ _, embed_subst _ _⟩
    case inr.case => exact ⟨_, .case_beta_r _ _ _, embed_subst _ _⟩
    case slet.slet => exact ⟨_, .slet_beta _ _, embed_ssubst _ _⟩
  case lab b =>
    cases b <;> cases u <;> simp only [embed] at hu <;> try cases hu
    case fst.fst t =>
      cases t <;> simp only [embed] at hu <;> cases hu
      exact ⟨_, .fst_pair _ _, rfl⟩
    case snd.snd t =>
      cases t <;> simp only [embed] at hu <;> cases hu
      exact ⟨_, .snd_pair _ _, rfl⟩
    case slet.slet => exact ⟨_, .slet_beta _ _, embed_ssubst _ _⟩
    case fix.fix => exact ⟨_, .fix_beta _ _, embed_ssubst _ _⟩
  all_goals cases u <;> simp only [embed] at hu <;> try cases hu
  case arrow.app t =>
    cases t <;> simp only [embed] at hu <;> cases hu
    exact ⟨_, .arr_beta _ _, embed_subst _ _⟩
  case fst.fst i =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    exact ⟨_, .fst_congr e, rfl⟩
  case snd.snd i =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    exact ⟨_, .snd_congr e, rfl⟩
  case lam.lam i =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    exact ⟨_, .lam_congr e, rfl⟩
  case app.app i =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    exact ⟨_, .app_congr e (.refl _), rfl⟩
  case let_.let_ i =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    exact ⟨_, .let_congr (.refl _) e, rfl⟩
  case letpair.letpair i =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    exact ⟨_, .letpair_congr (.refl _) e, rfl⟩
  case op.op i =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    exact ⟨_, .op_congr _ (.refl _) e, rfl⟩
  case pair.pair i _ j =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    obtain ⟨_, f, rfl⟩ := j _ rfl
    exact ⟨_, .pair_congr e f, rfl⟩
  case fix.fix i _ j =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    obtain ⟨_, f, rfl⟩ := j _ rfl
    exact ⟨_, .fix_congr e f, rfl⟩
  case slet.slet i _ j =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    obtain ⟨_, f, rfl⟩ := j _ rfl
    exact ⟨_, .slet_congr e f, rfl⟩
  case case.case i _ j =>
    obtain ⟨_, e, rfl⟩ := i _ rfl
    obtain ⟨_, f, rfl⟩ := j _ rfl
    exact ⟨_, .case_congr (.refl _) e f, rfl⟩

theorem reflect {s : RTm I Γ l X} {u : LTm S Γ l X}
    (c : Contract (embed I u) s) : ∃ v, LEqv u v ∧ embed I v = s :=
  reflect_aux c u rfl

open SSA.Std Silmaril.SSA.RestrictiveExits.Sequential

variable {Δ : Ctx sig} {j k : sig.LTy} {u : Reg sig Δ j} {s : RTm (model N) Δ j .reg}
  {v : Lbl sig Δ j k} {t : RTm (model N) Δ j (.lab k)}
  {L : LTyR (model N) Δ j} {M : LTyR (model N) Δ k} {P : Assn (model N) Δ} {ε : Fx} {m : Mode}

theorem partial_reg (c : Contract (embed (model N) u) s) :
    Der (specs N) (HeapTypicality.effects N) (.reg .part L (embed (model N) u) P ε) ↔
    Der (specs N) (HeapTypicality.effects N) (.reg .part L s P ε) := by
  obtain ⟨_, e, rfl⟩ := reflect c
  exact ⟨rewrite_partial e, rewrite_partial e.symm⟩

theorem partial_lab (c : Contract (embed (model N) v) t) :
    Der (specs N) (HeapTypicality.effects N) (.lab .part L (embed (model N) v) M) ↔
    Der (specs N) (HeapTypicality.effects N) (.lab .part L t M) := by
  obtain ⟨_, e, rfl⟩ := reflect c
  exact ⟨rewrite_lab e, rewrite_lab e.symm⟩

theorem real_reg (c : Contract (embed (model N) u) s)
    (d : On (specs N) (HeapTypicality.effects N) Standard.NoInv (.reg m L (embed (model N) u) P ε)) :
    Der (specs N) (HeapTypicality.effects N) (.reg m L s P ε) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqReg L (embed (model N) u) s P) := by
  obtain ⟨_, e, rfl⟩ := reflect c
  obtain ⟨eq, typ⟩ := rewrite_reg e (toDer d) (c.loose_reg d)
  exact ⟨typ, eq⟩

theorem real_lab (c : Contract (embed (model N) v) t)
    (d : On (specs N) (HeapTypicality.effects N) Standard.NoInv (.lab m L (embed (model N) v) M)) :
    Der (specs N) (HeapTypicality.effects N) (.lab m L t M) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqLab L (embed (model N) v) t M) := by
  obtain ⟨_, e, rfl⟩ := reflect c
  have eq := lift_heap e (show Typed (specs N) (HeapTypicality.effects N) m L v M from toDer d)
  exact ⟨relabel eq (LTyR.set_set _ _ _) (toDer d) (c.loose_lab d), eq⟩

end SSA.BasePreservation.Proofs
