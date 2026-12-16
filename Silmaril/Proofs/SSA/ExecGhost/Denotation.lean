module

public import Silmaril.SSA.ExecGhost.Denotation.Defs

/-! # From syntactic separation to projection for Neel Krishnaswami's regions -/

public section

namespace SSA.ExecGhost.Proofs

open Nom Ref

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l : S.LTy} {P : S.CTy}
  {s : Scope Γ Δ} {exec : (actSigOf S I.base).Kind → Prop}
private theorem extended {A : S.Ty} {γ : I.env Γ} {δ : I.env Δ}
    (e : I.renEnv s.embed γ = δ) (a : I.ty A) :
    I.renEnv (s.keep (A := A)).embed (γ, a) = (δ, a) := by
  rw [Scope.embed, I.renEnv_lift, e]

private theorem evalOperand {A : S.Ty} {v : Tm S .pure Γ A} {u : Tm S .pure Δ A}
    {γ : I.env Γ} {δ : I.env Δ} (h : v.pren s.drop = some u) (e : I.renEnv s.embed γ = δ) :
    I.val v γ = I.val u δ := by
  rw [operand_eq h γ, e]

section Nodes

variable {X F G : Type} {B : ActSig.{0}} {p : B.Kind → Kind}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem threadStage (k : ThrKind) {v : k.ArgF 𝔸 F} {u : k.ArgF 𝔸 G}
    {f : k.Ret 𝔸 → Tree (thrSigF 𝔸 F B).R X} {g : k.Ret 𝔸 → Tree (thrSigF 𝔸 G B).R X}
    (eq : k.forgetArg 𝔸 F v = k.forgetArg 𝔸 G u)
    (h : ∀ b, Projects p (Tree.forget (f b)) (Tree.forget (g b))) :
    Stage p (Projects p) 0 (Tree.forget (Tree.bind (Tree.thrOp k v) f))
      (Tree.forget (Tree.bind (Tree.thrOp k u) g)) := by
  rw [Tree.thrOp_bind, Tree.thrOp_bind]
  erw [Tree.forget_node, Tree.forget_node]
  simp only [thrSigF.forgetArg]
  erw [eq]
  exact .ready (.node _ _ _ rfl h)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem stopProject :
    Projects p (Tree.forget (Tree.stopT : Tree (thrSigF 𝔸 F B).R X))
      (Tree.forget (Tree.stopT : Tree (thrSigF 𝔸 G B).R X)) := by
  exact stage_projects (threadStage .stop rfl fun e => e.elim)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem baseOp (k : B.Kind) (v : B.Arg k) (f : B.Ret k → Tree (thrSigF 𝔸 F B).R X) :
    Tree.forget (Tree.bind (Tree.thrF (Tree.op (R := B.R) ⟨k, v⟩)) f) =
      Tree.node (R := (thrSig 𝔸 B).R) (⟨.inl k, v⟩ : (thrSig 𝔸 B).Act) fun b => Tree.forget (f b) := by
  unfold Tree.op
  erw [Tree.thrF_node_mk, Tree.bind_node, Tree.forget_node]
  congr 1
  funext b
  erw [Tree.thrF_ret, Tree.ret_bind]

end Nodes

/-- Erasure for labels and regions, including general fix and both
branches of fork. No safety premise enters this structural proof. -/
theorem term_uniform {r : CTm T Γ l P} {u : CTm (unmarked T) Δ l P}
    (h : eraseScoped r s = some u) (he : Admits exec True r) :
    UniformTerm (I := I) exec s r u := by
  induction r generalizing Δ <;>
    simp only [eraseScoped, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.some.injEq, reduceCtorEq] at h
  all_goals simp only [Admits, true_and] at he
  case stoup =>
    subst u
    intro δ x
    refine ⟨0, fun γ _ => ?_⟩
    simp only [CTm.den, Tree.forget_ret]
    exact .ready (.ret x)
  case top => exact fun _ e => e.elim
  case fst ih =>
    obtain ⟨_, ht, rfl⟩ := h
    exact fun δ x => ih ht he δ (.inl x)
  case snd ih =>
    obtain ⟨_, ht, rfl⟩ := h
    exact fun δ x => ih ht he δ (.inr x)
  case pair ih ik =>
    obtain ⟨_, ht, _, hu, rfl⟩ := h
    rintro δ (x | y)
    · exact ih ht he.1 δ x
    · exact ik hu he.2 δ y
  case lam ih =>
    obtain ⟨_, ht, rfl⟩ := h
    intro δ x
    obtain ⟨n, hn⟩ := ih ht he (δ, x)
    exact ⟨n, fun γ e => hn (γ, x) (extended e x)⟩
  case fix ih ik =>
    obtain ⟨_, ht, _, hu, rfl⟩ := h
    intro δ x
    simp only [CTm.den, Tree.forget_bind, Tree.forget_dagger]
    exact uniform_bind (uniform_dagger (ik hu he.2 δ) x) (ih ht he.1 δ)
  case app ih =>
    obtain ⟨_, ht, v, hv, rfl⟩ := h
    intro δ
    obtain ⟨n, hn⟩ := ih ht he δ (I.val v δ)
    refine ⟨n, fun γ e => ?_⟩
    simp only [CTm.den, evalOperand hv e]
    exact hn γ e
  case let_ ih =>
    obtain ⟨v, hv, _, ht, rfl⟩ := h
    intro δ
    obtain ⟨n, hn⟩ := ih ht he (δ, I.val v δ)
    refine ⟨n, fun γ e => ?_⟩
    simp only [CTm.den, evalOperand hv e]
    exact hn _ (extended e _)
  case letpair ih =>
    obtain ⟨v, hv, _, ht, rfl⟩ := h
    intro δ
    obtain ⟨n, hn⟩ := ih ht he ((δ, (I.val v δ).1), (I.val v δ).2)
    refine ⟨n, fun γ e => ?_⟩
    simp only [CTm.den, evalOperand hv e]
    exact hn _ (extended (extended e _) _)
  case «case» ih ik =>
    obtain ⟨v, hv, _, ht, _, hu, rfl⟩ := h
    intro δ
    cases eq : I.val v δ with
    | inl a =>
      obtain ⟨n, hn⟩ := ih ht he.1 (δ, a)
      refine ⟨n, fun γ e => ?_⟩
      simp only [CTm.den, evalOperand hv e, eq]
      exact hn _ (extended e a)
    | inr a =>
      obtain ⟨n, hn⟩ := ik hu he.2 (δ, a)
      refine ⟨n, fun γ e => ?_⟩
      simp only [CTm.den, evalOperand hv e, eq]
      exact hn _ (extended e a)
  case abort =>
    obtain ⟨v, _, rfl⟩ := h
    exact fun δ => (I.val v δ).elim
  case slet P _ _ ih ik =>
    obtain ⟨_, ht, _, hu, rfl⟩ := h
    cases P with
    | lab _ =>
      intro δ x
      simp only [CTm.den, Tree.forget_bind]
      exact uniform_bind (ik hu he.2 δ x) (ih ht he.1 δ)
    | reg =>
      intro δ
      simp only [CTm.den, Tree.forget_bind]
      exact uniform_bind (ik hu he.2 δ) (ih ht he.1 δ)
  case observe ih =>
    intro δ
    obtain ⟨n, hn⟩ := ih h he δ
    refine ⟨n + 1, fun γ e => ?_⟩
    simp only [CTm.den, Model.observe, observeT]
    erw [baseOp]
    exact .observe _ _ _ rfl fun a => hn (γ, a) ((env_ghost s γ a).trans e)
  case op f _ _ ih =>
    obtain ⟨v, hv, _, ht, rfl⟩ := h
    intro δ
    refine ⟨0, fun γ e => ?_⟩
    simp only [CTm.den, Model.act, actT]
    erw [baseOp, baseOp, evalOperand hv e]
    refine .ready (.node _ _ _ ?_ ?_)
    · change (kinds exec : I.sig.Kind → Kind) (.inl f) = .run
      simp [kinds, he.1]
    · exact fun a => uniform_projects (ih ht he.2 (δ, a)) _ (extended e a)
  case newlock ih =>
    obtain ⟨_, ht, rfl⟩ := h
    intro δ
    refine ⟨0, fun γ e => ?_⟩
    simp only [CTm.den]
    refine threadStage .newlock ?_ ?_
    · rfl
    intro a
    exact uniform_projects (ih ht he (δ, T.lckN.of a)) _ (extended e _)
  case fork ih ik =>
    obtain ⟨_, ht, _, hu, rfl⟩ := h
    intro δ
    refine ⟨0, fun γ e => ?_⟩
    simp only [CTm.den]
    refine threadStage .fork ?_ ?_
    · rfl
    rintro (a | b)
    · exact uniform_projects (ik hu he.2 (δ, T.tidN.of a)) _ (extended e _)
    · simp only [Tree.forget_bind]
      exact projects_bind (uniform_projects (ih ht he.1 δ) γ e) fun _ => stopProject
  case join ih | detach ih | acquire ih | release ih | destroy ih =>
    obtain ⟨_, hv, _, ht, rfl⟩ := h
    intro δ
    refine ⟨0, fun γ e => ?_⟩
    simp only [CTm.den, evalOperand hv e]
    apply threadStage
    · rfl
    · exact fun _ => uniform_projects (ih ht he δ) γ e

end SSA.ExecGhost.Proofs
