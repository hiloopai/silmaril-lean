module

public import Silmaril.SSA.Krishnaswami.Thread.DetTotal.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

/-! New L3d counterexample using Neel Krishnaswami's two-state token machine. -/

public section

universe u

namespace SSA.DeterministicRule.Proofs

open Nom SepAlg Machine Machine.DetCounter

open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  {X : Type u} [Nominal 𝔸 X] {κ : sig.{u}.R aTake → Tree sig.{u}.R X}

private theorem noStep {g w w' : DetCounter.Tok.{u}} {B : Finset 𝔸} {c : Tree sig.{u}.R X}
    (hj : Join Tok.held g w) (hs : (mach 𝔸).Step (Tree.node aTake κ) w B c w') : False := by
  obtain ⟨-, rfl⟩ := join_held hj
  obtain ⟨O, b, hst, ho, -⟩ := DetCounter.step_node hs
  cases (step_take hst ho).1

theorem blocked {g w : DetCounter.Tok.{u}} (hj : Join Tok.held g w) :
    (mach 𝔸).Blocked takeT w ∧ ¬ (mach 𝔸).Faults takeT w := by
  obtain ⟨-, rfl⟩ := join_held hj
  refine ⟨⟨_, _, aTake, _, .refl _ _, rfl, rfl⟩, ?_⟩
  rintro ⟨c, v, a, κ, hr, he, hf⟩
  obtain ⟨rfl, rfl⟩ := (mach 𝔸).reaches_eq_of_no_step (fun _ _ _ => noStep hj) hr
  have ha : aTake = a := Tree.node_act_inj he
  subst a
  cases hf

/-- Even with changing frames, every finite run leaves the program and its part untouched. -/
private theorem invariant {E : Env 𝔸 DetCounter.Tok.{u}} {D B N : Finset 𝔸}
    {c d : Tree sig.{u}.R X} {h k : DetCounter.Tok.{u}} {q q' : E.Q}
    (r : (mach 𝔸).ARuns E D c h q B N d k q') :
    c = Tree.node aTake κ → h = Tok.held → E.Fits h q →
      d = Tree.node aTake κ ∧ k = Tok.held ∧ E.Fits Tok.held q' := by
  induction r with
  | refl => rintro rfl rfl hf; exact ⟨rfl, rfl, hf⟩
  | step hj hs _ _ _ _ => rintro rfl rfl _; exact (noStep hj hs).elim
  | move _ hj _ _ _ ih => exact fun hc hh _ => ih hc hh ⟨_, hj⟩

/-- It cannot exit or start diverging at any environment state. -/
private theorem noEnd {E : Env 𝔸 DetCounter.Tok.{u}} {D : Finset 𝔸} {q q' : E.Q}
    (hf : E.Fits Tok.held q) : ¬ (mach 𝔸).AEnds E D (Tree.node aTake κ) Tok.held q q' := by
  rintro (⟨B, N, x, h, e⟩ | ⟨B, N, c, h, r, hd⟩)
  · exact Tree.ret_ne_node _ _ _ (invariant e.runs rfl rfl hf).1
  · obtain ⟨rfl, rfl, -⟩ := invariant r rfl rfl hf
    rcases hd.unfold with hb | ⟨w, B', d, w', k, hj, hs, -⟩
    · exact Tree.bot_ne_node _ _ hb.symm
    · exact noStep hj hs

private theorem nodeRefines (s : Finset 𝔸) (x : X) :
    (mach 𝔸).RefNom s (Tree.node aTake κ) (Tree.ret x) Tok.held := by
  constructor
  · rintro E _ D q - - - hf N q' o ⟨B, x, h, e, -⟩
    exact (noEnd hf (.inl ⟨B, N, x, h, e⟩)).elim
  · rintro E _ D q - - - hf q' hc
    obtain ⟨B, N, c, h, r⟩ := aCovers_iff.1 hc
    exact (r.ret_along subset_rfl ((supp_tok Tok.held).subset.trans (Finset.empty_subset _))
      (fun r' => (invariant r' rfl rfl hf).2.2)).covers
  · rintro E _ D q - - - hf q' hd
    exact (noEnd hf (.inr (aDivAt_iff.1 hd))).elim
  · rintro E _ D q - - - hf hi
    exact AInfs.ret_along subset_rfl ((supp_tok Tok.held).subset.trans (Finset.empty_subset _))
      (fun r => (invariant r rfl rfl hf).2.2) hi

theorem refines (s : Finset 𝔸) :
    (mach 𝔸).RefNom s takeT (Tree.ret PUnit.unit) Tok.held :=
  nodeRefines s PUnit.unit

theorem disagrees (s : Finset 𝔸) :
    ¬ (mach 𝔸).AgreeNom s takeT (Tree.ret PUnit.unit) Tok.held := by
  intro h
  have hf : (env 𝔸).Fits Tok.held Tok.absent := ⟨_, join_emp _⟩
  obtain ⟨B, x, w, e, -⟩ :=
    (h.exits (env 𝔸) s Tok.absent subset_rfl (env_named s) (fun _ _ => rfl) hf ∅ Tok.absent
      (Res.mk ∅ (PUnit.unit, Tok.held))).2 ⟨∅, _, _, .ret _ _ _ _, rfl⟩
  exact noEnd hf (.inl ⟨B, ∅, x, w, e⟩)

theorem notNb (D : Finset 𝔸) : ¬ (mach 𝔸).psiNb PUnit D takeT Tok.held := by
  intro h
  have hf : (env 𝔸).Fits Tok.held Tok.absent := ⟨_, join_emp _⟩
  have hD : D ∪ supp (𝔸 := 𝔸) Tok.held ⊆ D := by rw [supp_tok, Finset.union_empty]
  exact noEnd hf ((h Tok.absent Tok.held (join_emp _)).2 (env 𝔸) D Tok.absent Tok.absent
    hD (env_named D) (fun _ _ => rfl) hf _ _ _ _ (.refl _ _ _ _))

/-- The counterexample survives embedding. The pool order includes safety of both
trees. Its converse would give agreement by P9b. -/
theorem strictPool {Fml : Type u} [Nominal 𝔸 Fml]
    {sem : Fml → Set (Part 𝔸 DetCounter.Tok.{u} Fml)}
    (hsem : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ)) (s : Finset 𝔸) :
    Pool.Le (mach 𝔸) sem s (Tree.thrF takeT) (Tree.ret PUnit.unit) (Tok.held, emp) ∧
      ¬ Pool.Le (mach 𝔸) sem s (Tree.ret PUnit.unit) (Tree.thrF takeT) (Tok.held, emp) := by
  have hc : Supports (↑s : Set 𝔸) takeT.{u} := fun π _ => smul_takeT π
  have hd : Supports (↑s : Set 𝔸) (Tree.ret PUnit.unit : Tree sig.{u}.R PUnit.{u + 1}) :=
    supports_ret_of_supp (supp_subset fun _ _ => rfl)
  have ht := Tree.thrF_supports (Fml := Fml) hc
  have hr := Tree.thrF_supports (Fml := Fml) hd
  rw [Tree.thrF_ret] at hr
  have hs : Pool.SafeRet (mach 𝔸) sem s (Tree.thrF takeT) (Tok.held, emp) := by
    rw [takeT, Tree.thrF_node] at ht ⊢
    apply safeD_base ht
    intro g w hj
    obtain ⟨-, rfl⟩ := join_held hj
    refine ⟨Option.some_ne_none _, ?_⟩
    rintro B b w' ⟨O, ho, hm, -⟩ _
    cases (step_take ho hm).1
  have hf : Pool.Le (mach 𝔸) sem s (Tree.thrF takeT) (Tree.ret PUnit.unit) (Tok.held, emp) := by
    apply Pool.LeS.of_cut tok_w1 mach_equivariant mach_noInvent hsem ht hr hs (safeD_ret hr trivial)
    rw [Tree.cut_thrF, takeT, Tree.bind_node, Tree.cut_ret]
    exact nodeRefines _ _
  refine ⟨hf, fun hb => disagrees s ?_⟩
  apply Pool.Equiv.agreeNom tok_w1 mach_equivariant mach_noInvent hsem hc hd
    ((supp_tok _).subset.trans (Finset.empty_subset _))
  rw [Tree.thrF_ret]
  exact ⟨hf, hb⟩

end SSA.DeterministicRule.Proofs
