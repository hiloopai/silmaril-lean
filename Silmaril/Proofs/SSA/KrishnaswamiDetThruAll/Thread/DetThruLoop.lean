module

public import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruLoop.lean
   Revision b0560279ae0041ad8f793478473b08c933f2d774. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.Vb0560279.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

open _root_.SSA.Pool
open SSA.V54a6cc9d.SC.Pool
open SSA.Vb0560279.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

section Ret

variable {E : SSA.Pool.Env 𝔸 W Fml X} {D Dw : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {y : X}
  {r : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem sreach_ret_done
    (hF : Fits sem (Cfg.one T t (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R X) r o) (E.part q)) :
    ∃ D' : Finset 𝔸, (sys M sem E).SReach (D, Cfg.one T t (Tree.ret y) r o, q)
      (D', Cfg.done T t y r o, q) := by
  obtain ⟨z, hz⟩ := hF
  exact ⟨D ∪ ∅ ∪ supp z.1, Relation.ReflTransGen.single (EStep.mk (part := E.part) hz
    (Step.ret (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _))⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem sreach_ret_inv {z' : X} {r' : Part 𝔸 W Fml}
    (h : (sys M sem E).SReach (D, Cfg.one T t (Tree.ret y) r o, q)
      (Dw, Cfg.done T t z' r' o, q)) : z' = y ∧ r' = r := by
  have hn : (sys M sem E.noMv).SReach (D, Cfg.one T t (Tree.ret y) r o, q)
      (Dw, Cfg.done T t z' r' o, q) :=
    sreach_part (E₁ := E) (q₁ := q) (E₂ := E.noMv) (q₂ := q) rfl h
  obtain ⟨h1 | h1, -⟩ := reach_ret_quiet (E := E.noMv) E.noMv_no_move hn.reach (Or.inl rfl)
  · have h1' : (Cfg.done T t z' r' o : Cfg 𝔸 S W Fml X) = Cfg.one T t (Tree.ret y) r o := h1
    have h2 : (Cfg.one T t (Tree.ret y) r o : Cfg 𝔸 S W Fml X).pool.dom = ∅ := by
      rw [← h1']
      exact one_done_pool
    exact absurd h2 one_dom_ne
  · have h1' : (Cfg.done T t z' r' o : Cfg 𝔸 S W Fml X) = Cfg.done T t y r o := h1
    have e : some (z', r') = some (y, r) :=
      (one_done_out (S := S) (T := T) (t := t) (x := z') (p := r') (o := o)).symm.trans
        ((congrArg (fun σ : Cfg 𝔸 S W Fml X => σ.out.val t) h1').trans one_done_out)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨rfl, rfl⟩

end Ret

section Loop

variable {A : Type u} [Nominal 𝔸 A] {sd : Finset 𝔸}
  {b : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

theorem DetThru.dagger_cut (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hb : FunSupports (↑sd : Set 𝔸) b)
    (hc : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → (a', r) ∈ J D' →
      ValidRuns M sem (fun D => sumPost (Set.univ : Set (X × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D'
        (b a') r)
    (hd : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → supp r ⊆ D' →
      (a', r) ∈ J D' → DetThru M sem D' (b a') r)
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml}
    {o : Option Fml} (n : ℕ) {D₁ : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D₁)
    (ha : Supports (↑D₁ : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D₁)
    (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger b a) p o) (E.part q)) :
    ((∃ σ' q', Ends M sem E D₁
        (Cfg.one T t (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n a) p o) q σ' q') →
      ∃ (D₂ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml),
        (sys M sem E).SReach (D₁, Cfg.one T t (Tree.dagger b a) p o, q)
          (D₂, Cfg.done T t y r o, q)) ∧
    ∀ (D₂ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml),
      (sys M sem E).SReach
        (D₁, Cfg.one T t (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n a) p o, q)
        (D₂, Cfg.done T t y r o, q) →
      ShLeB387 M sem E D₁ (D₁, Cfg.one T t (Tree.dagger b a) p o, q) (D₂, Cfg.done T t y r o, q) := by
  have hbotS : FunSupports (↑sd : Set 𝔸) (fun _ : A => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) :=
    fun π _ _ => Tree.smul_bot π
  induction n generalizing D₁ a p with
  | zero =>
    have e : Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) 0 a = ⊥ :=
      Tree.ret_bind _ _
    rw [e]

    have hbot : ∀ u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q,
        (sys M sem E).Reach (D₁, Cfg.one T t ⊥ p o, q) u' → u'.2.1.pool.dom ≠ ∅ := by
      intro u' hr
      obtain ⟨T', h, -⟩ := reach_bot_one (Tree.dagger b a) hK hF hr
      rw [h]
      exact one_dom_ne
    exact ⟨fun ⟨σ', q', he, D', hr⟩ => absurd he (hbot _ hr),
      fun D₂ y r hsr => absurd one_done_pool (hbot _ hsr.reach)⟩
  | succ n ih =>
    have hκn : FunSupports (↑sd : Set 𝔸)
        (Sum.elim Tree.ret (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n)) :=
      funSupports_elim_ret (funSupports_cutOff hb hbotS n)
    have hκ : FunSupports (↑sd : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger b)) :=
      funSupports_elim_ret hb.dagger
    have hdu := hd D₁ a p hsd ha hK.part hm
    have hu := hc D₁ a p hsd ha hm
    have hvd : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D₁ (Tree.dagger b a) p :=
      ValidRuns.dagger hW hM hE hI hsem (fun _ _ _ => Set.Subset.rfl) hb hc hsd ha hm
    have hvc : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D₁
        (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) (n + 1) a) p :=
      ValidRuns.cutOff hW hM hE hI hsem (fun _ _ _ => Set.Subset.rfl) hb hc (n + 1) hsd ha hm
    rw [Tree.dagger_fix b a] at hvd hF ⊢
    rw [Tree.cutOff_succ b _ n a] at hvc ⊢
    have hrefl : D₁ ⊆ D₁ := Finset.Subset.refl _
    have hFn : Fits sem (Cfg.one T t (Tree.bind (b a) (Sum.elim Tree.ret
        (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n))) p o) (E.part q) :=
      fits_one_iff.1 hF
    have hFu : Fits sem (Cfg.one T t (b a) p o) (E.part q) := by
      obtain ⟨z, hz⟩ := hF
      exact ⟨z, fitsAt_one_cast hz⟩
    have hGn := (hvc.valid hW hrefl hK (stopOk_empty o) hFn).sound
    have hG := (hvd.valid hW hrefl hK (stopOk_empty o) hF).sound

    have key : ∀ (D₂ : Finset 𝔸) (z₁ : X ⊕ A) (r₁ : Part 𝔸 W Fml),
        (sys M sem (SSA.Pool.Env.quiet 𝔸 W Fml (X ⊕ A))).SReach (D₁, Cfg.one T t (b a) p o, E.part q)
          (D₂, Cfg.done T t z₁ r₁ o, E.part q) →
        Known E D₂ (Cfg.one T t (Sum.elim Tree.ret
          (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n) z₁) r₁ o) q ∧
        ((∃ σ' q', Ends M sem E D₂ (Cfg.one T t (Sum.elim Tree.ret
            (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n) z₁) r₁ o) q σ' q') →
          ∃ (D₃ : Finset 𝔸) (y : X) (r : Part 𝔸 W Fml), (sys M sem E).SReach
            (D₂, Cfg.one T t (Sum.elim Tree.ret (Tree.dagger b) z₁) r₁ o, q)
            (D₃, Cfg.done T t y r o, q)) ∧
        ∀ (Dw : Finset 𝔸) (z' : X) (r' : Part 𝔸 W Fml), (sys M sem E).SReach
            (D₂, Cfg.one T t (Sum.elim Tree.ret
              (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n) z₁) r₁ o, q)
            (Dw, Cfg.done T t z' r' o, q) →
          ShLeB387 M sem E D₁ (D₂, Cfg.one T t (Sum.elim Tree.ret (Tree.dagger b) z₁) r₁ o, q)
            (Dw, Cfg.done T t z' r' o, q) := by
      intro D₂ z₁ r₁ hend
      obtain ⟨hD₁₂, hz₁, hK₂, hmid⟩ := ValidRuns.done_start hW hu hrefl hK hFu hend
      obtain ⟨Dm, -, hsr⟩ := sreach_bind_of_end (E := E)
        (κ := (Sum.elim Tree.ret (Tree.dagger b) : X ⊕ A → Tree (thrSigF 𝔸 Fml S).R X)) hend
      have hFκ : Fits sem (Cfg.one T t (Sum.elim Tree.ret (Tree.dagger b) z₁) r₁ o) (E.part q) :=
        fits_reach hsr.reach hF
      refine ⟨hK₂.known (hκn.apply_of (hsd.trans hD₁₂) hz₁), ?_⟩
      cases z₁ with
      | inl y =>
        refine ⟨fun _ => ?_, fun Dw z' r' hsw => ?_⟩
        · obtain ⟨D₃, h⟩ := sreach_ret_done (D := D₂) hFκ
          exact ⟨D₃, y, r₁, h⟩
        · obtain ⟨rfl, rfl⟩ := sreach_ret_inv hsw
          have hKr : Known E D₂ (Cfg.one T t (Tree.ret z') r' o) q :=
            hK₂.known (hκn.apply_of (hsd.trans hD₁₂) hz₁)
          exact (ShLeB387.more hW hE hsem hKr hD₁₂ (names_of_reach hsw.reach)).trans
            (ShLe.ret_done D₁ Dw T t z' r' o q)
      | inr a' =>
        have ha' : Supports (↑D₂ : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) :=
          fun π hπ => by
            have h : (Sum.inr (π • a') : X ⊕ A) = Sum.inr a' := hz₁ π hπ
            rw [Tree.smul_ret, Sum.inr.inj h]
        have hm' : (a', r₁) ∈ J D₂ := hmid
        obtain ⟨h1, h2⟩ := ih (hsd.trans hD₁₂) ha' hm' hK₂ hFκ
        exact ⟨h1, fun Dw z' r' hsw => (h2 Dw z' r' hsw).mono hD₁₂⟩
    refine ⟨fun hends => ?_, fun D₃ y r hsr => ?_⟩
    · obtain ⟨D₂, z₁, r₁, hend⟩ :=
        DetThru.bind_end hW hM hE hI hsem hκn hsd hdu hrefl hK hFn hGn hends
      exact DetThru.bind_sreach_done hW hM hE hI hsem hκn hsd hdu hrefl hK hFn hGn hend
        (key D₂ z₁ r₁ hend).2.1 hends
    · have hends : ∃ σ' q', Ends M sem E D₁ (Cfg.one T t (Tree.bind (b a) (Sum.elim Tree.ret
          (Tree.cutOff b (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) n))) p o) q σ' q' :=
        ⟨_, _, one_done_pool, D₃, hsr.reach⟩
      obtain ⟨D₂, z₁, r₁, hend⟩ :=
        DetThru.bind_end hW hM hE hI hsem hκn hsd hdu hrefl hK hFn hGn hends
      obtain ⟨hKκ, -, h2⟩ := key D₂ z₁ r₁ hend
      exact DetThru.bind_shLe_done hW hM hE hI hsem hκn hκ hsd hdu hrefl hK hFn
        (hvc.valid hW hrefl hK.noMv (stopOk_empty o) hFn).sound hG hend hKκ h2 hsr

end Loop

theorem DetThru.dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {A : Type u} [Nominal 𝔸 A] {D sd : Finset 𝔸} {b : A → Tree (thrSigF 𝔸 Fml S).R (X ⊕ A)}
    {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {a : A} {p : Part 𝔸 W Fml}
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (hb : FunSupports (↑sd : Set 𝔸) b) (hsd : sd ⊆ D)
    (hc : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → (a', r) ∈ J D' →
      ValidRuns M sem (fun D => sumPost (Set.univ : Set (X × Part 𝔸 W Fml)) (J D)) (fun _ => ∅) D'
        (b a') r)
    (hd : ∀ D' a' r, sd ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret a' : Tree (thrSigF 𝔸 Fml S).R A) → supp r ⊆ D' →
      (a', r) ∈ J D' → DetThru M sem D' (b a') r)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (_hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger b a) p) :
    DetThru M sem D (Tree.dagger b a) p := by
  intro E _ D₁ q t T o hD hK hF
  have hsd₁ : sd ⊆ D₁ := hsd.trans hD
  have ha₁ := ha.mono (Finset.coe_subset.2 hD)
  have hm₁ : (a, p) ∈ J D₁ := hJ D D₁ hD hm
  refine ⟨fun hends => ?_, fun D₂ y r hsr => ?_⟩
  · obtain ⟨σ', q', he, D', hr⟩ := hends
    obtain ⟨n, τ', hr', hτ⟩ := cut_reach_one (c := b)
      (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) hr
    obtain rfl := hτ he
    exact (DetThru.dagger_cut hW hM hE hI hsem hb hc hd n hsd₁ ha₁ hm₁ hK hF).1
      ⟨_, _, he, D', hr'⟩
  · have hrn : (sys M sem E.noMv).SReach (D₁, Cfg.one T t (Tree.dagger b a) p o, q)
        (D₂, Cfg.done T t y r o, q) :=
      sreach_part (E₁ := E) (q₁ := q) (E₂ := E.noMv) (q₂ := q) rfl hsr
    obtain ⟨n, τ', hr', hτ⟩ := cut_reach_one (E := E.noMv) (c := b)
      (fun _ => (⊥ : Tree (thrSigF 𝔸 Fml S).R X)) hrn.reach
    obtain rfl := hτ one_done_pool
    exact (DetThru.dagger_cut hW hM hE hI hsem hb hc hd n hsd₁ ha₁ hm₁ hK hF).2 D₂ y r
      (noMv_sreach hr')

end SC.Pool

end SSA.Vb0560279.Proofs
