module

public import Silmaril.SSA.LoopConversion.Cuts.Thms
public import Silmaril.SSA.Refinement.UniformDer.Finite.Thms
public import Silmaril.SSA.LocalDivergence.Orbits.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms

/-!
# Divergence with a fixed observer in Neel Krishnaswami's loop square

Independent extension of the finite cuts in `SSA.LoopConversion.Labels`.
See *ssa-v2*, `notes/concurrent/ghost.md`, case (c) at
`40205948d21147ae5b2b42aff969102051e0c930`, and `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LoopConversion.Divergence.Proofs

open Nom SepAlg Pool Designated.SC Designated.Ref Labels
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)

private noncomputable def enter (h : CTm T Γ ξ m' (.lab m)) (c : CTm T Γ ξ (.prod l m') (.lab m')) :
    CTm T Γ ξ (.prod l (.prod m m')) (.lab (.prod m m')) :=
  let next := CTm.snd (.snd .stoup)
  .pair (.slet next h) (.slet (.pair (.fst .stoup) next) c)

include he hw in
private theorem enter_valid {c : CTm T Γ ξ (.prod l m') (.lab m')}
    (vh : CValidLab J' h J) (vc : CValidLab (.prod L J') c J') :
    CValidLab (.prod L (.prod J J')) (enter h c) (.prod J J') := by
  let E := EqSem.ofSafe T he hw
  have a : CEqLab (ξ := ξ) E (.prod L (.prod J J')) .stoup .stoup (.prod L (.prod J J')) :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret _)
  exact ((a.snd.snd.slet (CEqLab.refl he hw vh)).pair
    ((a.fst.pair a.snd.snd).slet (CEqLab.refl he hw vc))).left

variable {c : CTm T Γ ξ (.prod l m') (.lab m')}

private theorem enter_right (γ : I.env Γ) (y : I.lab m') :
    (enter h c).den γ (Sum.inr y) =
      Tree.bind (c.den γ y) (Tree.rmap (Sum.inr : I.lab m' → I.lab m ⊕ I.lab m')) := by
  change Tree.bind (c.den γ y) _ = _
  congr 1
  funext z
  cases z <;> rfl

private theorem enter_loop (γ : I.env Γ) (x : I.lab m) :
    Tree.dagger ((enter h c).den γ) (.inl x) = Tree.bind (h.den γ x) (Tree.dagger (c.den γ)) := by
  rw [Tree.dagger_fix]
  change Tree.bind (Tree.bind (h.den γ x) (fun y => Tree.ret (Sum.inr (Sum.inr y)))) _ = _
  rw [Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.ret_bind]
  exact Tree.dagger_unif ((enter h c).den γ) (c.den γ) Sum.inr (enter_right γ) y

private theorem enter_cut (γ : I.env Γ) (n : ℕ) (x : I.lab m) :
    Tree.cutOff ((enter h c).den γ) (fun _ => ⊥) (n + 1) (.inl x) =
      Tree.bind (h.den γ x) (Tree.cutOff (c.den γ) (fun _ => ⊥) n) := by
  have right : ∀ n y, Tree.cutOff ((enter h c).den γ) (fun _ => ⊥) n (.inr y) =
      Tree.cutOff (c.den γ) (fun _ => ⊥) n y := by
    intro j
    induction j with
    | zero => intro y; simp only [Tree.cutOff, Tree.rounds, Tree.ret_bind, Sum.elim_inr]
    | succ j ih =>
      intro y
      rw [Tree.cutOff_succ, Tree.cutOff_succ, enter_right, Tree.rmap_bind]
      simp only [ih]
  rw [Tree.cutOff_succ]
  change Tree.bind (Tree.bind (h.den γ x) (fun y => Tree.ret (Sum.inr (Sum.inr y)))) _ = _
  rw [Tree.bind_assoc]
  simp only [Tree.ret_bind, Sum.elim_inr, right]

include he hw in
theorem round_valid (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J) :
    CValidLab (.prod L J) (UniformDer.withExit e t) J := by
  let E := EqSem.ofSafe T he hw
  have a : CEqLab (ξ := ξ) E (.prod L J) .stoup .stoup (.prod L J) :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret _)
  exact (((a.fst.slet (CEqLab.refl he hw ve)).pair a.snd).slet (CEqLab.refl he hw vt)).left

include he hi hw hl in
theorem invariant (vc : CValidLab (.prod L J') c J') (γ : I.env Γ) (o : Obs) :
    let inv := Machine.namesPost (postD J' γ o)
    UnifHyp I.Mt T.sem inv inv (supp γ) (c.den γ) (c.den γ) id := by
  let inv := Machine.namesPost (postD J' γ o)
  have mono : ∀ D U, D ⊆ U → inv D ⊆ inv U := fun _ _ h _ a => ⟨a.1, a.2.trans h⟩
  have body : ∀ D x p, supp γ ⊆ D → Supports (↑D : Set A) (Tree.ret x : T.Tr (I.lab m')) →
      (x, p) ∈ inv D → I.Mt.SafeDRev T.sem (fun U => sumPost Set.univ (inv U)) (fun _ => ∅)
        D (c.den γ x) p := by
    rintro D x p env ent ⟨⟨O, hO⟩, hp⟩
    have hv := (vc γ x (p, o.set O) hO D
      (Finset.union_subset env (SSA.Ref.supp_of_supports_ret ent)) hp).names he hw env hp
    rw [postD_set] at hv
    exact hv.conseq (by rintro _ ⟨_ | _, _⟩ hy; exact trivial; exact hy) (fun _ => subset_rfl)
  exact UnifHypRev.toPinned {
    hW := hw, hM := Model.mt_persAct hl hw, hE := Model.mt_equivariant he, hI := Model.mt_noInvent hi hw,
    hsem := T.sem_smul, hJ := mono, hJ' := mono, hcs := c.funSupports_den γ, hcs' := c.funSupports_den γ,
    hτs := fun _ _ _ => rfl, hτJ := fun _ _ _ h => h, hc := body, hc' := body }

variable {E : Pool.Env A W T.Fml (I.lab l)} [MulAction (FinPerm A) E.Q]
  {γ : I.env Γ} {x : I.lab m} {p : LPart A W T.Fml} {D : Finset A} {q : E.Q}
  {σ : Cfg A I.sig W T.Fml (I.lab l)} {i : A} {v : T.Tr (I.lab l)}

include he hi hw hl in
theorem fixed_cuts (vc : CValidLab (.prod L J') c J') {z : I.lab m'}
    (hz : Supports (↑D : Set A) (Tree.ret z : T.Tr (I.lab m'))) (env : supp γ ⊆ D)
    (inv : (z, p.1) ∈ Machine.namesPost (postD J' γ p.2) D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    let run := fun w => (sys I.Mt T.sem E).Div (D, σ.setThr i w p.1, q)
    let cut := fun n => Tree.cutOff (c.den γ) (fun _ => ⊥) n z
    SafeRet I.Mt T.sem D (Tree.dagger (c.den γ) z) p.1 ∧
    (∀ n, SafeRet I.Mt T.sem D (cut n) p.1) ∧
    (run (Tree.dagger (c.den γ) z) → ∀ n, run (cut n)) ∧
    (LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ I.lab m') →
      (∀ n, run (cut n)) → run (Tree.dagger (c.den γ) z)) := by
  let H := invariant he hi hw hl vc γ p.2
  have hs : SafeRet I.Mt T.sem D (Tree.dagger (c.den γ) z) p.1 :=
    Machine.SafeD.dagger H.hcs H.hc env hz inv
  have cmp : ∀ U a r, supp γ ⊆ U → Supports (↑U : Set A) (Tree.ret a : T.Tr (I.lab m')) →
      (a, r) ∈ Machine.namesPost (postD J' γ p.2) U →
      Pool.Le I.Mt T.sem U (Tree.bind (c.den γ a) (Tree.rmap id)) (c.den γ (id a)) r := by
    intro U a r hs ha hr
    have eq : (Tree.rmap id : I.lab l ⊕ I.lab m' → T.Tr (I.lab l ⊕ I.lab m')) = Tree.ret :=
      funext fun z => by cases z <;> rfl
    rw [eq, Tree.bind_ret]
    exact LeS.refl ((H.hc U a r hs ha hr).conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
  have ht' : (σ.setThr i (Tree.dagger (c.den γ) z) p.1).pool.val i =
      some (Tree.dagger (c.den γ) z, p.1) := FMap.val_insert_self _ _ _
  have hk' := hk.setThr ht hs.supports
  have hg' := hg.setThr ht hs subset_rfl (stopOk_empty _)
  refine ⟨hs, fun n => (LocalDivergence.cut_order H cmp n env hz inv).safe, ?_, ?_⟩
  · intro hd n
    have hv := LocalDivergence.stationary_cuts H cmp env hz inv ht' hk' hg' hd n
    rwa [Cfg.setThr_setThr] at hv
  · intro fin hd
    refine LocalDivergence.limit_div H fin env ht' hz inv hk' hg' fun n => ?_
    rw [Cfg.setThr_setThr]
    exact hd n

include he hi hw hl in
theorem prefixed_cuts (vh : CValidLab J' h J) (vc : CValidLab (.prod L J') c J')
    (had : p ∈ J.at γ x) (env : supp γ ∪ supp x ⊆ D) (part : supp p.1 ⊆ D)
    (ht : σ.pool.val i = some (v, p.1)) (hk : Known E D σ q) (hg : Good I.Mt T.sem D σ (E.part q)) :
    let run := fun w => (sys I.Mt T.sem E).Div (D, σ.setThr i w p.1, q)
    let full := Tree.bind (h.den γ x) (Tree.dagger (c.den γ))
    let cut := fun n => Tree.bind (h.den γ x) (Tree.cutOff (c.den γ) (fun _ => ⊥) n)
    SafeRet I.Mt T.sem D full p.1 ∧ (∀ n, SafeRet I.Mt T.sem D (cut n) p.1) ∧
    (run full → ∀ n, run (cut n)) ∧
    (LocalDivergence.FiniteBranching I.Mt T.sem (I.lab l ⊕ (I.lab m ⊕ I.lab m')) →
      (∀ n, run (cut n)) → run full) := by
  obtain ⟨O, hO⟩ := p.2.exists_set
  have inv : (Sum.inl x, p.1) ∈ Machine.namesPost (postD (.prod J J') γ p.2) D :=
    ⟨⟨O, by rw [hO]; exact had⟩, part⟩
  have ent : Supports (↑D : Set A) (Tree.ret (Sum.inl x) : T.Tr (I.lab m ⊕ I.lab m')) :=
    Machine.supports_ret_inl.mpr (SSA.Ref.supports_ret_of (Finset.subset_union_right.trans env))
  have result := fixed_cuts he hi hw hl (enter_valid he hw vh vc) ent (Finset.subset_union_left.trans env)
    inv ht hk hg
  dsimp only at result ⊢
  rw [enter_loop] at result
  obtain ⟨hs, hc, fw, bw⟩ := result
  refine ⟨hs, fun n => ?_, fun hd n => ?_, fun fin hd => bw fin fun n => ?_⟩
  · rw [← enter_cut]; exact hc _
  · rw [← enter_cut]; exact fw hd _
  cases n with
  | succ n => rw [enter_cut]; exact hd n
  | zero =>
    simp only [Tree.cutOff, Tree.rounds, Tree.ret_bind, Sum.elim_inr]
    exact ⟨_, ⟨i, _, FMap.val_insert_self _ _ _⟩, fun _ hb => .inl hb⟩

end SSA.LoopConversion.Divergence.Proofs
