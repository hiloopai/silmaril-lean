module

public import Silmaril.SSA.LoopConversion.Labels.Defs

/-! Recover the solo premises from typed inputs and restore the tokens at the exit. -/

public section
namespace SSA.LoopConversion.Labels.Proofs

open Nom SepAlg Machine Designated.SC Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}

private theorem support (e : CTm T Γ ξ l (.lab k)) (γ : I.env Γ) :
    FunSupports (↑(supp (𝔸 := A) γ) : Set A) (base e γ) := by
  intro π hp x
  unfold base Tree.exits
  rw [Tree.smul_bind, Tree.smul_cut, e.funSupports_den γ π hp]
  congr 1
  funext j
  rw [Tree.funSupports_unEnd _ π hp, smul_inv_smul]

include hw hl in
private theorem lift (pr : Private e) (γ : I.env Γ) :
    e.den γ = fun x => Tree.thrF (base e γ x) :=
  funext fun x => Refinement.UniformDer.lift_local (CTm.den_local hl hw e pr.1 γ x)

include he hi hw hl

private theorem typed (pr : Private e) (vl : CValidLab L e K)
    {γ : I.env Γ} {x : I.lab k} {w : W} (ow : Owned K γ x w) :
    ¬ I.Mt.Faults (base e γ x) w ∧
      ∀ y v, I.Mt.Exits (base e γ x) w ∅ y v → Owned L γ y v := by
  obtain ⟨τ, o, sat⟩ := ow
  let D : Finset A := supp γ ∪ supp x ∪ supp (w, τ)
  have safe := vl γ x _ sat D Finset.subset_union_left Finset.subset_union_right
  rw [lift hw hl pr] at safe
  have he' := Model.mt_equivariant he
  have nf : ¬ I.Mt.Faults (base e γ x) w := by
    intro bad
    have test := safe.not_faults_cut he' (Model.mt_noInvent hi hw) (join_emp w)
    rw [Tree.cut_thrF] at test
    exact test (Halts.bind_left he' he'.fault (sd := D) (fun π _ _ => Tree.smul_ret π _) bad)
  refine ⟨nf, fun y v ex => ?_⟩
  have sc : Supports (↑D : Set A) (base e γ x) :=
    ((support e γ).apply x).mono (Finset.coe_subset.mpr Finset.subset_union_left)
  obtain ⟨π, _, z, v', fixes, path, eq, j⟩ :=
    ex.segEnd_perm he' hw (Model.mt_persAct hl hw) sc nf (join_emp w)
      (F := D ∪ supp y ∪ supp v) (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.disjoint_empty_left _)
  rw [NomSepAlg.smul_emp] at j
  have yz : z = y := smul_left_cancel π (eq.trans
    (supp_supports y π (fun a ha => fixes a (by simp [Finset.mem_coe.mp ha]))).symm)
  have vv : v' = v := smul_left_cancel π ((join_func (join_emp _) j).trans
    (supp_supports v π (fun a ha => fixes a (by simp [Finset.mem_coe.mp ha]))).symm)
  obtain ⟨O, post⟩ := safe.segEnd_thrF path
  exact ⟨τ, o.set O, yz ▸ vv ▸ post⟩

theorem body (pr : Private t) (vt : CValidLab (.prod K J) t J) (γ : I.env Γ) :
    Body I.Mt (supp γ) (Owned J γ) (base t γ) :=
  ⟨support t γ, pr.2 γ, fun _ _ ow => (typed he hi hw hl pr vt ow).1,
    fun ow ex => (typed he hi hw hl pr vt ow).2 _ _ ex⟩

theorem conversion (pr : Private h) (vh : CValidLab J' h J)
    (ends : ∀ γ x w, Owned J γ x w → ¬ I.Mt.Diverges (base h γ x) w) (γ : I.env Γ) :
    Conversion I.Mt (supp γ) (Owned J γ) (Owned J' γ) (base h γ) :=
  ⟨support h γ, pr.2 γ, fun _ _ ow => (typed he hi hw hl pr vh ow).1,
    ends γ, fun ow ex => (typed he hi hw hl pr vh ow).2 _ _ ex⟩

theorem single_of_det (hv : CEffLab (EffSem.std he hi hw hl) L e K)
    (det : ∀ x, (K.fx x).has .det) : Single K e := by
  rintro γ x w ⟨τ, o, sat⟩
  let D : Finset A := supp γ ∪ supp x ∪ supp (w, τ)
  have hπ := hv .det γ x (det x) _ sat D Finset.subset_union_left Finset.subset_union_right
  have sc : Supports (↑D : Set A) (e.den γ x) :=
    ((e.funSupports_den γ).apply x).mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have p : I.Mt.psiDet _ D (base e γ x) w := by
    refine psiDet_bind (Model.mt_equivariant he) (Model.mt_noInvent hi hw) hw
      (Model.mt_persAct hl hw) (Tree.supports_cut sc) (Tree.funSupports_unEnd _) hπ.unfold.seg ?_
    intro D' z r ex
    obtain ⟨y, rfl, _⟩ := hπ.ends_exits (fun _ _ _ hg => thrGen_det hg) D' z r ex
    exact psiDet_ret D' y r
  exact psiDet_iff.mp p _ _ (join_emp w)

theorem total (pr : Private h) (vh : CValidLabT J' h J) (γ : I.env Γ) :
    Conversion I.Mt (supp γ) (Owned J γ) (Owned J' γ) (base h γ) := by
  refine conversion he hi hw hl pr vh.forget ?_ γ
  rintro γ x w ⟨τ, o, sat⟩ bad
  let D : Finset A := supp γ ∪ supp x ∪ supp (w, τ)
  obtain ⟨n, O, hh⟩ := SSA.Ref.exists_allows o
  have safe := vh γ x _ sat D Finset.subset_union_left Finset.subset_union_right n O hh
  rw [lift hw hl pr] at safe
  have he' := Model.mt_equivariant he
  have test := SafeDTotRev.not_diverges_cut he' (Model.mt_noInvent hi hw) trivial safe emp w (join_emp w)
  rw [Tree.cut_thrF] at test
  exact test (bad.bind_left he' (sd := D) (fun π _ _ => Tree.smul_ret π _))

private theorem square (pt : Private t) (pu : Private u) (ph : Private h)
    (empty : UniformDer.AdmitsEmpty J)
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h)
    (γ : I.env Γ) (x : I.lab m) (w : W) (ow : Owned J γ x w) :
    Pool.EquivRet I.Mt T.sem (supp γ ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.bind (base t γ x) (hat (base h γ))))
      (Tree.thrF (Tree.bind (base h γ x) (base u γ))) (w, emp) := by
  obtain ⟨τ, o, sat⟩ := ow
  obtain ⟨o', sat'⟩ := empty γ x _ sat
  let D : Finset A := supp γ ∪ supp x ∪ supp w
  have hp : supp (𝔸 := A) ((w, emp) : Part A W T.Fml) ⊆ D := by
    rw [supp_prod, supp_emp, Finset.union_empty]
    exact Finset.subset_union_right
  have eq := (sq γ x _ sat' D Finset.subset_union_left hp).2.2
  have hs : (CTm.pair (.fst .stoup) (h.ssubst (.snd .stoup)) :
      CTm T Γ ξ (.prod k m') (.lab (.prod k m))).den γ =
      fun y => Tree.thrF (hat (base h γ) y) := by
    funext y
    cases y with
    | inl y => exact (Tree.thrF_ret _).symm
    | inr x =>
      change (h.ssubst (.snd .stoup)).den γ x = _
      rw [CTm.den_ssubst_lab, lift hw hl ph]
      simp only [hat, Sum.elim_inr, Tree.thrF_bind, Tree.thrF_ret]
      rfl
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, hs, lift hw hl pt, lift hw hl pu, lift hw hl ph] at eq
  rw [Tree.thrF_bind, Tree.thrF_bind]
  exact eq

omit he hi hw hl in
private theorem restore (L : Bridge I.Mt T.sem) {D D' : Finset A} {p : Part A W T.Fml}
    {f g : I.T (I.lab k)} (sf : Supports (↑D : Set A) f) (sg : Supports (↑D : Set A) g)
    (hf : Confined I.Mt f p.1) (hg : Confined I.Mt g p.1) (hp : supp p.1 ⊆ D) (sub : D ⊆ D')
    (cmp : Pool.EquivRet I.Mt T.sem D (Tree.thrF f) (Tree.thrF g) (p.1, emp)) :
    Pool.EquivRet I.Mt T.sem D' (Tree.thrF f) (Tree.thrF g) p := by
  have sf' := sf.mono (Finset.coe_subset.mpr sub)
  have sg' := sg.mono (Finset.coe_subset.mpr sub)
  have more {f g : I.T (I.lab k)} (s : Supports (↑D : Set A) f) (t : Supports (↑D : Set A) g)
      (a : Confined I.Mt f p.1) (b : Confined I.Mt g p.1) :
      Pool.LeRet I.Mt T.sem D (Tree.thrF f) (Tree.thrF g) (p.1, emp) →
        Pool.LeRet I.Mt T.sem D' (Tree.thrF f) (Tree.thrF g) (p.1, emp) := by
    rw [leRet_iff L.w1 L.eqv L.noInvent L.formulas L.i0 s t a b hp,
      leRet_iff L.w1 L.eqv L.noInvent L.formulas L.i0
        (s.mono (Finset.coe_subset.mpr sub)) (t.mono (Finset.coe_subset.mpr sub)) a b (hp.trans sub)]
    exact id
  have eq : Pool.EquivRet I.Mt T.sem D' (Tree.thrF f) (Tree.thrF g) (p.1, emp) :=
    ⟨more sf sg hf hg cmp.1, more sg sf hg hf cmp.2⟩
  have j : Join ((p.1, emp) : Part A W T.Fml) (emp, p.2) p := ⟨join_emp _, join_comm (join_emp _)⟩
  exact eq.frame (p := (p.1, emp)) L.w1 L.formulas (safe L.w1 sf' hf) (safe L.w1 sg' hg) j

theorem onRuns (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
    (vu : CValidLab (.prod K J') u J') (vh : CValidLabT J' h J)
    (pt : Private t) (pu : Private u) (ph : Private h)
    (empty : UniformDer.AdmitsEmpty J) (results : FiniteResults J h ∨ Single J t)
    (sq : UniformDer.Square (PoolOrders.SC.EqSem.pool T he hi hw hl) K J J' t u h) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L (.fix e t) (h.ssubst (.fix e u)) J := by
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have ee := CEqLab.refl (E := E) he hw ve
  have old := ee.fix (CEqLab.refl he hw vt)
  have new := (ee.fix (CEqLab.refl he hw vu)).slet (CEqLab.refl he hw vh.forget)
  intro γ x q had D hD hp
  have v1 := (old γ x q had D hD hp).1
  have v2 := (new γ x q had D hD hp).1
  rw [CTm.den_ssubst_lab]
  refine ⟨v1, v2, ?_⟩
  have H : Bridge I.Mt T.sem :=
    ⟨hw, Model.mt_equivariant he, Model.mt_noInvent hi hw, T.sem_smul, h0⟩
  have a := body he hi hw hl pt vt γ
  have b := body he hi hw hl pu vu γ
  have z := total he hi hw hl ph vh γ
  have ow : Owned J γ x q.1.1 := ⟨q.1.2, q.2, had⟩
  have r := square he hi hw hl pt pu ph empty sq γ
  let f := Tree.dagger (base t γ)
  let g := fun x => Tree.bind (base h γ x) (Tree.dagger (base u γ))
  let D₀ := supp γ ∪ supp x ∪ supp (𝔸 := A) q.1.1
  have cmp : Pool.EquivRet I.Mt T.sem D₀ (Tree.thrF (f x)) (Tree.thrF (g x)) (q.1.1, emp) := by
    rcases results with fin | det
    · exact ⟨backward_finite H a b z (fun i w hi => (r i w hi).1) (fin γ) ow,
        forward H a b z (fun i w hi => (r i w hi).2) ow⟩
    · exact deterministic H a b z (fun i w hi => (r i w hi).2) (det γ) ow
  have sub : D₀ ⊆ D := by
    rw [supp_prod] at hp
    exact Finset.union_subset hD (Finset.subset_union_left.trans hp)
  have sf : Supports (↑D₀ : Set A) (f x) :=
    (a.support.dagger.apply x).mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have sg : Supports (↑D₀ : Set A) (g x) :=
    ((support_bind z.support b.support.dagger).apply x).mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have pre := restore (p := q.1) H sf sg (confined_loop H.eqv a ow)
    (prefix_safe H.eqv z ow (Acts.dagger b.actions) (fun _ _ j => (confined_loop H.eqv b j).2))
    Finset.subset_union_right sub cmp
  have ef : Tree.thrF (f x) = Tree.dagger (t.den γ) x := by
    rw [lift hw hl pt]
    exact Tree.thrF_dagger _ _
  have eg : Tree.thrF (g x) = Tree.bind (h.den γ x) (Tree.dagger (u.den γ)) := by
    unfold g
    rw [Tree.thrF_bind, lift hw hl ph, lift hw hl pu]
    simp only [Tree.thrF_dagger]
  rw [ef, eg] at pre
  have assoc : Tree.bind (h.den γ x) ((e.fix u).den γ) =
      Tree.bind (Tree.bind (h.den γ x) (Tree.dagger (u.den γ))) (e.den γ) :=
    (Tree.bind_assoc _ _ _).symm
  change I.Mt.SafeDRev _ _ _ _ (Tree.bind (h.den γ x) ((e.fix u).den γ)) _ at v2
  rw [assoc] at v2 ⊢
  exact pre.bind_left hw (Model.mt_persAct hl hw) H.eqv H.noInvent H.formulas
    (e.funSupports_den γ) (Finset.subset_union_left.trans hD)
    (validRuns_univ monotone_const v1) (validRuns_univ monotone_const v2)

omit he hi hw hl in
private theorem immediate_private : Private (.snd .stoup : CTm T Γ ξ (.prod k m) (.lab m)) := by
  refine ⟨trivial, fun γ x => ?_⟩
  change Acts _ (Tree.exits (Tree.ret (Sum.inr x) : T.Tr (I.lab k ⊕ I.lab m)))
  rw [Tree.exits_ret]
  exact Acts.ret _ _

theorem immediate (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
    (ve : CValidLab L e K) (vh : CValidLabT J' h J) (ph : Private h)
    (empty : UniformDer.AdmitsEmpty J) :
    CEqLab (PoolOrders.SC.EqSem.pool T he hi hw hl) L
      (.fix e (.snd .stoup)) (h.ssubst (.fix e (.snd .stoup))) J := by
  let E := PoolOrders.SC.EqSem.pool T he hi hw hl
  have jump {i : S.LTy} (P : LTyR T.parts Γ i) :
      CEqLab E (.prod K P) (.snd .stoup : CTm T Γ ξ (.prod k i) (.lab i)) (.snd .stoup) P :=
    (CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret (.prod K P))).snd
  have one : Single J (.snd .stoup : CTm T Γ ξ (.prod k m) (.lab m)) := by
    intro γ x w _
    change I.Mt.OneOut (Tree.exits (Tree.ret (Sum.inr x) : T.Tr (I.lab k ⊕ I.lab m))) w
    rw [Tree.exits_ret]
    exact psiDet_iff.mp (psiDet_ret ∅ _ w) _ _ (join_emp w)
  refine onRuns he hi hw hl h0 ve (jump J).left (jump J').left vh
    immediate_private immediate_private ph empty (.inr one) ?_
  have eq := (jump J').slet (CEqLab.refl he hw vh.forget)
  intro γ x q sat D env hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  change RelAt E _ γ D (Tree.bind (Tree.ret (Sum.inr x) : T.Tr (I.lab k ⊕ I.lab m)) _) _ _
  rw [Tree.ret_bind]
  change RelAt E _ γ D ((h.ssubst (.snd .stoup)).den γ x) _ _
  rw [CTm.den_ssubst_lab]
  exact eq γ x q sat D env hp

end SSA.LoopConversion.Labels.Proofs
