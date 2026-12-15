module

public import Silmaril.SSA.Krishnaswami.Ord.RegRel.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Sink.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/RegSink.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Ord

open Flow

variable {S : Sig}

namespace Flow

variable {B X Y : Type} {F : Flow B X Y} {D D' : B → Option B} {a : Option B} {b : B} {C : Set B}

theorem proof_not_anc_child {n m : Option B} {x : B} (hx : D x = n) (hn : ¬ Anc D n m) :
    ¬ Anc D (some x) m := fun h' =>
  hn (Anc.trans (.step (by rw [hx]; exact .refl _)) h')

theorem IsSink.proof_par_b' (h : F.IsSink D D' a b C) : D' b = a :=
  (h.new_not_mem b h.not_mem).trans h.par_b

theorem IsSink.proof_ne (h : F.IsSink D D' a b C) (hroot : Rooted D) : a ≠ some b := by
  intro e
  have hs : SAnc D (some b) (some b) := by
    show Anc D (some b) (D b)
    rw [h.par_b, e]
    exact .refl _
  exact hroot.sanc_irrefl _ hs

theorem IsSink.proof_new_eq_a_iff (h : F.IsSink D D' a b C) (hroot : Rooted D) {x : B} :
    D' x = a ↔ D x = a ∧ x ∉ C := by
  by_cases hx : x ∈ C
  · rw [h.new_mem x hx]
    exact ⟨fun e => absurd e.symm (h.proof_ne hroot), fun e => absurd hx e.2⟩
  · rw [h.new_not_mem x hx]
    exact ⟨fun e => ⟨e, hx⟩, fun e => e.1⟩

theorem IsSink.proof_new_eq_b_iff (h : F.IsSink D D' a b C) {x : B} :
    D' x = some b ↔ D x = some b ∨ x ∈ C := by
  by_cases hx : x ∈ C
  · rw [h.new_mem x hx]
    exact ⟨fun _ => .inr hx, fun _ => rfl⟩
  · rw [h.new_not_mem x hx]
    exact ⟨.inl, fun e => e.resolve_right hx⟩

theorem IsSink.proof_not_child_b_of_mem (h : F.IsSink D D' a b C) (hroot : Rooted D) {x : B}
    (hx : x ∈ C) : D x ≠ some b := by
  rw [h.par_mem x hx]
  exact h.proof_ne hroot

theorem IsSink.proof_agree_of_not_anc (h : F.IsSink D D' a b C) {n : Option B} (ha : ¬ Anc D n a)
    (hb : ¬ Anc D n (some b)) (x : B) : D x = n ↔ D' x = n := by
  by_cases hx : x ∈ C
  · rw [h.new_mem x hx, h.par_mem x hx]
    exact ⟨fun e => absurd (e ▸ .refl _) ha, fun e => absurd (e ▸ .refl _) hb⟩
  · rw [h.new_not_mem x hx]

theorem IsSink.proof_child_a (h : F.IsSink D D' a b C) (hroot : Rooted D) {x : B} (hx : D x = a)
    (hxb : x ≠ b) : ¬ Anc D (some x) a ∧ ¬ Anc D (some x) (some b) := by
  have h1 : ¬ Anc D (some x) a := fun h' =>
    hroot.sanc_irrefl (some x) (show Anc D (some x) (D x) by rw [hx]; exact h')
  refine ⟨h1, fun h' => ?_⟩
  rcases h'.eq_or_sanc with e | s
  · exact hxb (Option.some.inj e)
  · have s' : Anc D (some x) (D b) := s
    rw [h.par_b] at s'
    exact h1 s'

theorem IsSink.proof_child_b (h : F.IsSink D D' a b C) (hroot : Rooted D) {x : B}
    (hx : D x = some b) : ¬ Anc D (some x) a ∧ ¬ Anc D (some x) (some b) := by
  have h2 : ¬ Anc D (some x) (some b) := fun h' =>
    hroot.sanc_irrefl (some x) (show Anc D (some x) (D x) by rw [hx]; exact h')
  refine ⟨fun h' => ?_, h2⟩
  have s1 : SAnc D (some x) (some b) := by
    show Anc D (some x) (D b)
    rw [h.par_b]
    exact h'
  exact h2 s1.anc

theorem IsSink.proof_not_sanc_sibling (h : F.IsSink D D' a b C) (hroot' : Rooted D') {x y : B}
    (hx : D' x = a) (hxb : x ≠ b) (hy : D y = a) : ¬ SAnc D' (some x) (some y) := by
  have h1 : ¬ Anc D' (some x) a := fun h' =>
    hroot'.sanc_irrefl (some x) (show Anc D' (some x) (D' x) by rw [hx]; exact h')
  intro s
  have s' : Anc D' (some x) (D' y) := s
  by_cases hyC : y ∈ C
  · rw [h.new_mem y hyC] at s'
    rcases s'.eq_or_sanc with e | s''
    · exact hxb (Option.some.inj e)
    · have s3 : Anc D' (some x) (D' b) := s''
      rw [h.proof_par_b'] at s3
      exact h1 s3
  · rw [h.new_not_mem y hyC, hy] at s'
    exact h1 s'

end Flow

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop} {G : Prog P}
  {D D' : P.KLab keep → Option (P.KLab keep)} {a : Option (P.KLab keep)} {b : P.KLab keep}
  {Cs : Set (P.KLab keep)}

theorem proof_relAt_sink_sub (hs : (P.flowOn keep).IsSink D D' a b Cs) (hroot' : Rooted D')
    {n : Option (P.KLab keep)} (ha : ¬ Anc D n a) (hb : ¬ Anc D n (some b)) : RelAt G D D' n :=
  RelAt.of_agree hroot' {n | ¬ Anc D n a ∧ ¬ Anc D n (some b)} ∅
    (fun _ hn x => hs.proof_agree_of_not_anc hn.1 hn.2 x)
    (fun _ hn x hx =>
      have hx' := (hs.proof_agree_of_not_anc hn.1 hn.2 x).2 hx
      .inl ⟨proof_not_anc_child hx' hn.1, proof_not_anc_child hx' hn.2⟩)
    (fun _ hn => hn.elim) n ⟨ha, hb⟩

theorem proof_relAt_sink (hs : (P.flowOn keep).IsSink D D' a b Cs) (hroot : Rooted D)
    (hroot' : Rooted D') : RelAt G D D' a := by
  intro Γs Ks Γs' Ks' νΓ νK νΓ' νK' d d'
  cases d with
  | dom _ Ca ch hk hpar hinj hsurj ρ hρ κ hκ sub =>
  cases d' with
  | dom _ Ca' ch' hk' hpar' hinj' hsurj' ρ' hρ' κ' hκ' sub' =>
  intro Γ₀ K₀ ν₀ νK₀ σ σ' lam lam' hσ hσ' hlam hlam' hg
  have hab : a ≠ some b := hs.proof_ne hroot
  -- the children of `a` and of `b` in the two trees
  have hSa : {x | D x = a} = Cs ∪ insert b {x | D' x = a ∧ x ≠ b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, hs.proof_new_eq_a_iff hroot]
    constructor
    · intro hx
      by_cases hxC : x ∈ Cs
      · exact .inl hxC
      · by_cases hxb : x = b
        · exact .inr (.inl hxb)
        · exact .inr (.inr ⟨⟨hx, hxC⟩, hxb⟩)
    · rintro (hx | rfl | hx)
      · exact hs.par_mem x hx
      · exact hs.par_b
      · exact hx.1.1
  have hSa' : {x | D' x = a} = insert b {x | D' x = a ∧ x ≠ b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · intro hx
      by_cases hxb : x = b
      · exact .inl hxb
      · exact .inr ⟨hx, hxb⟩
    · rintro (rfl | hx)
      · exact hs.proof_par_b'
      · exact hx.1
  have hSb' : {x | D' x = some b} = {x | D x = some b} ∪ Cs := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact hs.proof_new_eq_b_iff
  obtain ⟨Cc, chC, hEC⟩ := Enum.exists (P := P) Cs
  obtain ⟨Rr, chR, hER⟩ := Enum.exists (P := P) {x | D' x = a ∧ x ≠ b}
  obtain ⟨M, chM, hEM⟩ := Enum.exists (P := P) {x | D x = some b}
  have hEa : Enum Ca ch {x | D x = a} := Enum.of_dom hk hpar hinj hsurj
  have hEa' : Enum Ca' ch' {x | D' x = a} := Enum.of_dom hk' hpar' hinj' hsurj'
  have hEBR : Enum (b.1.1 :: Rr) (consCh b.1.2 chR) {x | D' x = a} := by
    rw [hSa']
    exact hER.cons b fun h => h.2 rfl
  have hECBR : Enum (Cc ++ (b.1.1 :: Rr)) (catCh chC (consCh b.1.2 chR)) {x | D x = a} := by
    rw [hSa]
    refine hEC.cat (hER.cons b fun h => h.2 rfl) (Set.disjoint_left.2 ?_)
    rintro x hxC (rfl | hx)
    · exact hs.not_mem hxC
    · exact ((hs.proof_new_eq_a_iff hroot).1 hx.1).2 hxC
  have hEMC : Enum (M ++ Cc) (catCh chM chC) {x | D' x = some b} := by
    rw [hSb']
    exact hEM.cat hEC (Set.disjoint_left.2 fun x hx hxC => hs.proof_not_child_b_of_mem hroot hxC hx)
  -- the scopes and labels in which the regions are compared
  have hg_b : Good D' (some b) (P.scopeName (a.map Subtype.val) ν₀)
      (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀) :=
    hg.child_dom hroot' hs.proof_par_b' hEBR
  have hg_c : ∀ x : P.KLab keep, D' x = some b →
      Good D' (some x) (P.scopeName (some b.1) (P.scopeName (a.map Subtype.val) ν₀))
        (P.labName (M ++ Cc) (catCh chM chC) (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀)) :=
    fun x hx => hg_b.child_dom hroot' hx hEMC
  have hI_BR : Inj (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀) := hg_b.2.1
  have hI_X3 : Inj (P.labName (M ++ Cc) (catCh chM chC)
      (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀)) :=
    hEMC.inj_labName hI_BR fun x hx => hg_b.2.2.2 x
      (show Anc D' (some b) (D' x) by rw [show D' x = some b from hx]; exact .refl _)
  have hK₀ : ∀ x, D x = a ∨ D x = some b → (P.flowOn keep).lab x ∉ names νK₀ := by
    intro x hx
    refine hg.2.2.2 x (hs.sanc ?_)
    show Anc D a (D x)
    rcases hx with hx | hx
    · rw [hx]
      exact .refl _
    · rw [hx]
      exact .step (by rw [hs.par_b]; exact .refl _)
  have hI_X1 : Inj (P.labName (Cc ++ (b.1.1 :: Rr)) (catCh chC (consCh b.1.2 chR)) νK₀) :=
    hECBR.inj_labName hg.2.1 fun x hx => hK₀ x (.inl hx)
  have hI_X2 : Inj (P.labName M chM
      (P.labName (Cc ++ (b.1.1 :: Rr)) (catCh chC (consCh b.1.2 chR)) νK₀)) := by
    refine hEM.inj_labName hI_X1 fun x hx => ?_
    rw [hECBR.names_labName]
    rintro (h | ⟨y, hy, hyx⟩)
    · exact hK₀ x (.inr hx) h
    · obtain rfl : y = x := (P.flowOn keep).lab_inj hyx
      exact hab ((show D y = a from hy).symm.trans hx)
  -- the renamings from the two derivations
  obtain ⟨πC, hπC⟩ := hEC.map hEa (fun x hx => hs.par_mem x hx)
  obtain ⟨πa, hπa⟩ := hEa.bij hECBR
  obtain ⟨πR, hπR⟩ := hER.map hEa' (fun x hx => hx.1)
  obtain ⟨πa', hπa'⟩ := hEa'.bij hEBR
  obtain ⟨μC, hμC⟩ : ∃ μC : Ren (Ca ++ Ks) (Cc ++ ((b.1.1 :: Rr) ++ K₀)),
      NP (P.labName Ca ch νK)
        (P.labName Cc chC (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀)) μC :=
    ⟨_, NP.comp (NP.comp (NP_appLift hlam) (NP_appMap _ hπa))
      (NP_assoc chC (consCh b.1.2 chR) νK₀)⟩
  obtain ⟨μR, hμR⟩ : ∃ μR : Ren (Ca' ++ Ks') ((b.1.1 :: Rr) ++ K₀),
      NP (P.labName Ca' ch' νK') (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀) μR :=
    ⟨_, NP.comp (NP_appLift hlam') (NP_appMap _ hπa')⟩
  have hσ₁ := NP_scope (P := P) (a.map Subtype.val) hσ
  have hσ₁' := NP_scope (P := P) (a.map Subtype.val) hσ'
  -- the blocks of `C` and of the rest, in the scope and the labels of (H2)
  obtain ⟨W_C, hW_C⟩ : ∃ W_C : ∀ ⦃A : S.Ty⦄, Var Cc A →
      Rgn S (A :: ext (ent (a.map Subtype.val) ++ Γ₀) (P.bnd (a.map Subtype.val)))
        (Cc ++ ((b.1.1 :: Rr) ++ K₀)),
      ∀ ⦃A : S.Ty⦄ (c : Var Cc A),
        W_C c = (sub (πC c)).rr G (extLift _ (Ren.appLift _ σ)) μC :=
    ⟨fun _ c => (sub (πC c)).rr G (extLift _ (Ren.appLift _ σ)) μC, fun _ _ => rfl⟩
  obtain ⟨W_R, hW_R⟩ : ∃ W_R : ∀ ⦃A : S.Ty⦄, Var Rr A →
      Rgn S (A :: ext (ent (a.map Subtype.val) ++ Γ₀) (P.bnd (a.map Subtype.val)))
        ((b.1.1 :: Rr) ++ K₀),
      ∀ ⦃A : S.Ty⦄ (r : Var Rr A),
        W_R r = (sub' (πR r)).rr G (extLift _ (Ren.appLift _ σ')) μR :=
    ⟨fun _ r => (sub' (πR r)).rr G (extLift _ (Ren.appLift _ σ')) μR, fun _ _ => rfl⟩
  -- the block `b` in the tree `D`: its children are `M`
  have key_b : ∀ (x : Var P.N b.1.1) (hx : keep ⟨b.1.1, x⟩)
      (e : P.Der keep D (ext (ent (a.map Subtype.val) ++ Γs) (P.bnd (a.map Subtype.val)))
        (P.scopeName (a.map Subtype.val) νΓ) (Ca ++ Ks) (P.labName Ca ch νK)
        (some ⟨⟨b.1.1, x⟩, hx⟩)), x = b.1.2 →
      ∃ (ρb : Ren (P.use (some b.1))
          (ext (ent (a.map Subtype.val) ++ Γ₀) (P.bnd (a.map Subtype.val))))
        (κb : Ren (P.jmp (some b.1)) (M ++ (Cc ++ ((b.1.1 :: Rr) ++ K₀))))
        (W_M : ∀ ⦃A : S.Ty⦄, Var M A →
          Rgn S (A :: ext (b.1.1 :: ext (ent (a.map Subtype.val) ++ Γ₀)
            (P.bnd (a.map Subtype.val))) (P.bnd (some b.1))) (M ++ (Cc ++ ((b.1.1 :: Rr) ++ K₀)))),
        NP (P.useName (some b.1)) (P.scopeName (a.map Subtype.val) ν₀) ρb ∧
        NP (P.jmpName (some b.1)) (P.labName M chM (P.labName Cc chC
          (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀))) κb ∧
        (∀ μ : Ren (Ca ++ Ks) ((Cc ++ (b.1.1 :: Rr)) ++ K₀),
          NP (P.labName Ca ch νK)
            (P.labName (Cc ++ (b.1.1 :: Rr)) (catCh chC (consCh b.1.2 chR)) νK₀) μ →
          Rgn.Eqv (e.rr G (extLift _ (Ren.appLift _ σ)) μ)
            ((lvl (G.blk (some b.1)) (Ren.appLift (ent (some b.1)) ρb) M κb W_M).lren
              (Ren.assocInv Cc))) ∧
        (∀ ⦃A : S.Ty⦄ (m : Var M A) (x' : Var P.N A) (hx' : keep ⟨A, x'⟩) {Γe Ke : Ctx S}
          {νe : ∀ ⦃A : S.Ty⦄, Var Γe A → P.VarName A} {νKe : ∀ ⦃A : S.Ty⦄, Var Ke A → P.LabName A}
          (e' : P.Der keep D' Γe νe Ke νKe (some ⟨⟨A, x'⟩, hx'⟩)) (σe : Ren Γe _) (μe : Ren Ke _),
          x' = chM m →
          NP νe (P.scopeName (some b.1) (P.scopeName (a.map Subtype.val) ν₀)) σe →
          NP νKe (P.labName (M ++ Cc) (catCh chM chC)
            (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀)) μe →
          Rgn.Eqv (e'.rr G σe μe) ((W_M m).lren (Ren.assocInv M))) := by
    intro x hx e hxe
    subst hxe
    cases e with
    | dom _ Cb chb hkb hparb hinjb hsurjb ρb hρb κb hκb subb =>
    have hEb : Enum Cb chb {x | D x = some b} := Enum.of_dom hkb hparb hinjb hsurjb
    obtain ⟨πM, hπM⟩ := hEM.bij hEb
    obtain ⟨πbM, hπbM⟩ := hEb.bij hEM
    have hσΔ := NP_scope (P := P) (some b.1) hσ₁
    have hμM : NP (P.labName Cb chb (P.labName Ca ch νK))
        (P.labName M chM (P.labName Cc chC (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀)))
        ((Ren.appLift Cb μC).comp (Ren.appMap _ πbM)) :=
      NP.comp (NP_appLift hμC) (NP_appMap _ hπbM)
    refine ⟨ρb.comp (extLift _ (Ren.appLift _ σ)),
      κb.comp ((Ren.appLift Cb μC).comp (Ren.appMap _ πbM)),
      fun A m => (subb (πM m)).rr G
        (extLift _ (Ren.appLift _ (extLift _ (Ren.appLift _ σ))))
        ((Ren.appLift Cb μC).comp (Ren.appMap _ πbM)),
      NP.comp hρb hσ₁, NP.comp hκb hμM, ?_, ?_⟩
    · intro μ hμ
      refine Rgn.Eqv.trans ?_ (Rgn.Eqv.of_eq (lvl_lren _ _ _ _ _ _).symm)
      refine Der.rr_eqv_lvl G _ Cb chb hkb hparb hinjb hsurjb ρb hρb κb hκb subb _ μ hσ₁ hμ
        hg_b.1 chM hEM hI_X2 _ (NP.comp hρb hσ₁) _
        (NP.comp (NP.comp hκb hμM) (NP_appLift (NP_assocInv chC (consCh b.1.2 chR) νK₀))) _ ?_
      intro A c m hcm μ' hμ'
      obtain rfl : c = πM m := hinjb _ _ (hcm.trans (hπM m).symm)
      obtain rfl := NP.unique hμ'
        (NP.comp hμM (NP_appLift (NP_assocInv chC (consCh b.1.2 chR) νK₀))) hI_X2
      exact Rgn.Eqv.of_eq (Der.rr_lren G _ _ _ _).symm
    · intro A m x' hx' Γe Ke νe νKe e' σe μe hxm hσe hμe
      have hQ := hs.proof_child_b hroot (hparb (πM m))
      have hrel : Rel₁ G (subb (πM m)) e' :=
        Rel₁.of_rel ((hπM m).trans hxm.symm) _ _
          fun d'' => proof_relAt_sink_sub hs hroot' hQ.1 hQ.2 _ d''
      have hx'b : D' ⟨⟨A, x'⟩, hx'⟩ = some b :=
        hs.proof_new_eq_b_iff.2 (.inl (hEM.mem_of_eq m hx' hxm))
      refine (hrel _ _ _ _ _ _ hσΔ hσe (NP.comp hμM (NP_assocInv chM chC _)) hμe
        (hg_c _ hx'b)).symm.trans (Rgn.Eqv.of_eq ?_)
      exact (Der.rr_lren G _ _ _ _).symm
  obtain ⟨cb, hcb⟩ := hsurj b hs.par_b
  obtain ⟨ρb, κb, W_M, hρb, hκb, hP1, hP2⟩ := key_b (ch cb) (hk cb) (sub cb) hcb
  -- the block `b` in the tree `D'`: its children are `M` and `C`
  have key_b' : ∀ (x : Var P.N b.1.1) (hx : keep ⟨b.1.1, x⟩)
      (e' : P.Der keep D' (ext (ent (a.map Subtype.val) ++ Γs') (P.bnd (a.map Subtype.val)))
        (P.scopeName (a.map Subtype.val) νΓ') (Ca' ++ Ks') (P.labName Ca' ch' νK')
        (some ⟨⟨b.1.1, x⟩, hx⟩)), x = b.1.2 →
      ∀ μ : Ren (Ca' ++ Ks') ((b.1.1 :: Rr) ++ K₀),
        NP (P.labName Ca' ch' νK') (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀) μ →
        Rgn.Eqv (e'.rr G (extLift _ (Ren.appLift _ σ')) μ)
          (lvl (G.blk (some b.1)) (Ren.appLift (ent (some b.1)) ρb) (M ++ Cc)
            (κb.comp (Ren.assocInv M))
            (Rgn.catBlocks
              (fun _ c => ((W_C c).ren (wkExt b.1.1 (P.bnd (some b.1))).lift).lren (Ren.appR M))
              W_M)) := by
    intro x hx e' hxe μ hμ
    subst hxe
    cases e' with
    | dom _ Cb' chb' hkb' hparb' hinjb' hsurjb' ρb' hρb' κb' hκb' subb' =>
    refine Der.rr_eqv_lvl G _ Cb' chb' hkb' hparb' hinjb' hsurjb' ρb' hρb' κb' hκb' subb' _ μ
      hσ₁' hμ hg_b.1 (catCh chM chC) hEMC hI_X3 ρb hρb _
      (NP.comp hκb (NP_assocInv chM chC _)) _ ?_
    intro A c' x₀ hcx μ' hμ'
    have hσΔ' := NP_scope (P := P) (some b.1) hσ₁'
    rcases Var.app_cases M x₀ with ⟨m, rfl⟩ | ⟨c, rfl⟩
    · rw [catCh_appL] at hcx
      refine Rgn.Eqv.trans ?_ (Rgn.Eqv.of_eq (Rgn.catBlocks_appL _ _ m).symm)
      exact hP2 m _ _ (subb' c') _ μ' hcx hσΔ' hμ'
    · rw [catCh_appR] at hcx
      refine Rgn.Eqv.trans ?_ (Rgn.Eqv.of_eq (Rgn.catBlocks_appR _ _ c).symm)
      have hcC : (⟨⟨A, ch (πC c)⟩, hk (πC c)⟩ : P.KLab keep) ∈ Cs :=
        hEC.mem_of_eq c _ (hπC c)
      have hQ := hs.proof_child_a hroot (hpar (πC c)) fun e => hs.not_mem (e ▸ hcC)
      have hrel : Rel₁ G (sub (πC c)) (subb' c') :=
        Rel₁.of_rel ((hπC c).trans hcx.symm) _ _
          fun d'' => proof_relAt_sink_sub hs hroot' hQ.1 hQ.2 _ d''
      refine (hrel _ _ _ _ _ _ (NP.comp hσ₁ (NP_wkExt b.1 _)) hσΔ'
        (NP.comp (NP.comp hμC (NP_appR chM _)) (NP_assocInv chM chC _)) hμ'
        (hg_c _ (hparb' c'))).symm.trans (Rgn.Eqv.of_eq ?_)
      show _ = (((W_C c).ren (wkExt b.1.1 (P.bnd (some b.1))).lift).lren (Ren.appR M)).lren
        (Ren.assocInv M)
      rw [hW_C c]
      exact ((congrArg (fun r => (Rgn.lren r (Ren.appR M)).lren (Ren.assocInv M))
        (Der.rr_ren G (sub (πC c)) _ μC (wkExt b.1.1 (P.bnd (some b.1))))).trans
        ((congrArg (fun r => Rgn.lren r (Ren.assocInv M)) (Der.rr_lren G _ _ _ _)).trans
          (Der.rr_lren G _ _ _ _))).symm
  have hρa : NP (P.useName (a.map Subtype.val)) ν₀ (ρ.comp σ) := NP.comp hρ hσ
  have hκa : NP (P.jmpName (a.map Subtype.val))
      (P.labName (b.1.1 :: Rr) (consCh b.1.2 chR) νK₀) (κ'.comp μR) := NP.comp hκ' hμR
  -- the derivation over `D'` is the left side of (H2)
  have hL : Rgn.Eqv ((Der.dom a Ca' ch' hk' hpar' hinj' hsurj' ρ' hρ' κ' hκ' sub').rr G σ' lam')
      (lvl (G.blk (a.map Subtype.val)) (Ren.appLift _ (ρ.comp σ)) (b.1.1 :: Rr) (κ'.comp μR)
        (Rgn.consBlocks
          (lvl (G.blk (some b.1)) (Ren.appLift (ent (some b.1)) ρb) (M ++ Cc)
            (κb.comp (Ren.assocInv M))
            (Rgn.catBlocks
              (fun _ c => ((W_C c).ren (wkExt b.1.1 (P.bnd (some b.1))).lift).lren (Ren.appR M))
              W_M))
          W_R)) := by
    refine Der.rr_eqv_lvl G a Ca' ch' hk' hpar' hinj' hsurj' ρ' hρ' κ' hκ' sub' σ' lam' hσ' hlam'
      hg.1 (consCh b.1.2 chR) hEBR hI_BR _ hρa _ hκa _ ?_
    intro A c' y hcy μ hμ
    cases y with
    | z => exact key_b' (ch' c') (hk' c') (sub' c') hcy μ hμ
    | s r =>
      have hcr : ch' c' = chR r := hcy
      obtain rfl : c' = πR r := hinj' _ _ (hcr.trans (hπR r).symm)
      obtain rfl := NP.unique hμ hμR hI_BR
      exact Rgn.Eqv.of_eq (hW_R r).symm
  -- the derivation over `D` is the right side of (H2)
  have hR : Rgn.Eqv ((Der.dom a Ca ch hk hpar hinj hsurj ρ hρ κ hκ sub).rr G σ lam)
      (lvl (G.blk (a.map Subtype.val)) (Ren.appLift _ (ρ.comp σ)) (Cc ++ (b.1.1 :: Rr))
        (((κ'.comp μR).comp (Ren.appR Cc)).comp (Ren.assocInv Cc))
        (Rgn.catBlocks
          (Rgn.consBlocks (lvl (G.blk (some b.1)) (Ren.appLift (ent (some b.1)) ρb) M κb W_M)
            fun _ r => (W_R r).lren (Ren.appR Cc))
          W_C)) := by
    refine Der.rr_eqv_lvl G a Ca ch hk hpar hinj hsurj ρ hρ κ hκ sub σ lam hσ hlam hg.1
      (catCh chC (consCh b.1.2 chR)) hECBR hI_X1 _ hρa _
      (NP.comp (NP.comp hκa (NP_appR chC _)) (NP_assocInv chC (consCh b.1.2 chR) νK₀)) _ ?_
    intro A c x₀ hcx μ hμ
    rcases Var.app_cases Cc x₀ with ⟨cc, rfl⟩ | ⟨y, rfl⟩
    · rw [catCh_appL] at hcx
      refine Rgn.Eqv.trans (Rgn.Eqv.of_eq ?_) (Rgn.Eqv.of_eq (Rgn.catBlocks_appL _ _ cc).symm)
      obtain rfl : c = πC cc := hinj _ _ (hcx.trans (hπC cc).symm)
      obtain rfl := NP.unique hμ (NP.comp hμC (NP_assocInv chC (consCh b.1.2 chR) νK₀)) hI_X1
      rw [hW_C cc]
      exact (Der.rr_lren G _ _ _ _).symm
    · rw [catCh_appR] at hcx
      refine Rgn.Eqv.trans ?_ (Rgn.Eqv.of_eq (Rgn.catBlocks_appR _ _ y).symm)
      cases y with
      | z =>
        have hcb' : ch c = b.1.2 := hcx
        obtain rfl : c = cb := hinj _ _ (hcb'.trans hcb.symm)
        exact hP1 μ hμ
      | s r =>
        have hcr : ch c = chR r := hcx
        have hcR : (⟨⟨A, ch c⟩, hk c⟩ : P.KLab keep) ∈ {x | D' x = a ∧ x ≠ b} :=
          hER.mem_of_eq r _ hcr
        have hrR : (⟨⟨A, ch' (πR r)⟩, hk' (πR r)⟩ : P.KLab keep) ∈ {x | D' x = a ∧ x ≠ b} :=
          hER.mem_of_eq r _ (hπR r)
        have hQ := hs.proof_child_a hroot (hpar c) hcR.2
        have hrel : Rel₁ G (sub c) (sub' (πR r)) :=
          Rel₁.of_rel (hcr.trans (hπR r).symm) _ _
            fun d'' => proof_relAt_sink_sub hs hroot' hQ.1 hQ.2 _ d''
        have hgood : Good D' (some ⟨⟨A, ch' (πR r)⟩, hk' (πR r)⟩)
            (P.scopeName (a.map Subtype.val) ν₀)
            (P.labName (Cc ++ (b.1.1 :: Rr)) (catCh chC (consCh b.1.2 chR)) νK₀) := by
          refine Good.child hroot' hg (hpar' (πR r)) hI_X1 fun c'' hc'' => ?_
          rw [hECBR.names_labName]
          rintro (h | ⟨y, hy, hyc⟩)
          · refine hg.2.2.2 c'' (Anc.trans_sanc (.step ?_) hc'') h
            rw [hpar' (πR r)]
            exact .refl _
          · obtain rfl : y = c'' := (P.flowOn keep).lab_inj hyc
            exact hs.proof_not_sanc_sibling hroot' (hpar' (πR r)) hrR.2 hy hc''
        refine (hrel _ _ _ _ _ _ hσ₁ hσ₁' hμ
          (NP.comp (NP.comp hμR (NP_appR chC _)) (NP_assocInv chC (consCh b.1.2 chR) νK₀))
          hgood).trans (Rgn.Eqv.of_eq ?_)
        show _ = ((W_R r).lren (Ren.appR Cc)).lren (Ren.assocInv Cc)
        rw [hW_R r]
        exact ((congrArg (fun q => Rgn.lren q (Ren.assocInv Cc)) (Der.rr_lren G _ _ _ _)).trans
          (Der.rr_lren G _ _ _ _)).symm
  exact hR.trans ((lvl_hoist (G.blk _) _ _ (G.blk _) _ κb W_R W_C W_M).symm.trans hL.symm)

theorem proof_relAt_sink_root (hs : (P.flowOn keep).IsSink D D' a b Cs) (hroot : Rooted D)
    (hroot' : Rooted D') : RelAt G D D' none := by
  by_cases ha : a = none
  · subst ha
    exact proof_relAt_sink hs hroot hroot'
  · refine RelAt.of_agree hroot' {n | ¬ Anc D a n} {a} (fun n hn x => ?_) (fun n hn x hx => ?_)
      (fun n hn => ?_) none fun h => ha h.eq_main
    · have hn' : ¬ Anc D a n := hn
      by_cases hx : x ∈ Cs
      · rw [hs.new_mem x hx, hs.par_mem x hx]
        refine ⟨fun e => absurd (e ▸ .refl _) hn', fun e => absurd ?_ hn'⟩
        rw [← e]
        exact .step (by rw [hs.par_b]; exact .refl _)
      · rw [hs.new_not_mem x hx]
    · have hn' : ¬ Anc D a n := hn
      have hDx : D x = n := by
        by_cases hxC : x ∈ Cs
        · rw [hs.new_mem x hxC] at hx
          refine absurd ?_ hn'
          rw [← hx]
          exact .step (by rw [hs.par_b]; exact .refl _)
        · rwa [hs.new_not_mem x hxC] at hx
      by_cases hax : Anc D a (some x)
      · rcases hax.eq_or_sanc with e | s
        · exact .inr e.symm
        · have s' : Anc D a (D x) := s
          rw [hDx] at s'
          exact absurd s' hn'
      · exact .inl hax
    · obtain rfl : n = a := hn
      exact proof_relAt_sink hs hroot hroot'

theorem Der.proof_reg_eqv_of_sink (h : (P.flowOn keep).Sink D D') (hroot : Rooted D)
    (hroot' : Rooted D') (d : P.Der keep D Γ P.inpName L P.exitName none)
    (d' : P.Der keep D' Γ P.inpName L P.exitName none) : Rgn.Eqv (d.reg G) (d'.reg G) := by
  obtain ⟨a, b, Cs, hs⟩ := h
  have h := proof_relAt_sink_root (G := G) hs hroot hroot' d d' P.inpName P.exitName (Ren.id _)
    (Ren.id _) (Ren.id _) (Ren.id _) (NP.id _) (NP.id _) (NP.id _) (NP.id _) (Good.root D')
  rwa [Der.rr_id, Der.rr_id] at h

end Iface

end SSA.Ord
