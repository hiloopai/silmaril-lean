module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBack.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackPub.lean
   Revision 2a3fbcd13e38ad185ed8acbcb285670799c42afa. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] in
theorem proof_bdPerm_apply_of {pre : List (𝔸 × 𝔸)} {a : 𝔸}
    (h1 : ∀ b ∈ pre, b.1 ≠ a) (h2 : ∀ b ∈ pre, b.2 ≠ a) : bdPerm pre a = a := by
  induction pre with
  | nil => rfl
  | cons b L ih =>
    have e : bdPerm (b :: L) = FinPerm.swap b.1 b.2 * bdPerm L := by
      simp [bdPerm]
    rw [e, FinPerm.mul_apply,
      ih (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) (fun c hc => h2 c (List.mem_cons_of_mem _ hc))]
    exact FinPerm.swap_apply_of_ne_of_ne (h1 b (by simp)).symm (h2 b (by simp)).symm

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem Proph.proof_fix {Q : Type u} {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} (hP : Proph pre x)
    {a : 𝔸} (hs : a ∈ x.seen) (hw : a ∉ x.wait) : bdPerm pre a = a :=
  proof_bdPerm_apply_of (fun b hb e => hw (e ▸ hP.wait b hb)) (fun b hb e => hP.seen b hb (e ▸ hs))

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem Proph.proof_fix_smul {Q : Type u} {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q}
    (hP : Proph pre x) {X : Type*} [MulAction (FinPerm 𝔸) X] {s : Finset 𝔸} {y : X}
    (hy : Supports (↑s : Set 𝔸) y) (hs : s ⊆ x.seen) (hd : Disjoint s x.wait) :
    bdPerm pre • y = y :=
  hy _ fun _ ha => hP.proof_fix (hs ha) (Finset.disjoint_left.1 hd ha)

theorem proof_supp_fst_subset_part {p : Part 𝔸 W Fml} {s : Finset 𝔸}
    (h : Supports (↑s : Set 𝔸) p) : supp p.1 ⊆ s :=
  supp_subset fun π hπ => congrArg Prod.fst (h π hπ)

theorem LzBack.proof_heap_inl (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {gL : Part 𝔸 W Fml} (hI : BackInv sem own G gh D σ x gL)
    (hP : Proph pre x) (h z : W)
    (hj : Join h x.shown.1 z) : ∃ z', Join h (bdPerm pre • x.prod.1) z' := by
  have e : x.shown.1 = x.prod.1 := rfl
  rw [e] at hj
  refine hV h x.prod.1 z (bdPerm pre) hj fun a ha => hP.proof_fix ?_ ?_
  · exact proof_supp_fst_subset_part hI.seenProd (hown _ ha)
  · exact Finset.disjoint_left.1 hI.noOwn ha

theorem LzBack.proof_mono_D {gh : BkGh 𝔸} {D D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {g : Part 𝔸 W Fml}
    {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} (hB : LzBack M sem E fz own G bs gh D σ g x D' σ' x')
    (hD : D ⊆ D₁) : LzBack M sem E fz own G bs gh D₁ σ g x D' σ' x' := by
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, hHeap, hD', hFits⟩ := hB
  refine ⟨pre, hbs, hP, hPool, hTbl, ?_, ?_, hHeap, hD'.trans (Finset.union_subset_union hD le_rfl),
    hFits⟩
  · exact { hLib with free := ⟨hLib.free.1, hLib.free.2.1,
      (Finset.sdiff_subset_sdiff le_rfl hD).trans hLib.free.2.2⟩ }
  · exact { hInv with seenD := hInv.seenD.trans hD, pcD := hInv.pcD.trans hD }

theorem proof_back_move_inr (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z}
    {xg : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) × Part 𝔸 W Fml} {acc : Bool}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ xg.2 xg.1 D' σ' x')
    (hm : (sys M sem (Env.lazyOf M sem E G Rs)).move (D, σ, Sum.inr xg) acc v) :
    acc = false ∧ LzBack M sem E fz own G bs gh v.1 v.2.1
      ((Env.lazyOf M sem E G Rs).part v.2.2) (lzOf v.2.2) D' σ' x' := by
  cases hm with
  | @mk _ _ σ₁ _ q' B N l z hfit hmv hmove hfits hdisj =>
    rcases q' with x₁ | x₁
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmv
      cases hmove
      refine ⟨rfl, ?_⟩
      have hB' := LzBack.proof_mono_D hB (Finset.subset_union_left.trans Finset.subset_union_left :
        D ⊆ D ∪ ∅ ∪ supp z.1)
      obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, -, hD', hFits⟩ := hB'
      exact ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv,
        fun h z hj => LzBack.proof_heap_inl hV hown hInv hP h z hj, hD', hFits⟩
    · exact hmv.elim

theorem proof_tkn_subset_of_join {a b c : Part 𝔸 W Fml} (h : Join a b c) : tkn a ⊆ tkn c := by
  obtain ⟨-, h1, h2, h3⟩ := part_join_iff.1 h
  unfold tkn
  rw [FMap.join_dom h1, FMap.join_dom h2, FMap.join_dom h3]
  intro n hn
  simp only [Finset.mem_union] at hn ⊢
  tauto

theorem proof_lib_part_supports {Q : Type u} [MulAction (FinPerm 𝔸) Q] {s : Finset 𝔸}
    {o : LibSt 𝔸 S W Fml Y Q} (h : Supports (↑s : Set 𝔸) o) :
    Supports (↑s : Set 𝔸) (stripTok o.priv o.prod) := fun π hπ => by
  obtain ⟨-, hg, -, -, hP⟩ := SSA.SC.Pool.LibSt.supports_iff.1 h
  rw [stripTok_smul, FinPerm.map_eq_of_fixes fun a ha => hπ a (hP ha), hg π hπ]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem Cfg.proof_join_of_lkDel {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml} {ℓ : 𝔸}
    {e : Fml × LockE (Part 𝔸 W Fml)} (hz : BigJoin (σ.part g) σ.slots z) (hl : σ.lk.val ℓ = some e)
    (hz' : BigJoin ((σ.withTbl (σ.toTbl.lkDel ℓ)).part g) (σ.withTbl (σ.toTbl.lkDel ℓ)).slots z') :
    Join z' e.2.part z := by
  obtain ⟨r', hr', hj⟩ := hz.take (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl))
  rw [Cfg.slots_lkDel, Cfg.part_lkDel] at hz'
  have h1 := hz'.congr (f' := σ.part g)
    (fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _)
  rw [Cfg.part_lock_of hl] at hj
  rw [h1.func hr']
  exact join_comm hj

theorem LzBack.proof_intro_inl (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q} {pre : List (𝔸 × 𝔸)}
    (hbs : bs = pre ++ x.bound) (hP : Proph pre x) (hPool : BackPool (bdPerm pre) σ x σ')
    (hTbl : BackTbl (bdPerm pre) gh.Pc σ x σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ x.env (E.part x.env.env) x')
    (hInv : BackInv sem own G gh D σ x ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x.env))
    (hD' : D' ⊆ D ∪ (bs.map Prod.snd).toFinset)
    (hFits : Fits sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x')) :
    LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x' :=
  ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, fun h z hj => LzBack.proof_heap_inl hV hown hInv hP h z hj, hD',
    hFits⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem FMap.proof_eq_empty_of_dom {β : Type*} {m : FMap 𝔸 β} (h : m.dom = ∅) : m = FMap.empty :=
  FMap.ext_val (funext fun a => FMap.val_eq_none (by rw [h]; exact Finset.notMem_empty a))

theorem FMap.proof_join_without {β : Type*} [NomCell 𝔸 β] {m₁ m₂ m : FMap 𝔸 β} (h : Join m₁ m₂ m)
    (P : Finset 𝔸) : Join (m₁.without P) (m₂.without P) (m.without P) :=
  FMap.join_iff.2 fun b => by
    by_cases hb : b ∈ P
    · simp only [FMap.without, hb, ite_true]
      exact OJoin.none_left _
    · simp only [FMap.without, hb, ite_false]
      exact FMap.join_iff.1 h b

theorem FMap.proof_cells_cancel {A A' pc : FMap 𝔸 (LCell Fml)} {H : Finset 𝔸} (hj : Join A' pc A)
    (he : A.mapOn H (fun c => c.setHeld true) = A'.mapOn H (fun c => c.setHeld true)) :
    pc = FMap.empty := by
  refine FMap.ext_val (funext fun b => ?_)
  show pc.val b = none
  have hj' := FMap.join_iff.1 hj b
  have hv := congrFun (congrArg FMap.val he) b
  simp only [FMap.mapOn] at hv
  cases hc : pc.val b with
  | none => rfl
  | some c =>
    exfalso
    rw [hc] at hj'
    cases hA' : A'.val b with
    | none =>
      rw [hA'] at hj' hv
      have hA : A.val b = some c := OJoin.none_left_iff.1 hj'
      rw [hA] at hv
      split_ifs at hv
      simp at hv
    | some d =>
      rw [hA'] at hj' hv
      obtain ⟨e, ⟨-, -, hq, -, -⟩, hA⟩ := OJoin.some_some_iff.1 hj'
      rw [hA] at hv
      have heq : e.q = d.q := by
        have h' := congrArg (Option.map LCell.q) hv
        split_ifs at h' <;> simpa [LCell.setHeld] using h'
      have := c.pos
      linarith

theorem proof_part_emp_of_gone {g₁ g₁' X p : Part 𝔸 W Fml} {P H : Finset 𝔸} {a : 𝔸} {Q Q' : Fml}
    (hX : Join g₁' (runTok W a Q) X) (hp : Join X p g₁) (hsp : stripTok P p = p) (haP : a ∉ P)
    (hsh : Join (markHeld H (stripTok P g₁')) (runTok W a Q') (markHeld H (stripTok P g₁))) :
    p = emp := by
  obtain ⟨hX1, hX2, hX3, hX4⟩ := part_join_iff.1 hX
  obtain ⟨hp1, hp2, hp3, hp4⟩ := part_join_iff.1 hp
  obtain ⟨hs1, hs2, hs3, hs4⟩ := part_join_iff.1 hsh
  have hsp2 : p.2.1.without P = p.2.1 := congrArg (fun q : Part 𝔸 W Fml => q.2.1) hsp
  have hsp3 : p.2.2.1.without P = p.2.2.1 := congrArg (fun q : Part 𝔸 W Fml => q.2.2.1) hsp
  have hsp4 : p.2.2.2.without P = p.2.2.2 := congrArg (fun q : Part 𝔸 W Fml => q.2.2.2) hsp
  -- the state of the model
  have e1 : (runTok W a Q).1 = emp := rfl
  have e1' : (runTok W a Q').1 = emp := rfl
  rw [e1] at hX1
  rw [e1'] at hs1
  have hX1' : X.1 = g₁'.1 := join_func hX1 (join_emp _)
  have hs1' : g₁.1 = g₁'.1 := join_func hs1 (join_emp _)
  rw [hX1', hs1'] at hp1
  have h1 : p.1 = emp := join_cancel (join_comm hp1) (join_comm (join_emp _))
  -- the handles
  have e2 : (runTok W a Q).2.1 = emp := rfl
  have e2' : (runTok W a Q').2.1 = emp := rfl
  rw [e2] at hX2
  rw [e2'] at hs2
  have hX2' : X.2.1 = g₁'.2.1 := join_func hX2 (join_emp _)
  have hs2' : g₁.2.1.without P = g₁'.2.1.without P :=
    join_func (hs2 : Join (g₁'.2.1.without P) emp (g₁.2.1.without P)) (join_emp _)
  have hp2' := FMap.proof_join_without hp2 P
  rw [hX2', hs2', hsp2] at hp2'
  have h2 : p.2.1 = emp := join_cancel (join_comm hp2') (join_comm (join_emp _))
  -- the cells
  have e3 : (runTok W a Q).2.2.1 = emp := rfl
  have e3' : (runTok W a Q').2.2.1 = emp := rfl
  rw [e3] at hX3
  rw [e3'] at hs3
  have hX3' : X.2.2.1 = g₁'.2.2.1 := join_func hX3 (join_emp _)
  have hs3' : (g₁.2.2.1.without P).mapOn H (fun c => c.setHeld true) =
      (g₁'.2.2.1.without P).mapOn H (fun c => c.setHeld true) :=
    join_func (hs3 : Join ((g₁'.2.2.1.without P).mapOn H (fun c => c.setHeld true)) emp
      ((g₁.2.2.1.without P).mapOn H (fun c => c.setHeld true))) (join_emp _)
  have hp3' := FMap.proof_join_without hp3 P
  rw [hX3', hsp3] at hp3'
  have h3 : p.2.2.1 = emp := FMap.proof_cells_cancel hp3' hs3'
  -- the run tokens
  have hs4' : Join (g₁'.2.2.2.without P) (FMap.single a ⟨Q'⟩) (g₁.2.2.2.without P) := hs4
  have hX4' := FMap.proof_join_without hX4 P
  have hp4' := FMap.proof_join_without hp4 P
  rw [hsp4] at hp4'
  have esg : (runTok W a Q).2.2.2.without P = FMap.single a ⟨Q⟩ := by
    refine FMap.ext_val (funext fun b => ?_)
    show (if b ∈ P then none else (FMap.single a (⟨Q⟩ : Excl Fml)).val b) = _
    by_cases hb : b = a
    · subst hb
      rw [ite_eq_right haP]
    · rw [FMap.val_single_of_ne hb]
      split_ifs <;> rfl
  rw [esg] at hX4'
  obtain ⟨bc, hbc1, hbc2⟩ := join_assoc hX4' hp4'
  have hsq : bc = FMap.single a ⟨Q'⟩ := join_cancel (join_comm hbc2) (join_comm hs4')
  rw [hsq] at hbc1
  have hd := FMap.join_dom hbc1
  have hdis := FMap.join_excl_disjoint hbc1
  simp only [FMap.dom_single] at hd hdis
  have h4 : p.2.2.2 = emp := by
    refine FMap.proof_eq_empty_of_dom ?_
    refine Finset.eq_empty_of_forall_notMem fun b hb => ?_
    have hb' : b ∈ ({a} : Finset 𝔸) := by rw [hd]; exact Finset.mem_union_right _ hb
    exact Finset.disjoint_left.1 hdis hb' hb
  obtain ⟨p1, p2, p3, p4⟩ := p
  simp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  rfl

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem Cfg.proof_join_of_thDel_setRest {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z z' r₁ t : Part 𝔸 W Fml}
    {a : 𝔸} {e : Fml × ThrE (Part 𝔸 W Fml)} (hz : BigJoin (σ.part g) σ.slots z)
    (ha : σ.th.val a = some e) (hr : Join r₁ t σ.rest)
    (hz' : BigJoin (((σ.withTbl (σ.toTbl.thDel a)).setRest r₁).part g)
      ((σ.withTbl (σ.toTbl.thDel a)).setRest r₁).slots z') :
    ∃ X, Join z' t X ∧ Join X e.2.part z := by
  obtain ⟨X, hX, hj⟩ := hz.take (Cfg.ent_mem_slots.2 (FMap.mem_dom_of_eq_some ha))
  rw [Cfg.part_ent_of ha] at hj
  rw [Cfg.slots_setRest, Cfg.slots_thDel, Cfg.part_setRest, Cfg.part_thDel] at hz'
  have hrest : Slot.rest ∈ σ.slots.erase (.ent a) :=
    Finset.mem_erase.2 ⟨(by intro h; cases h), Cfg.rest_mem_slots⟩
  obtain ⟨Y, hY, hjY⟩ := hX.take hrest
  obtain ⟨Y', hY', hjY'⟩ := hz'.take hrest
  have hY'' := hY'.congr (f' := σ.part g) fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))]
  have hYY := hY''.func hY
  rw [Function.update_self, hYY] at hjY'
  have hjY0 : Join σ.rest Y X := hjY
  obtain ⟨bc, hbc1, hbc2⟩ := join_assoc (join_comm hr) hjY0
  obtain rfl : bc = z' := join_func hbc1 hjY'
  exact ⟨X, join_comm hbc2, join_comm hj⟩

theorem proof_back_pub_rel (_hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁)
    (hrel : ∃ ℓ r, l = .node (.release ℓ r)) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' := by
  match x, x₁, hp with
  | _, _, @LzPub.rel _ _ _ _ _ _ _ _ _ _ _ _ _ σ₂ g₁ g₁' k q ℓ R r V P sn bd hlk hℓ hprod =>
    obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, -, hD', hFits⟩ := hB
    obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
    obtain rfl : pre₁ = pre := List.append_cancel_right (hbs₁.symm.trans hbs)
    have hσ₂ : Supports (↑sn : Set 𝔸) σ₂ := hInv.seenPool
    obtain ⟨hℓs, hRs, hfr⟩ := Tbl.supports_lk (Cfg.supports_tbl hσ₂) hlk
    have hrs : supp r ⊆ sn := LockE.supp_of_free hfr
    have hnames : (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Z).names ⊆ sn :=
      Finset.union_subset (Finset.singleton_subset_iff.2 hℓs) hrs
    rw [Finset.union_eq_left.2 hnames] at hP₁ ⊢
    cases hmv with
    | node hact hnew =>
    cases hact with
    | node _ htact =>
    cases htact with
    | release _ cl _ hheld hj0 hlkσ hpR hj1 hj2 =>
    have hℓV : ℓ ∉ V := Finset.disjoint_left.1 hconf (by simp [MvLbl.names, Lbl.names])
    have hρℓ : bdPerm pre₁ ℓ = ℓ := hP.proof_fix hℓs hℓV
    have hρr : bdPerm pre₁ • r = r := hP.proof_fix_smul (supp_supports r) hrs
      (Finset.disjoint_left.2 fun a ha => Finset.disjoint_left.1 hconf
        (by simp [MvLbl.names, Lbl.names, ha]))
    have hℓdom : ℓ ∈ σ₂.lk.dom := FMap.mem_dom_of_eq_some hlk
    obtain ⟨R', e', hR'1, hR'2⟩ := hInv.cpLk ℓ hℓdom hℓ
    rw [hlk] at hR'1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hR'1)
    have hcl : cl.fml = R := (Prod.mk.inj (Option.some.inj (hlkσ.symm.trans hR'2))).1
    obtain ⟨sc, hsc, hscd⟩ := hInv.conf
    have hRsc : supp R ⊆ sc := (Tbl.supports_lk (Cfg.supports_tbl hsc) hR'2).2.1
    have hρR : bdPerm pre₁ • R = R := hP.proof_fix_smul (supp_supports R) hRs
      (Finset.disjoint_left.2 fun a ha => fun hv =>
        Finset.disjoint_left.1 hscd (hRsc ha) (Finset.mem_union_left _ hv))
    have hℓPc : ℓ ∉ gh.Pc := fun h => Finset.disjoint_left.1 hInv.pcApart h
      (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hℓdom)))))
    have e1 : (bdPerm pre₁ • (σ₂.withTbl (σ₂.toTbl.lkDel ℓ))).lk = (bdPerm pre₁ • σ₂).lk.erase ℓ := by
      show bdPerm pre₁ • σ₂.lk.erase ℓ = _
      rw [FMap.smul_erase, hρℓ]
      rfl
    have hJ : Join g₁' r g₁ := Cfg.proof_join_of_lkDel hInv.prodOk hlk hprod
    have hDD : D ⊆ D ∪ ∅ ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
    have hσ₂' : Supports (↑sn : Set 𝔸) (σ₂.withTbl (σ₂.toTbl.lkDel ℓ)) :=
      Cfg.supports_withTbl hσ₂ (Tbl.supports_lkDel (Cfg.supports_tbl hσ₂) hℓs)
    refine LzBack.proof_intro_inl hV hown hbs hP₁
      ⟨hPool.pool, hPool.tok, hPool.out, hPool.rest⟩ ⟨fun ℓ' => ?_, hTbl.th⟩
      { hLib with lk := fun ℓ' => ?_,
                  free := ⟨hLib.free.1, hLib.free.2.1,
                    (Finset.sdiff_subset_sdiff le_rfl hDD).trans hLib.free.2.2⟩ }
      { hInv with
        prodOk := hprod
        seenD := hInv.seenD.trans hDD
        seenPool := hσ₂'
        seenProd := Cfg.supports_prod hσ₂' (proof_lib_part_supports hInv.seenEnv) hprod
        conf := ?_
        noOwn := ?_
        cpLk := ?_
        deadLk := ?_
        privApart := ?_
        pcIn := ?_
        pcD := hInv.pcD.trans hDD
        pcApart := ?_
        tsLkIn := ?_
        tsLkOut := ?_
        tsEnv := ?_ }
      (hD'.trans (Finset.union_subset_union hDD subset_rfl)) hFits
    · -- the table of the target, at a lock
      have h0 := hTbl.lk ℓ'
      rw [e1]
      by_cases hl : ℓ' = ℓ
      · subst hl
        have hin : ℓ' ∈ (bdPerm pre₁ • σ₂).lk.dom := by
          rw [← hρℓ]
          exact FMap.mem_smul_dom.2 hℓdom
        have hv : (bdPerm pre₁ • σ₂).lk.val ℓ' = some (R, .free r) := by
          have := FMap.smul_val_of_some (bdPerm pre₁) hlk
          rw [hρℓ, Prod.smul_mk, LockE.smul_free, hρR, hρr] at this
          exact this
        rw [ite_eq_left hin, hv] at h0
        have hpk : ℓ' ∉ k.2.2.1.dom := fun h => (hInv.deadLk ℓ' h).1 hℓdom
        rw [ite_eq_right (by simp), ite_eq_right (by simp [hℓPc, hpk])]
        show _ = (σ.lk.insert ℓ' (cl.fml, LockE.free r)).val ℓ'
        rw [FMap.val_insert_self, hcl]
        exact h0
      · simp only [FMap.dom_erase, Finset.mem_erase, ne_eq, hl, not_false_eq_true, true_and,
          FMap.val_erase_of_ne _ hl]
        show _ = if _ then _ else if _ then _ else (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ'
        rw [FMap.val_insert_of_ne _ hl]
        exact h0
    · -- the liberal environment of the target, at a lock
      rw [hLib.lk ℓ']
      split_ifs with h
      · show σ.lk.val ℓ' = (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ'
        have hne : ℓ' ≠ ℓ := fun e => hℓPc (by rw [← e]; exact h)
        rw [FMap.val_insert_of_ne _ hne]
      · rfl
    · -- conf
      have hsc' : Supports (↑(sc ∪ sn) : Set 𝔸) σ := hsc.mono (by simp)
      refine ⟨sc ∪ (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Z).names, ?_, ?_⟩
      · have hs₁ : Supports (↑(sc ∪ (MvLbl.node (Lbl.release ℓ r) : MvLbl 𝔸 W Fml Z).names) :
            Set 𝔸) σ := hsc.mono (by simp)
        refine Cfg.supports_withTbl hs₁ (Tbl.supports_lkIns (Cfg.supports_tbl hs₁)
          (by simp [MvLbl.names, Lbl.names]) (supports_pair ?_ (LockE.supports_free ?_)))
        · rw [hcl]
          exact supports_iff_supp.2 (hRsc.trans Finset.subset_union_left)
        · exact fun a ha => Finset.mem_union_right _ (by simp [MvLbl.names, Lbl.names, ha])
      · exact Finset.disjoint_union_left.2 ⟨hscd, Finset.disjoint_union_right.2 ⟨hconf, hhid⟩⟩
    · -- noOwn
      exact Finset.disjoint_of_subset_left (hownJ _ _ _ (part_join_iff.1 hJ).1) hInv.noOwn
    · -- cpLk
      intro ℓ' hℓ' hP'
      have hne : ℓ' ≠ ℓ := Finset.ne_of_mem_erase hℓ'
      obtain ⟨R₁, e₁, h1, h2⟩ := hInv.cpLk ℓ' (Finset.mem_of_mem_erase hℓ') hP'
      refine ⟨R₁, e₁, ?_, ?_⟩
      · show (σ₂.lk.erase ℓ).val ℓ' = _
        rw [FMap.val_erase_of_ne _ hne]
        exact h1
      · show (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = _
        rw [FMap.val_insert_of_ne _ hne]
        exact h2
    · -- deadLk
      intro ℓ' h
      obtain ⟨h1, R₁, h2⟩ := hInv.deadLk ℓ' h
      have hne : ℓ' ≠ ℓ := fun e => h1 (e ▸ hℓdom)
      refine ⟨fun hm => h1 (Finset.mem_of_mem_erase hm), R₁, ?_⟩
      show (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = _
      rw [FMap.val_insert_of_ne _ hne]
      exact h2
    · -- privApart
      refine Finset.disjoint_left.2 fun a ha hm => ?_
      have hne : a ≠ ℓ := fun e => hℓ (e ▸ ha)
      have hm' : a ∈ σ.lk.dom ∪ σ.th.dom := by
        simp only [Finset.mem_union] at hm ⊢
        rcases hm with hm | hm
        · left
          have : a ∈ (σ.lk.insert ℓ (cl.fml, LockE.free r)).dom := hm
          rw [FMap.dom_insert, Finset.mem_insert] at this
          exact this.resolve_left hne
        · exact Or.inr hm
      exact Finset.disjoint_left.1 hInv.privApart ha hm'
    · -- pcIn
      refine hInv.pcIn.trans (Finset.union_subset_union ?_ subset_rfl)
      intro a ha
      show a ∈ (σ.lk.insert ℓ (cl.fml, LockE.free r)).dom
      rw [FMap.dom_insert]
      exact Finset.mem_insert_of_mem ha
    · -- pcApart
      refine Finset.disjoint_of_subset_right ?_ hInv.pcApart
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_of_mem_erase ha)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
      · exact Or.inl (Or.inl (Or.inr ha))
      · exact Or.inl (Or.inr ha)
      · exact Or.inr ha
    · -- tsLkIn
      intro ℓ' hℓ' R₁ e₁ h
      have hne : ℓ' ≠ ℓ := fun e => hℓPc (e ▸ hℓ')
      have h' : (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = _ := h
      rw [FMap.val_insert_of_ne _ hne] at h'
      exact hInv.tsLkIn ℓ' hℓ' R₁ e₁ h'
    · -- tsLkOut
      intro ℓ' hℓ' R₁ e₁ h
      have h' : (σ.lk.insert ℓ (cl.fml, LockE.free r)).val ℓ' = _ := h
      by_cases hne : ℓ' = ℓ
      · subst hne
        rw [FMap.val_insert_self] at h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
        obtain ⟨-, hsem⟩ := hInv.tsLkOut ℓ' hℓ' _ _ hlkσ
        exact ⟨hsem r hpR, hsem⟩
      · rw [FMap.val_insert_of_ne _ hne] at h'
        exact hInv.tsLkOut ℓ' hℓ' R₁ e₁ h'
    · -- tsEnv
      exact Finset.disjoint_of_subset_left (proof_tkn_subset_of_join hJ) hInv.tsEnv
  | _, _, LzPub.stop .. =>
    obtain ⟨_, _, h⟩ := hrel
    cases h

theorem proof_back_pub_stop (hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁)
    (hstop : ∃ a p, l = .node (.stop a p)) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' := by
  match x, x₁, hp with
  | _, _, LzPub.rel .. =>
    obtain ⟨_, _, h⟩ := hstop
    cases h
  | _, _, @LzPub.stop _ _ _ _ _ _ _ _ _ _ _ _ _ σ₂ g₁ g₁' k k₁ q a Q p r₁ V P sn bd hth ha hsp hj
      hjk hprod =>
    obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, hInv, -, hD', hFits⟩ := hB
    obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
    obtain rfl : pre₁ = pre := List.append_cancel_right (hbs₁.symm.trans hbs)
    have hσ₂ : Supports (↑sn : Set 𝔸) σ₂ := hInv.seenPool
    obtain ⟨has, hQs, hst⟩ := Tbl.supports_th (Cfg.supports_tbl hσ₂) hth
    have hps : supp p ⊆ sn := ThrE.supp_of_stopped hst
    have hnames : (MvLbl.node (Lbl.stop a p) : MvLbl 𝔸 W Fml Z).names ⊆ sn :=
      Finset.union_subset (Finset.singleton_subset_iff.2 has) hps
    rw [Finset.union_eq_left.2 hnames] at hP₁ ⊢
    have haV : a ∉ V := Finset.disjoint_left.1 hconf (by simp [MvLbl.names, Lbl.names])
    have hρa : bdPerm pre₁ a = a := hP.proof_fix has haV
    have hρp : bdPerm pre₁ • p = p := hP.proof_fix_smul (supp_supports p) hps
      (Finset.disjoint_left.2 fun b hb => Finset.disjoint_left.1 hconf
        (by simp [MvLbl.names, Lbl.names, hb]))
    have hadom : a ∈ σ₂.th.dom := FMap.mem_dom_of_eq_some hth
    obtain ⟨-, -, Q₀, p₀, h0, hσa⟩ := hInv.cpTh a hadom ha
    rw [hth] at h0
    obtain ⟨rfl, h0'⟩ := Prod.mk.inj (Option.some.inj h0)
    obtain rfl : p = p₀ := ThrE.stopped.inj h0'
    obtain ⟨sc, hsc, hscd⟩ := hInv.conf
    obtain ⟨X, hX1, hX2⟩ := Cfg.proof_join_of_thDel_setRest hInv.prodOk hth hj hprod
    have hX2' : Join X p g₁ := hX2
    have haPc : a ∉ gh.Pc := fun h => Finset.disjoint_left.1 hInv.pcApart h
      (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hadom)))))
    -- the tokens parked
    obtain ⟨hk1, hk2, hk3, -⟩ := part_join_iff.1 hjk
    have hkh : k.2.1.dom = k₁.2.1.dom := by
      rw [FMap.join_dom hk2]
      exact Finset.union_empty _
    have hkc : k.2.2.1.dom = k₁.2.2.1.dom := by
      rw [FMap.join_dom hk3]
      exact Finset.union_empty _
    have hkW : k₁.1 = emp := by
      have h1 : k.1 = k₁.1 := join_func hk1 (join_emp _)
      rw [← h1]
      exact hInv.parkHeap
    have haK : a ∉ k₁.2.1.dom := fun h => (hInv.deadTh a (hkh ▸ h)).1 hadom
    -- the rest slot of the target
    obtain ⟨r₀, ph, hr₀, hph, hρph⟩ := hPool.rest
    have hr₀' : Join r₀ k₁ r₁ := by
      obtain ⟨bc, hbc1, hbc2⟩ := join_assoc (join_comm hjk) (join_comm hr₀)
      have : bc = r₁ := join_cancel (join_comm hbc2) hj
      rw [this] at hbc1
      exact join_comm hbc1
    have hDD : D ⊆ D ∪ ∅ ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
    have hr₁s : Supports (↑sn : Set 𝔸) r₁ := by
      refine supports_iff_supp.2 ?_
      have := Cfg.supp_rest hσ₂
      rw [part_W1 hW _ _ _ hj] at this
      exact Finset.union_subset_left this
    have hσ₂' : Supports (↑sn : Set 𝔸) ((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁) :=
      Cfg.supports_setRest (Cfg.supports_withTbl hσ₂ (Tbl.supports_thDel (Cfg.supports_tbl hσ₂) has))
        hr₁s
    have e1 : (bdPerm pre₁ • ((σ₂.withTbl (σ₂.toTbl.thDel a)).setRest r₁)).th =
        (bdPerm pre₁ • σ₂).th.erase a := by
      show bdPerm pre₁ • σ₂.th.erase a = _
      rw [FMap.smul_erase, hρa]
      rfl
    cases hmv with
    | node hact hnew =>
    cases hact with
    | stop _ Q' _ hjr hσrun htact =>
      cases htact with
      | stop _ Q'' _ hrun hpq hjp =>
      have hrun' : σ.th.val a = some (Q'', ThrE.running) := hrun
      obtain rfl : Q = Q'' := by
        rcases hσa with h | h
        · rw [h] at hrun'
          cases hrun'
        · exact (Prod.mk.inj (Option.some.inj (hrun'.symm.trans h))).1.symm
      have hσadom : a ∈ σ.th.dom := FMap.mem_dom_of_eq_some hrun'
      have hQsc : supp Q ⊆ sc := (Tbl.supports_th (Cfg.supports_tbl hsc) hrun').2.1
      have hρQ : bdPerm pre₁ • Q = Q := hP.proof_fix_smul (supp_supports Q) hQs
        (Finset.disjoint_left.2 fun b hb hv =>
          Finset.disjoint_left.1 hscd (hQsc hb) (Finset.mem_union_left _ hv))
      have hset : ((σ₂.th.erase a).dom.filter fun b =>
            b ∉ P ∧ b ∉ (σ.th.insert a (Q, ThrE.stopped p)).dom) =
          σ₂.th.dom.filter fun b => b ∉ P ∧ b ∉ σ.th.dom := by
        ext b
        simp only [Finset.mem_filter, FMap.dom_erase, FMap.dom_insert, Finset.mem_erase,
          Finset.mem_insert, not_or]
        constructor
        · rintro ⟨⟨-, hb⟩, hbP, -, hbσ⟩
          exact ⟨hb, hbP, hbσ⟩
        · rintro ⟨hb, hbP, hbσ⟩
          have hba : b ≠ a := fun e => hbσ (e ▸ hσadom)
          exact ⟨⟨hba, hb⟩, hbP, hba, hbσ⟩
      have hph' : BigJoin (fun b => (((σ₂.th.erase a).val b).map fun e => e.2.part).getD emp)
          ((σ₂.th.erase a).dom.filter fun b =>
            b ∉ P ∧ b ∉ (σ.th.insert a (Q, ThrE.stopped p)).dom) ph := by
        rw [hset]
        refine hph.congr fun b hb => ?_
        have hba : b ≠ a := fun e => (Finset.mem_filter.1 hb).2.2 (e ▸ hσadom)
        simp only [FMap.val_erase_of_ne _ hba]
      refine LzBack.proof_intro_inl hV hown hbs hP₁
        ⟨hPool.pool, hPool.tok, hPool.out, ⟨r₀, ph, hr₀', hph', hρph⟩⟩
        ⟨fun ℓ => ?_, fun b => ?_⟩
        { hLib with th := fun b => ?_,
                    free := ⟨hLib.free.1, hLib.free.2.1,
                      (Finset.sdiff_subset_sdiff le_rfl hDD).trans hLib.free.2.2⟩ }
        { hInv with
          prodOk := hprod
          seenD := hInv.seenD.trans hDD
          seenPool := hσ₂'
          seenProd := Cfg.supports_prod hσ₂' (proof_lib_part_supports hInv.seenEnv) hprod
          conf := ?_
          noOwn := ?_
          parkHeap := hkW
          deadLk := ?_
          cpTh := ?_
          deadTh := ?_
          privApart := ?_
          pcIn := ?_
          pcD := hInv.pcD.trans hDD
          pcApart := ?_
          tsThIn := ?_
          tsThOut := ?_
          tsEnv := ?_ }
        (hD'.trans (Finset.union_subset_union hDD subset_rfl)) hFits
      · -- the table of the target, at a lock
        have h0 := hTbl.lk ℓ
        dsimp only at h0 ⊢
        rw [hkc] at h0
        exact h0
      · -- the table of the target, at a thread
        have h0 := hTbl.th b
        dsimp only at h0 ⊢
        rw [hkh] at h0
        rw [e1]
        show _ = if _ then (if b ∈ P ∨ b ∈ (σ.th.insert a (Q, ThrE.stopped p)).dom then _ else _)
          else if _ then _ else (σ.th.insert a (Q, ThrE.stopped p)).val b
        by_cases hb : b = a
        · subst hb
          have hin : b ∈ (bdPerm pre₁ • σ₂).th.dom := by
            rw [← hρa]
            exact FMap.mem_smul_dom.2 hadom
          have hv : (bdPerm pre₁ • σ₂).th.val b = some (Q, .stopped p) := by
            have := FMap.smul_val_of_some (bdPerm pre₁) hth
            rw [hρa, Prod.smul_mk, ThrE.smul_stopped, hρQ, hρp] at this
            exact this
          rw [ite_eq_left hin, ite_eq_left (Or.inr hσadom), hv] at h0
          rw [ite_eq_right (by simp), ite_eq_right (by simp [haPc, haK]), FMap.val_insert_self]
          exact h0
        · simp only [FMap.dom_erase, Finset.mem_erase, ne_eq, hb, not_false_eq_true, true_and,
            FMap.val_erase_of_ne _ hb, FMap.dom_insert, Finset.mem_insert, false_or,
            FMap.val_insert_of_ne _ hb]
          exact h0
      · -- the liberal environment of the target, at a thread
        rw [hLib.th b]
        split_ifs with h
        · have hba : b ≠ a := fun e => haPc (by rw [← e]; exact h)
          show σ.th.val b = (σ.th.insert a (Q, ThrE.stopped p)).val b
          rw [FMap.val_insert_of_ne _ hba]
        · rfl
      · -- conf
        refine ⟨sc ∪ (MvLbl.node (Lbl.stop a p) : MvLbl 𝔸 W Fml Z).names, ?_, ?_⟩
        · have hs₁ : Supports (↑(sc ∪ (MvLbl.node (Lbl.stop a p) : MvLbl 𝔸 W Fml Z).names) :
              Set 𝔸) σ := hsc.mono (by simp)
          refine Cfg.supports_withTbl hs₁ (Tbl.supports_thIns (Cfg.supports_tbl hs₁)
            (by simp [MvLbl.names, Lbl.names]) (supports_pair ?_ (ThrE.supports_stopped ?_)))
          · exact supports_iff_supp.2 (hQsc.trans Finset.subset_union_left)
          · exact fun b hb => Finset.mem_union_right _ (by simp [MvLbl.names, Lbl.names, hb])
        · exact Finset.disjoint_union_left.2 ⟨hscd, Finset.disjoint_union_right.2 ⟨hconf, hhid⟩⟩
      · -- noOwn
        exact Finset.disjoint_of_subset_left ((hownJ _ _ _ (part_join_iff.1 hX1).1).trans
          (hownJ _ _ _ (part_join_iff.1 hX2').1)) hInv.noOwn
      · -- deadLk
        intro ℓ h
        exact hInv.deadLk ℓ (by rw [hkc]; exact h)
      · -- cpTh
        intro b hb hbP
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        obtain ⟨h1, h2, Q₁, p₁, h3, h4⟩ := hInv.cpTh b (Finset.mem_of_mem_erase hb) hbP
        refine ⟨h1, h2, Q₁, p₁, ?_, ?_⟩
        · show (σ₂.th.erase a).val b = _
          rw [FMap.val_erase_of_ne _ hba]
          exact h3
        · show (σ.th.insert a (Q, ThrE.stopped p)).val b = none ∨
            (σ.th.insert a (Q, ThrE.stopped p)).val b = _
          rw [FMap.val_insert_of_ne _ hba]
          exact h4
      · -- deadTh
        intro b hb
        obtain ⟨h1, Q₁, h2⟩ := hInv.deadTh b (by rw [hkh]; exact hb)
        have hba : b ≠ a := fun e => h1 (e ▸ hadom)
        refine ⟨fun hm => h1 (Finset.mem_of_mem_erase hm), Q₁, ?_⟩
        show (σ.th.insert a (Q, ThrE.stopped p)).val b = _
        rw [FMap.val_insert_of_ne _ hba]
        exact h2
      · -- privApart
        refine Finset.disjoint_left.2 fun b hb hm => ?_
        have hba : b ≠ a := fun e => ha (e ▸ hb)
        have hm' : b ∈ σ.lk.dom ∪ σ.th.dom := by
          simp only [Finset.mem_union] at hm ⊢
          rcases hm with hm | hm
          · exact Or.inl hm
          · right
            have : b ∈ (σ.th.insert a (Q, ThrE.stopped p)).dom := hm
            rw [FMap.dom_insert, Finset.mem_insert] at this
            exact this.resolve_left hba
        exact Finset.disjoint_left.1 hInv.privApart hb hm'
      · -- pcIn
        refine hInv.pcIn.trans (Finset.union_subset_union subset_rfl ?_)
        intro b hb
        show b ∈ (σ.th.insert a (Q, ThrE.stopped p)).dom
        rw [FMap.dom_insert]
        exact Finset.mem_insert_of_mem hb
      · -- pcApart
        refine Finset.disjoint_of_subset_right ?_ hInv.pcApart
        intro b hb
        simp only [Finset.mem_union] at hb ⊢
        rcases hb with ((((hb | hb) | hb) | hb) | hb) | hb
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_of_mem_erase hb)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hb)))
        · exact Or.inl (Or.inl (Or.inr hb))
        · exact Or.inl (Or.inr hb)
        · exact Or.inr hb
      · -- tsThIn
        intro b hb Q₁ e₁ h
        have hba : b ≠ a := fun e => haPc (e ▸ hb)
        have h' : (σ.th.insert a (Q, ThrE.stopped p)).val b = _ := h
        rw [FMap.val_insert_of_ne _ hba] at h'
        exact hInv.tsThIn b hb Q₁ e₁ h'
      · -- tsThOut
        intro b hb Q₁ e₁ h
        have h' : (σ.th.insert a (Q, ThrE.stopped p)).val b = _ := h
        by_cases hba : b = a
        · subst hba
          rw [FMap.val_insert_self] at h'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
          obtain ⟨-, hn⟩ := hInv.tsThOut b hb _ _ hrun'
          exact ⟨Finset.disjoint_of_subset_left (proof_tkn_subset_of_join (join_comm hX2'))
            hInv.tsEnv, hn⟩
        · rw [FMap.val_insert_of_ne _ hba] at h'
          exact hInv.tsThOut b hb Q₁ e₁ h'
      · -- tsEnv
        exact Finset.disjoint_of_subset_left ((proof_tkn_subset_of_join hX1).trans
          (proof_tkn_subset_of_join hX2')) hInv.tsEnv
    | gone _ Q' _ hjg hnone hpq =>
      have hnone' : σ.th.val a = none := hnone
      have hσadom : a ∉ σ.th.dom := FMap.not_mem_dom_iff.2 hnone'
      have hpe : p = emp := proof_part_emp_of_gone hX1 hX2' hsp ha
        (hjg : Join (markHeld (σ₂.lk.dom \ P) (stripTok P g₁')) (runTok W a Q')
          (markHeld (σ₂.lk.dom \ P) (stripTok P g₁)))
      have hain : a ∈ σ₂.th.dom.filter fun b => b ∉ P ∧ b ∉ σ.th.dom :=
        Finset.mem_filter.2 ⟨hadom, ha, hσadom⟩
      obtain ⟨ph', hph', hjph⟩ := hph.take hain
      have hfa : (((σ₂.th.val a).map fun e => e.2.part).getD emp) = emp := by
        rw [hth]
        exact hpe
      simp only [hfa] at hjph
      have hphe : ph = ph' := join_func (join_comm hjph) (join_emp _)
      have hset : ((σ₂.th.erase a).dom.filter fun b => b ∉ P ∧ b ∉ σ.th.dom) =
          (σ₂.th.dom.filter fun b => b ∉ P ∧ b ∉ σ.th.dom).erase a := by
        ext b
        simp only [Finset.mem_filter, FMap.dom_erase, Finset.mem_erase]
        tauto
      have hph'' : BigJoin (fun b => (((σ₂.th.erase a).val b).map fun e => e.2.part).getD emp)
          ((σ₂.th.erase a).dom.filter fun b => b ∉ P ∧ b ∉ σ.th.dom) ph := by
        rw [hset, hphe]
        refine hph'.congr fun b hb => ?_
        simp only [FMap.val_erase_of_ne _ (Finset.ne_of_mem_erase hb)]
      refine LzBack.proof_intro_inl hV hown hbs hP₁
        ⟨hPool.pool, hPool.tok, hPool.out, ⟨r₀, ph, hr₀', hph'', hρph⟩⟩
        ⟨fun ℓ => ?_, fun b => ?_⟩
        { hLib with free := ⟨hLib.free.1, hLib.free.2.1,
                      (Finset.sdiff_subset_sdiff le_rfl hDD).trans hLib.free.2.2⟩ }
        { hInv with
          prodOk := hprod
          seenD := hInv.seenD.trans hDD
          seenPool := hσ₂'
          seenProd := Cfg.supports_prod hσ₂' (proof_lib_part_supports hInv.seenEnv) hprod
          noOwn := ?_
          parkHeap := hkW
          deadLk := ?_
          cpTh := ?_
          deadTh := ?_
          pcD := hInv.pcD.trans hDD
          pcApart := ?_
          tsEnv := ?_ }
        (hD'.trans (Finset.union_subset_union hDD subset_rfl)) hFits
      · -- the table of the target, at a lock
        have h0 := hTbl.lk ℓ
        dsimp only at h0 ⊢
        rw [hkc] at h0
        exact h0
      · -- the table of the target, at a thread
        have h0 := hTbl.th b
        dsimp only at h0 ⊢
        rw [hkh] at h0
        rw [e1]
        show _ = if _ then (if b ∈ P ∨ b ∈ σ.th.dom then _ else _)
          else if _ then _ else σ.th.val b
        by_cases hb : b = a
        · subst hb
          have hin : b ∈ (bdPerm pre₁ • σ₂).th.dom := by
            rw [← hρa]
            exact FMap.mem_smul_dom.2 hadom
          rw [ite_eq_left hin, ite_eq_right (by simp [ha, hσadom])] at h0
          rw [ite_eq_right (by simp), ite_eq_right (by simp [haPc, haK]), hnone']
          exact h0
        · simp only [FMap.dom_erase, Finset.mem_erase, ne_eq, hb, not_false_eq_true, true_and,
            FMap.val_erase_of_ne _ hb]
          exact h0
      · -- noOwn
        exact Finset.disjoint_of_subset_left ((hownJ _ _ _ (part_join_iff.1 hX1).1).trans
          (hownJ _ _ _ (part_join_iff.1 hX2').1)) hInv.noOwn
      · -- deadLk
        intro ℓ h
        exact hInv.deadLk ℓ (by rw [hkc]; exact h)
      · -- cpTh
        intro b hb hbP
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        obtain ⟨h1, h2, Q₁, p₁, h3, h4⟩ := hInv.cpTh b (Finset.mem_of_mem_erase hb) hbP
        refine ⟨h1, h2, Q₁, p₁, ?_, h4⟩
        show (σ₂.th.erase a).val b = _
        rw [FMap.val_erase_of_ne _ hba]
        exact h3
      · -- deadTh
        intro b hb
        obtain ⟨h1, Q₁, h2⟩ := hInv.deadTh b (by rw [hkh]; exact hb)
        exact ⟨fun hm => h1 (Finset.mem_of_mem_erase hm), Q₁, h2⟩
      · -- pcApart
        refine Finset.disjoint_of_subset_right ?_ hInv.pcApart
        intro b hb
        simp only [Finset.mem_union] at hb ⊢
        rcases hb with ((((hb | hb) | hb) | hb) | hb) | hb
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_of_mem_erase hb)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hb)))
        · exact Or.inl (Or.inl (Or.inr hb))
        · exact Or.inl (Or.inr hb)
        · exact Or.inr hb
      · -- tsEnv
        exact Finset.disjoint_of_subset_left ((proof_tkn_subset_of_join hX1).trans
          (proof_tkn_subset_of_join hX2')) hInv.tsEnv
    | node hpl _ => exact hpl.elim

theorem proof_back_pub (hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) (hpr : PrAt bs x₁) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' := by
  have hl : (∃ ℓ r, l = .node (.release ℓ r)) ∨ (∃ a p, l = .node (.stop a p)) := by
    match x, x₁, hp with
    | _, _, LzPub.rel .. => exact Or.inl ⟨_, _, rfl⟩
    | _, _, LzPub.stop .. => exact Or.inr ⟨_, _, rfl⟩
  rcases hl with hl | hl
  · exact proof_back_pub_rel hW hV hown hownJ hB hF hp hconf hhid hmv hpr hl
  · exact proof_back_pub_stop hW hV hown hownJ hB hF hp hconf hhid hmv hpr hl

end SSA.V2a3fbcd1.SC.Pool
