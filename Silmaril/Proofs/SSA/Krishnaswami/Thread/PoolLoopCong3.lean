module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

theorem proof_dagger_lift (c : X → Tree R (Y ⊕ X)) (x : X) :
    dagger (lift c) x = bind (dagger c x) fun y => ret (Sum.inl y) := by
  have e : lift c = fun x => bind (c x)
      (Sum.elim (fun y => bind (ret (Sum.inl y) : Tree R (Y ⊕ X)) fun z => ret (Sum.inl z))
        fun x' => ret (Sum.inr x')) := by
    funext x'
    unfold lift
    congr 1
    funext z
    cases z with
    | inl y =>
      show ret (Sum.inl (Sum.inl y)) = bind (ret (Sum.inl y)) fun z => ret (Sum.inl z)
      rw [ret_bind]
    | inr x'' => rfl
  rw [e]
  exact (dagger_bind c (fun y => ret (Sum.inl y)) x).symm

theorem proof_cutOff_lift (c : X → Tree R (Y ⊕ X)) (n : ℕ) (x : X) :
    cutOff (lift c) (fun x' => ret (Sum.inr x')) n x = rounds c n x := by
  induction n generalizing x with
  | zero =>
    show bind (ret (Sum.inr x)) (Sum.elim ret fun x' => ret (Sum.inr x')) = ret (Sum.inr x)
    rw [ret_bind]
    rfl
  | succ n ih =>
    rw [cutOff_succ]
    show bind (bind (c x) _) _ = bind (c x) _
    rw [bind_assoc]
    congr 1
    funext z
    cases z with
    | inl y => exact ret_bind _ _
    | inr x' =>
      rw [Sum.elim_inr, ret_bind]
      exact ih x'

theorem proof_dagger_lift_cont (c : X → Tree R (Y ⊕ X)) (x : X) :
    bind (dagger (lift c) x) (Sum.elim ret (dagger c)) = dagger c x := by
  rw [proof_dagger_lift, bind_assoc]
  refine Eq.trans ?_ (bind_ret (dagger c x))
  congr 1
  funext y
  exact ret_bind _ _

theorem proof_lift_same (c : X → Tree R (Y ⊕ X)) (a : Tree R ((Y ⊕ X) ⊕ X)) (m : ℕ) :
    bind (bind a (Sum.elim ret (cutOff (lift c) (fun x' => ret (Sum.inr x')) m)))
        (Sum.elim ret (dagger c)) =
      bind (bind a (Sum.elim ret (dagger (lift c)))) (Sum.elim ret (dagger c)) := by
  rw [bind_assoc, bind_assoc]
  congr 1
  funext z
  cases z with
  | inl y => rfl
  | inr x =>
    show bind (cutOff (lift c) _ m x) _ = bind (dagger (lift c) x) _
    rw [proof_cutOff_lift, proof_dagger_lift_cont]
    exact (dagger_rounds c m x).symm

end Tree

namespace FMap

variable {𝔸 β γ : Type*}

@[local simp] theorem proof_val_mapVal (f : β → γ) (m : FMap 𝔸 β) (a : 𝔸) :
    (m.mapVal f).val a = (m.val a).map f := rfl

end FMap

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

theorem MRel.proof_mapVal_left {𝔸 β γ : Type*} {r : γ → β → Prop} (f : β → γ) (m : FMap 𝔸 β)
    (hr : ∀ x, r (f x) x) : MRel r (m.mapVal f) m := fun a => by
  cases h : m.val a with
  | none => exact Or.inl ⟨by simp [FMap.proof_val_mapVal, h], rfl⟩
  | some x => exact Or.inr ⟨f x, x, by simp [FMap.proof_val_mapVal, h], rfl, hr x⟩

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_prel_inl (d : A → Tree (thrSigF 𝔸 Fml S).R Y) (σ : Cfg 𝔸 S W Fml Y) :
    PRel (Bnd d) InlRel (Cfg.inl (A := A) σ) σ where
  tbl := rfl
  rest := rfl
  pool := MRel.proof_mapVal_left _ _ fun e => by
    refine ⟨?_, rfl⟩
    show e.1 = Tree.bind (Tree.bind e.1 fun y => Tree.ret (Sum.inl y)) (Sum.elim Tree.ret d)
    rw [Tree.bind_assoc]
    refine (Tree.bind_ret e.1).symm.trans ?_
    congr 1
    funext y
    show Tree.ret y = Tree.bind (Tree.ret (Sum.inl y)) (Sum.elim Tree.ret d)
    rw [Tree.ret_bind]
    rfl
  out := MRel.proof_mapVal_left _ _ fun e => ⟨rfl, rfl⟩
  tok := rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem PRel.proof_out_empty {Rt : Tree (thrSigF 𝔸 Fml S).R Z → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {σ : Cfg 𝔸 S W Fml Z} {ρ : Cfg 𝔸 S W Fml Y} (h : PRel Rt NoRes σ ρ) : σ.out.dom = ∅ :=
  Finset.eq_empty_of_forall_notMem fun a ha => by
    obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 ha
    obtain ⟨y', -, hx, -⟩ := h.out.left hy
    exact hx

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem PRel.proof_cont_of_shadow {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {σ₀ : Cfg 𝔸 S W Fml ((Y ⊕ A) ⊕ A)} {σ τ : Cfg 𝔸 S W Fml (Y ⊕ A)} {ρ : Cfg 𝔸 S W Fml Y}
    (h : PRel (Bnd (Tree.dagger (Tree.lift c))) InlRel σ₀ σ)
    (h' : PRel (CutGE (Tree.lift c) (fun x : A => Tree.ret (Sum.inr x)) 0) InlRel σ₀ τ)
    (hρ : PRel (Cont (Z := Y ⊕ A) (Sum.elim Tree.ret (Tree.dagger c))) NoRes σ ρ) :
    PRel (Cont (Z := Y ⊕ A) (Sum.elim Tree.ret (Tree.dagger c))) NoRes τ ρ where
  tbl := hρ.tbl.trans (h.tbl.trans h'.tbl.symm)
  rest := hρ.rest.trans (h.rest.trans h'.rest.symm)
  pool := fun a => by
    rcases h'.pool a with ⟨e0, eτ⟩ | ⟨x0, y, e0, eτ, ⟨m, -, hy⟩, hp⟩
    · exact Or.inl ⟨eτ, hρ.pool.none_left (h.pool.none_left e0)⟩
    · obtain ⟨s, es, hs, hps⟩ := h.pool.left e0
      obtain ⟨r, er, hr, hpr⟩ := hρ.pool.left es
      refine Or.inr ⟨y, r, eτ, er, ?_, hpr.trans (hps.trans hp.symm)⟩
      show r.1 = Tree.bind y.1 _
      rw [show r.1 = Tree.bind s.1 _ from hr,
        show s.1 = Tree.bind x0.1 (Sum.elim Tree.ret (Tree.dagger (Tree.lift c))) from hs, hy]
      exact (Tree.proof_lift_same c x0.1 m).symm
  out := fun a => by
    have e : σ.out.val a = none := by
      rcases hρ.out a with ⟨e, -⟩ | ⟨x, y, -, -, hx, -⟩
      · exact e
      · exact hx.elim
    exact Or.inl ⟨h'.out.none_left (h.out.none_right e), hρ.out.none_left e⟩
  tok := hρ.tok.trans (h.tok.trans h'.tok.symm)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unret.proof_func {P : Finset 𝔸} {σ τ τ' : Cfg 𝔸 S W Fml X} (h : Unret P σ τ)
    (h' : Unret P σ τ') : τ' = τ := by
  have hp : τ'.pool = τ.pool := FMap.ext_val (funext fun a => by
    by_cases ha : a ∈ P
    · obtain ⟨x, p, e, -, e1, -⟩ := h.pend a ha
      obtain ⟨x', p', e', -, e1', -⟩ := h'.pend a ha
      rw [e1, e1']
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans e'))
      rfl
    · rw [(h.same a ha).1, (h'.same a ha).1])
  have ho : τ'.out = τ.out := FMap.ext_val (funext fun a => by
    by_cases ha : a ∈ P
    · obtain ⟨x, p, -, -, -, e2⟩ := h.pend a ha
      obtain ⟨x', p', -, -, -, e2'⟩ := h'.pend a ha
      rw [e2, e2']
    · rw [(h.same a ha).2, (h'.same a ha).2])
  obtain ⟨T, pool, tok, out, rest⟩ := τ
  obtain ⟨T', pool', tok', out', rest'⟩ := τ'
  obtain rfl : T' = T := h'.tbl.trans h.tbl.symm
  obtain rfl : rest' = rest := h'.rest.trans h.rest.symm
  obtain rfl : tok' = tok := h'.tok.trans h.tok.symm
  obtain rfl : pool' = pool := hp
  obtain rfl : out' = out := ho
  rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Unret.proof_single {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {z : X} {r : Part 𝔸 W Fml}
    (ho : σ.out.val t = some (z, r)) (hp : σ.pool.val t = none)
    (hdom : ∀ s, s ∈ σ.out.dom → s = t) :
    Unret σ.out.dom σ ((σ.dropOut t).setThr t (Tree.ret z) r) where
  tbl := rfl
  rest := rfl
  tok := rfl
  same s hs := by
    have hst : s ≠ t := fun e => hs (e ▸ FMap.mem_dom_of_eq_some ho)
    exact ⟨by simp [Cfg.setThr, Cfg.dropOut, FMap.val_insert_of_ne _ hst],
      by simp [Cfg.setThr, Cfg.dropOut, FMap.val_erase_of_ne _ hst]⟩
  pend s hs := by
    obtain rfl := hdom s hs
    exact ⟨z, r, ho, hp, by simp [Cfg.setThr, Cfg.dropOut], by simp [Cfg.setThr, Cfg.dropOut]⟩

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_reach_names {E : Env 𝔸 W Fml X} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach u u') : u.1 ⊆ u'.1 := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · have hs' : EStep M sem E.part _ _ := hs
      cases hs' with
      | mk _ _ _ =>
        exact ih.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') _ _ := hm
      cases hm' with
      | mk _ _ _ _ _ =>
        exact ih.trans (Finset.subset_union_left.trans Finset.subset_union_left)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem proof_move_shadow {E : Env 𝔸 W Fml Y}
    {Rt Rt' : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A) → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {acc : Bool} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ A)}
    {τ : Cfg 𝔸 S W Fml Y} (hm : (sys M sem E).move u acc u') (hP : PRel Rt InlRel σ₀ u.2.1)
    (hτ : PRel Rt' InlRel σ₀ τ) :
    ∃ (τ' : Cfg 𝔸 S W Fml Y) (σ₀' : Cfg 𝔸 S W Fml (Y ⊕ A)),
      (sys M sem E).move (u.1, τ, u.2.2) acc (u'.1, τ', u'.2.2) ∧
        PRel Rt InlRel σ₀' u'.2.1 ∧ PRel Rt' InlRel σ₀' τ' := by
  have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') u u' := hm
  cases hm' with
  | @mk D σ σ₁ q q₁ B N l z hF hmE hmv hfit hd =>
    obtain ⟨l₀, σ₀₁, hm₀, hR₀, hl₀⟩ := hmv.rel hP.flip
    obtain ⟨l', τ₁, hmτ, hR₁, hl'⟩ := hm₀.rel hτ
    obtain rfl := lrel_inl hl₀ hl'
    exact ⟨τ₁, σ₀₁, EMove.mk (part := E.part) (hτ.fitsAt (hP.fitsAt_iff.1 hF)) hmE hmτ
      (hR₁.fits_iff.2 (hR₀.fits_iff.2 hfit)) hd, hR₀.flip, hR₁⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] in
theorem proof_only_mono {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (s : 𝔸) (D₁ D₂ : Finset 𝔸) (hD : D₁ ⊆ D₂) :
    only t Q s D₁ ⊆ only t Q s D₂ :=
  fun _ he => ⟨he.1, hQ D₁ D₂ hD he.2⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_out_sub {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') {s : 𝔸} {e : X × Part 𝔸 W Fml} (ho : σ'.out.val s = some e) :
    σ.out.val s = some e := by
  cases h with
  | cont _ _ _ =>
    simp only [Cfg.dropOut, Cfg.dropTok, FMap.val_erase] at ho
    split_ifs at ho
    exact ho
  | _ => exact ho

namespace Kept

variable {t : 𝔸} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}

theorem proof_mono (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : Kept M sem t Q D σ g) (hD : D ⊆ D') :
    Kept M sem t Q D' σ g :=
  ⟨h.good.mono (proof_only_mono hQ) hD, fun s x p ho => ⟨(h.out s x p ho).1, hQ D D' hD (h.out s x p ho).2⟩⟩

theorem proof_step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : Kept M sem t Q D σ g) {s : 𝔸}
    {B N : Finset 𝔸} (hs : Step M sem σ g s B N σ') (hd : Disjoint B D) :
    Kept M sem t Q (D ∪ N) σ' g := by
  refine ⟨h.good.step (proof_only_mono hQ) hs hd, fun s' x p ho => ?_⟩
  have hmono : ∀ {s' x p}, σ.out.val s' = some (x, p) → s' = t ∧ (x, p) ∈ Q (D ∪ N) :=
    fun ho' => ⟨(h.out _ _ _ ho').1, hQ _ _ Finset.subset_union_left (h.out _ _ _ ho').2⟩
  by_cases hret : ∃ y q, σ.pool.val s = some (Tree.ret y, q)
  · obtain ⟨y, q, hy⟩ := hret
    obtain ⟨-, -, rfl⟩ := hs.ret_inv hy
    by_cases e : s' = s
    · subst e
      have e' : (y, q) = (x, p) := by simpa [Cfg.putOut, Cfg.dropThr] using ho
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      have hin := (h.good.safe s' _ q hy).unfold.ret y rfl
      exact ⟨hin.1, hQ _ _ Finset.subset_union_left hin.2⟩
    · exact hmono (by simpa [Cfg.putOut, Cfg.dropThr, FMap.val_insert_of_ne _ e] using ho)
  · rw [hs.out_eq fun x p e => hret ⟨x, p, e⟩] at ho
    exact hmono ho

theorem proof_move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (h : Kept M sem t Q D σ g)
    {l : MvLbl 𝔸 W Fml X} (hm : Move sem σ g l σ' g') (hfit : Fits sem σ' g') :
    Kept M sem t Q D σ' g' :=
  ⟨h.good.move (proof_only_mono hQ) hm hfit, fun s x p ho => h.out s x p (hm.proof_out_sub ho)⟩

theorem proof_sys_step (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Kept M sem t Q u.1 u.2.1 (E.part u.2.2))
    (hs : (sys M sem E).step u u') : Kept M sem t Q u'.1 u'.2.1 (E.part u'.2.2) := by
  have hs' : EStep M sem E.part u u' := hs
  cases hs' with
  | mk hF hst hd =>
    exact (h.proof_step hQ hst (hd.mono_right Finset.subset_union_left)).proof_mono hQ
      Finset.subset_union_left

theorem proof_sys_move (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X} {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : Kept M sem t Q u.1 u.2.1 (E.part u.2.2))
    (hm : (sys M sem E).move u acc u') : Kept M sem t Q u'.1 u'.2.1 (E.part u'.2.2) := by
  have hm' : EMove sem E.part (fun q B N l q' => E.move q B N l acc q') u u' := hm
  cases hm' with
  | mk hF hmE hmv hfit hd =>
    exact (h.proof_move hQ hmv hfit).proof_mono hQ (Finset.subset_union_left.trans Finset.subset_union_left)

theorem proof_reach (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) {E : Env 𝔸 W Fml X}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u')
    (h : Kept M sem t Q u.1 u.2.1 (E.part u.2.2)) :
    Kept M sem t Q u'.1 u'.2.1 (E.part u'.2.2) := by
  induction hr with
  | refl => exact h
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · exact ih.proof_sys_step hQ hs
    · exact ih.proof_sys_move hQ hm

theorem proof_unret (h : Kept M sem t Q D σ g) {z : X} {r : Part 𝔸 W Fml}
    (ho : σ.out.val t = some (z, r))
    (hz : Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R X)) :
    Unret σ.out.dom σ ((σ.dropOut t).setThr t (Tree.ret z) r) ∧
      GoodQ M sem (only t Q) D ((σ.dropOut t).setThr t (Tree.ret z) r) g := by
  obtain ⟨w, hF⟩ := h.good.fits
  have hp : σ.pool.val t = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 hF.out hm (FMap.mem_dom_of_eq_some ho)
  have hU : Unret σ.out.dom σ ((σ.dropOut t).setThr t (Tree.ret z) r) :=
    Unret.proof_single ho hp fun s hs => by
      obtain ⟨⟨x, p⟩, hx⟩ := FMap.mem_dom_iff.1 hs
      exact (h.out s x p hx).1
  refine ⟨hU, ⟨w, hU.fitsAt hF⟩, fun s c p hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show ((σ.dropOut s).setThr s (Tree.ret z) r).pool.val s = some (Tree.ret z, r) from
      FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact Machine.safeD_ret hz ⟨rfl, (h.out s z r ho).2⟩
  · rw [show ((σ.dropOut t).setThr t (Tree.ret z) r).pool.val s = σ.pool.val s from
      FMap.val_insert_of_ne _ hst _] at hs
    exact h.good.safe s c p hs

end Kept

theorem GoodQ.proof_only_setThr {t : 𝔸} {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (hG : GoodQ M sem (only t Q) D σ g) (ht : σ.pool.val t = some (c, p))
    (hc' : M.SafeD sem Q' (fun _ => ∅) D c' p) :
    GoodQ M sem (only t Q') D (σ.setThr t c' p) g := by
  obtain ⟨g₁, -, -, hrest⟩ := replace_start ht hG.fits
  refine ⟨(hrest c').2, fun s c₁ p₁ hs => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (σ.setThr s c' p).pool.val s = some (c', p) from FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact hc'.conseq (fun _ _ he => ⟨rfl, he⟩) (fun _ _ he => he.elim)
  · rw [show (σ.setThr t c' p).pool.val s = σ.pool.val s from
      FMap.val_insert_of_ne _ hst _] at hs
    exact (hG.safe s c₁ p₁ hs).conseq (fun _ _ he => (hst he.1).elim) (fun _ => subset_rfl)

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem BRel.proof_of_cont {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ : Cfg 𝔸 S W Fml Y}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hJ : JRel sem E u (D₁, ρ₁, x))
    (hids : σ₁.pool.dom ∪ σ₁.out.dom ⊆ D₁) : BRel sem E d (D₁, σ₁, x) u := by
  refine ⟨σ₁, ρ₁, ?_, hP, hJ, hids⟩
  show Unret σ₁.out.dom σ₁ σ₁
  rw [hP.proof_out_empty]
  exact Unret.refl σ₁

omit [Nominal 𝔸 Z] in
theorem FRel.proof_hybrid {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {t : 𝔸}
    {w₀ : Tree (thrSigF 𝔸 Fml S).R Z} {r : Part 𝔸 W Fml}
    (h : FRel M sem E d u (D₁, σ₁, x)) (ht : σ₁.pool.val t = some (w₀, r))
    (w : Tree (thrSigF 𝔸 Fml S).R Z) :
    BRel sem E d (D₁, σ₁.setThr t w r, x) (u.1, u.2.1.setThr t (Tree.bind w d) r, u.2.2) := by
  obtain ⟨D, σ, q⟩ := u
  obtain ⟨σ₂, g₁, q'⟩ := x
  obtain ⟨ρ₁, hP, hJ, hsub, -, -, hids⟩ := h
  have hJ' : JRel sem E (D₁, σ, q) (D₁, ρ₁, (σ₂, g₁, q')) := hJ
  cases hJ' with
  | mk hsp hside hfit _ hids₂ =>
    obtain ⟨c₀, hc₀, -⟩ := hP.thr ht
    have hσt : σ.pool.val t = some (c₀, r) := hsp.pool.left hc₀
    obtain ⟨g₀, -, -, hrest⟩ := replace_start hσt hfit
    refine BRel.proof_of_cont (ρ₁ := ρ₁.setThr t (Tree.bind w d) r)
      (hP.setThr t (show Cont d w (Tree.bind w d) from rfl) r)
      (JRel.mk (hsp.setThr_left (hsp.pool.right_none hc₀)
        (hsp.tokR t (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hc₀))) _ _) hside
        (hrest _).2 hsub hids₂) ?_
    intro a ha
    apply hids
    simpa [Cfg.setThr, FMap.dom_insert, Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)]
      using ha

end Readings

end Pool

end SSA
