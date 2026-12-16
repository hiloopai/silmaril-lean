module

public import Silmaril.Proofs.SSA.PoolTraces.Stages

/-! Expand all live threads. Relate the expansions to the lifted trees
used by the finite reachability theorem and construct the mixed pool.

Based on Neel Krishnaswami’s *ssa-v2*, `lean/SSA/Thread/`,
`PoolLoopCong3`, `PoolLoopCong4`. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A : Type u} [Nominal 𝔸 A] {J : Inv 𝔸 W Fml X A} {Q : Post 𝔸 W Fml X}
  {Sp : Stops 𝔸 W Fml} {D s : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : A → Tr 𝔸 Fml S (X ⊕ A)} {a : A} {v v' : Tr 𝔸 Fml S (X ⊕ A)}

section Live

variable {σ : Cfg 𝔸 S W Fml X} {t : 𝔸} {w : Tr 𝔸 Fml S X}

def mapLive (f : Tr 𝔸 Fml S X → Tr 𝔸 Fml S X) (σ : Cfg 𝔸 S W Fml X) : Cfg 𝔸 S W Fml X :=
  { σ with pool := σ.pool.mapVal fun e => (f e.1, e.2) }

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in

theorem mapped (f : Tr 𝔸 Fml S X → Tr 𝔸 Fml S X) (ht : σ.pool.val t = some (w, p)) :
    (mapLive f σ).pool.val t = some (f w, p) := by simp [mapLive, ht]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in

theorem mapRelation (f : Tr 𝔸 Fml S X → Tr 𝔸 Fml S X) (σ : Cfg 𝔸 S W Fml X) :
    PRel (fun v w => v = f w) Eq (mapLive f σ) σ :=
  ⟨rfl, rfl, MRel.mapVal_left _ _ (fun _ => ⟨rfl, rfl⟩), MRel.refl (fun _ => ⟨rfl, rfl⟩) _, rfl⟩

theorem mapHeld (C : Discipline M sem X) {g : Part 𝔸 W Fml}
    (hf : Fits sem σ g) (ho : σ.out.dom = ∅)
    (f : Tr 𝔸 Fml S X → Tr 𝔸 Fml S X)
    (hok : ∀ t w p, σ.pool.val t = some (w, p) → C.ok (σ.stopPost sem t) D (f w) p) :
    Held C D (mapLive f σ) g := by
  refine ⟨⟨(mapRelation f σ).fits_iff.mp hf, fun t v p ht => ?_⟩, fun t _ _ ht => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (mapRelation f σ).thr ht
    exact hok _ _ _ hw
  · exact (Finset.notMem_empty t (ho ▸ (show t ∈ σ.out.dom from FMap.mem_dom_of_eq_some ht))).elim

theorem mapKnown (hk : Supports (↑D : Set 𝔸) σ) (f : Tr 𝔸 Fml S X → Tr 𝔸 Fml S X)
    {C : Discipline M sem X} {g} (h : Checked C D (mapLive f σ) g) :
    Supports (↑D : Set 𝔸) (mapLive f σ) := by
  obtain ⟨hs, hp, ho, hr, ht⟩ := Cfg.supports_iff.1 hk
  refine Cfg.supports_iff.2 ⟨hs, cells (show σ.pool.dom ⊆ D from FMap.dom_subset_of_supports hp) ?_, ho, hr, ht⟩
  rintro t ⟨v, p⟩ hv
  obtain ⟨w, hw, _⟩ := (mapRelation f σ).thr hv
  exact supports_pair (C.advance (h.safe _ _ _ hv)).sup (supports_iff_supp.2 (Cfg.supports_thr hk hw).2.2)

end Live

abbrev OpenCfg (𝔸 : Type u) (S : ActSig.{u}) (W Fml X A : Type u) := Cfg 𝔸 S W Fml (X ⊕ A)

variable {σ : OpenCfg 𝔸 S W Fml X A} {g : Part 𝔸 W Fml}

noncomputable def unroll (c : A → Tr 𝔸 Fml S (X ⊕ A)) (n : ℕ) (v : Tr 𝔸 Fml S (X ⊕ A)) :=
  Tree.bind v (expansion c n)

noncomputable def full (c : A → Tr 𝔸 Fml S (X ⊕ A)) (v : Tr 𝔸 Fml S (X ⊕ A)) :=
  Tree.bind (Tree.bind v (Tree.go c)) fun x => Tree.ret (Sum.inl x : X ⊕ A)

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 A] in

theorem sameRounds (n : ℕ) : Tree.bind (unroll c n v) (Tree.go c) = Tree.bind v (Tree.go c) := by
  rw [unroll, Tree.bind_assoc]
  congr 1
  funext z
  cases z with
  | inl x => exact Tree.ret_bind _ _
  | inr a => exact Tree.rounds_go c n a

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 A] in

theorem sameFull : Tree.bind (full c v) (Tree.go c) = Tree.bind v (Tree.go c) := by
  rw [full, Tree.bind_assoc]
  simp only [Tree.ret_bind, Tree.go, Sum.elim_inl, Tree.bind_ret]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 A] in

theorem mapCont {ρ : Cfg 𝔸 S W Fml X} (h : PRel (Cont (Tree.go c)) NoRes σ ρ)
    (f : Tr 𝔸 Fml S (X ⊕ A) → Tr 𝔸 Fml S (X ⊕ A))
    (he : ∀ v, Tree.bind (f v) (Tree.go c) = Tree.bind v (Tree.go c)) :
    PRel (Cont (Tree.go c)) NoRes (mapLive f σ) ρ := by
  refine ⟨h.tbl, h.rest, fun t => ?_, h.out, h.tok⟩
  rcases h.pool t with ⟨e, e'⟩ | ⟨⟨w, p⟩, ⟨w', p'⟩, hw, hw', hr, rfl⟩
  · exact Or.inl ⟨(mapRelation f σ).pool.none_right e, e'⟩
  · exact Or.inr ⟨_, _, mapped f hw, hw', hr.trans (he _).symm, rfl⟩

def onlyLeft (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) :
    Discipline M sem (X ⊕ A) where
  ok := M.SafeD sem leftPost
  relax h hd _ hs := h.weaken hd (fun _ _ _ => subset_rfl) hs
  advance h := by
    rename_i Sp D v p
    rcases Tree.cases v with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Machine.safeDF_bot
    · exact Machine.safeDF_ret h.supports trivial
    · exact h.unfold.node_map h.supports id (fun _ _ _ _ h => h)
        (fun _ _ _ _ _ h => h.conseq (fun _ => Set.empty_subset _) (fun _ => subset_rfl))

theorem fullHeld (H : Recursive M sem J s c c') (hd : s ⊆ D)
    (hg : Checked (windows M sem J) D σ g) (ho : σ.out.dom = ∅) :
    Held (onlyLeft M sem) D (mapLive (full c) σ) g := by
  refine mapHeld _ hg.fits ho _ fun t w p ht => ?_
  have h := safeLayer H (fun _ _ _ => subset_rfl) hd (hg.safe _ _ _ ht)
  have hs : FunSupports (↑D : Set 𝔸) (fun x : X => (Tree.ret (Sum.inl x) : Tr 𝔸 Fml S (X ⊕ A))) :=
    fun π _ x => by rw [Tree.smul_ret, Sum.smul_inl]
  exact Machine.SafeD.bind hs subset_rfl h fun _ x _ _ hx _ =>
    Machine.safeD_ret (Machine.supports_ret_inl.2 hx) ⟨x, rfl⟩

theorem expandLayer (H : Recursive M sem J s c c') (n : ℕ) (hd : s ⊆ D)
    (h : Layer M sem J Q Sp D v v' p) (hm : Monotone Sp) :
    Layer M sem J Q Sp D (unroll c n v) (unroll c' n v') p :=
  extend h hm hd (roundsSup H.supports n) (roundsSup H.supports' n) (fun _ => rfl) (fun _ => rfl)
    (fun ha hj => stages H n ha hj)

theorem expandHeld (H : Recursive M sem J s c c') (n : ℕ) (hd : s ⊆ D)
    (hg : Checked (windows M sem J) D σ g) (ho : σ.out.dom = ∅) :
    Held (windows M sem J) D (mapLive (unroll c n) σ) g :=
  mapHeld _ hg.fits ho _ fun _ _ _ ht => left (expandLayer H n hd (hg.safe _ _ _ ht)
    (fun _ _ _ => subset_rfl))

/-- Put recursive addresses on the outer right. The inner right is reserved for the cut. -/
def tag : X ⊕ A → (X ⊕ A) ⊕ A := Sum.elim (fun x => .inl (.inl x)) Sum.inr

noncomputable def shadow (σ : OpenCfg 𝔸 S W Fml X A) : OpenCfg 𝔸 S W Fml (X ⊕ A) A :=
  { σ.inl with pool := σ.pool.mapVal fun e => (Tree.bind e.1 (fun z => Tree.ret (tag z)), e.2) }

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 A] in
private theorem shadowMap
    {R : Tr 𝔸 Fml S ((X ⊕ A) ⊕ A) → Tr 𝔸 Fml S (X ⊕ A) → Prop}
    {f : Tr 𝔸 Fml S (X ⊕ A) → Tr 𝔸 Fml S (X ⊕ A)}
    (h : ∀ w, R (Tree.bind w (fun z => Tree.ret (tag z))) (f w)) :
    PRel R InlRel (shadow σ) (mapLive f σ) := by
  refine ⟨rfl, rfl, fun t => ?_, MRel.mapVal_left _ _ (fun _ => ⟨rfl, rfl⟩), rfl⟩
  simp only [shadow, mapLive, FMap.val_mapVal]
  cases σ.pool.val t with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some e => exact Or.inr ⟨_, _, rfl, rfl, h _, rfl⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 A] in

theorem shadowFull : PRel (Bnd (Tree.dagger (Tree.lift c))) InlRel (shadow σ) (mapLive (full c) σ) := by
  apply shadowMap
  intro w
  unfold Bnd full
  rw [Tree.bind_assoc, Tree.bind_assoc]
  congr 1
  funext z
  cases z <;> simp [Tree.go, tag, Tree.ret_bind, Tree.dagger_lift]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 A] in

theorem shadowCut {n m : ℕ} (hm : n ≤ m) :
    PRel (CutGE (Tree.lift c) (fun z => Tree.ret (.inr z)) n) InlRel
      (shadow σ) (mapLive (unroll c m) σ) := by
  apply shadowMap
  intro w
  refine ⟨m, hm, ?_⟩
  unfold unroll
  rw [Tree.bind_assoc]
  congr 1
  funext z
  cases z <;> simp [expansion, tag, Tree.ret_bind, Tree.cutOff_lift]

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {q : E.Q}
  {σc : Cfg 𝔸 S W Fml X} {τ : OpenCfg 𝔸 S W Fml X A}

theorem hybridMany (H : Recursive M sem J s c c') (hd : s ⊆ D)
    (hg : Checked (windows M sem J) D τ x.2.1)
    (hk : Known E D σc q) (hr : FRel M sem E (Tree.go c) (D, σc, q) (D, σ, x))
    (htbl : τ.toTbl = σ.toTbl) (hrest : τ.rest = σ.rest) (htok : τ.tok = σ.tok)
    (hout : τ.out = σ.out) (U : Finset 𝔸)
    (hsame : ∀ t ∉ U, τ.pool.val t = σ.pool.val t)
    (hchange : ∀ t ∈ U, ∃ w w' p, σ.pool.val t = some (w, p) ∧ τ.pool.val t = some (w', p)) :
    ∃ ρ, Known E D ρ q ∧ Good M sem D ρ (E.part q) ∧ BRel sem E (Tree.go c) (D, τ, x) (D, ρ, q) := by
  induction U using Finset.induction generalizing σ σc with
  | empty =>
    have e := FMap.ext_val (funext (fun t => hsame t (Finset.notMem_empty _)))
    have eq : τ = σ := by cases σ; cases τ; cases e; cases htbl; cases hrest; cases htok; cases hout; rfl
    subst τ
    obtain ⟨_, hp, hj, _, _, hh, hi⟩ := hr
    exact ⟨σc, hk, hh, BRel.of_cont hp hj hi⟩
  | @insert t U hn ih =>
    obtain ⟨w, w', p, ht, ht'⟩ := hchange t (Finset.mem_insert_self _ _)
    obtain ⟨hc, hG⟩ := hr.thr_good ht
    have hw := safeLayer H (fun _ _ _ => subset_rfl) hd (hg.safe _ _ _ ht')
    have hB := hr.hybrid ht w'
    obtain ⟨ρ, hP, hJ, _, _, _, _⟩ := hr
    have ho : StopOk sem (τ.stopPost sem t) (σc.tok.val t) := by
      obtain ⟨side, g, q'⟩ := x
      change JRel sem E (D, σc, q) (D, ρ, (side, g, q')) at hJ
      cases hJ with
      | mk hsp _ _ _ _ =>
        obtain ⟨_, hh, _⟩ := hP.thr ht
        rw [← hsp.tok_left' (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hh)), hP.tok, ← htok]
        exact stopHere τ t
    have he : (σ.setThr t w' p).out.dom = ∅ := hP.out_empty
    obtain ⟨_, hp, hj, hids⟩ := hB.unret (he.symm ▸ Unret.refl (σ.setThr t w' p))
    refine ih (hk.setThr hc hw.supports)
      ⟨_, hp, hj, subset_rfl, fun _ _ => Finset.subset_union_left, hG.setThr hc hw subset_rfl ho, hids⟩
      htbl hrest htok hout ?_ ?_
    · intro s hs
      by_cases h : s = t
      · subst s
        exact ht'.trans (FMap.val_insert_self _ _ _).symm
      · exact (hsame s (by simpa only [Finset.mem_insert, not_or] using And.intro h hs)).trans
          (FMap.val_insert_of_ne _ h _).symm
    · intro s hs
      obtain ⟨v, v', r, hv, hv'⟩ := hchange s (Finset.mem_insert_of_mem hs)
      have h : s ≠ t := fun e => hn (e ▸ hs)
      exact ⟨v, v', r, (FMap.val_insert_of_ne _ h _).trans hv, hv'⟩

end SSA.Pool.PoolTraces.Proofs
