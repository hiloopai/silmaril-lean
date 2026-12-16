module

public import Silmaril.SSA.HavocDerivations.Boundary.Defs
public import Silmaril.SSA.HavocDerivations.Allocation.Thms
public import Silmaril.SSA.OuterSoundness.Thms

/-! # When an existential thread formula covers a heap predicate -/

public section

namespace SSA.HavocDerivations.Proofs

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

local notation "T" => thr 𝔸
local notation "I" => model 𝔸

local notation "spec" => Specs.sp (specs 𝔸)
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)

variable {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {b : Bool}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ}
  {w : Tm sig .pure Γ (.base .val)} {r : CTm (thr 𝔸) (.base .loc :: Γ) k .reg} {ε : Fx}

private theorem fixed_key (b : Body 𝔸) {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)}
    {a : 𝔸} (hp : p ∈ b.sem) (ha : a ∈ p.1.dom) (π : FinPerm 𝔸) (hb : π • b = b) :
    π a = a := by
  induction b generalizing p with
  | emp =>
    obtain rfl := Body.mem_sem_emp.mp hp
    exact (Finset.notMem_empty a ha).elim
  | lock =>
    obtain rfl := Body.mem_sem_lock.mp hp
    exact (Finset.notMem_empty a ha).elim
  | hdl =>
    obtain rfl := Body.mem_sem_hdl.mp hp
    exact (Finset.notMem_empty a ha).elim
  | pt l v =>
    obtain rfl := Body.mem_sem_pt.mp hp
    have e : a = l := by simpa [statePart] using ha
    subst a
    exact (Body.pt.inj hb).1
  | ptAny l =>
    obtain ⟨_, rfl⟩ := hp
    have e : a = l := by simpa [statePart] using ha
    subst a
    exact Body.ptAny.inj hb
  | star b c ih ic =>
    obtain ⟨u, v, hu, hv, j⟩ := hp
    rw [Heap.join_dom j.1, Finset.mem_union] at ha
    exact ha.elim (fun e => ih hu e (Body.star.inj hb).1) (fun e => ic hv e (Body.star.inj hb).2)

/-- Every heap key named by a standard formula belongs to the support
of the environment from which the formula was computed. -/
theorem keys_in_support (φ : FmlIn (thr 𝔸) Γ) {γ : (model 𝔸).env Γ}
    {p : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml} (hp : p ∈ (thr 𝔸).sem (φ.at γ)) :
    p.1.dom ⊆ supp γ := by
  intro a ha
  have h : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) a := by
    intro π hπ
    have fix : π • φ.at γ = φ.at γ := by rw [← φ.at_smul, smul_eq_of_fixes_supp hπ]
    exact fixed_key _ hp ha π (congrArg Fml.body fix)
  exact supp_subset h (by rw [Nom.supp_name]; exact Finset.mem_singleton_self _)

private theorem value_bound (A : sig.Ty) :
    ∃ n : ℕ, ∀ x : (model 𝔸).ty A, (supp (𝔸 := 𝔸) x).card ≤ n := by
  induction A with
  | unit => exact ⟨0, fun x => by rw [Std.supp_punit]; rfl⟩
  | zero => exact ⟨0, fun x => nomatch x⟩
  | base a =>
    refine ⟨1, ?_⟩
    cases a with
    | val =>
      change ∀ x : Val 𝔸, (supp (𝔸 := 𝔸) x).card ≤ 1
      intro x
      cases x <;> simp [Val.supp_num, Val.supp_name]
    | loc | tid | lck => intro x; rw [Nom.supp_name, Finset.card_singleton]
  | prod A B ih ik =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := ik
    refine ⟨n+m, ?_⟩
    rintro ⟨x, y⟩
    rw [supp_prod]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hn x) (hm y))
  | sum A B ih ik =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := ik
    refine ⟨max n m, ?_⟩
    rintro (x | y)
    · rw [supp_inl]
      exact (hn x).trans (le_max_left _ _)
    · rw [supp_inr]
      exact (hm y).trans (le_max_right _ _)

/-- Standard SSA environments in any fixed value context have uniformly
bounded support, even though the set of possible names is infinite. -/
theorem context_bound (Δ : Ctx sig) :
    ∃ n : ℕ, ∀ γ : (model 𝔸).env Δ, (supp (𝔸 := 𝔸) γ).card ≤ n := by
  induction Δ with
  | nil => exact ⟨0, fun x => by rw [Std.supp_punit]; rfl⟩
  | cons A Δ ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := value_bound (𝔸 := 𝔸) A
    refine ⟨n+m, ?_⟩
    rintro ⟨γ, x⟩
    rw [supp_prod]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hn γ) (hm x))

/-- Exact scope of the existential thread-formula argument. It
characterizes covers, without asserting independence of other rules. -/
theorem cover_iff (P : Assn I Γ) :
    (∃ (A : sig.Ty) (φ : FmlIn (thr 𝔸) (A :: Γ)) (U : Assn I (A :: Γ)),
      φ.assn = liftA T U ∧ P.Entails U.ex) ↔
    ∃ n : ℕ, ∀ γ u, u ∈ P.sat γ → u.dom.card ≤ n := by
  constructor
  · rintro ⟨A, φ, U, rep, sub⟩
    obtain ⟨n, hn⟩ := context_bound (𝔸 := 𝔸) (A :: Γ)
    refine ⟨n, fun γ u hu => ?_⟩
    obtain ⟨x, hx⟩ := sub γ hu
    have z : (statePart u, Obs.none) ∈ φ.assn.sat (γ, x) := by
      rw [rep]
      exact ⟨hx, rfl, rfl⟩
    exact (Finset.card_le_card (keys_in_support φ z.1)).trans (hn (γ, x))
  · rintro ⟨n, hn⟩
    obtain ⟨A, φ, U, rep, covers⟩ := bounded_cover (𝔸 := 𝔸) (Γ := Γ) n
    exact ⟨A, φ, U, rep, fun γ u hu => (covers γ u).mpr (hn γ u hu)⟩

/-- All split inputs are covered, with F unchanged. -/
theorem covers_input (γ : (model 𝔸).env Γ) (x : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) :
    x ∈ ((liftA T Q).star F).sat γ ↔ ∃ n, x ∈ ((liftA T (upToSize Q n)).star F).sat γ := by
  constructor
  · rintro ⟨a, c, ⟨ha, ht, ho⟩, hc, j⟩
    exact ⟨a.1.1.dom.card, a, c, ⟨⟨ha, le_rfl⟩, ht, ho⟩, hc, j⟩
  · rintro ⟨n, hx⟩
    exact star_mono (liftA_mono (upToSize_le Q n)) (entails_refl F) γ hx

/-- Equations derived on all the bounded inputs imply typed open pool
comparison on the entire input. This conclusion is semantic. -/
theorem pools_of_cover {s t : CTm T Γ k .reg}
    (h : ∀ n, D (.eqReg b L s t ((liftA T (upToSize Q n)).star F))) :
    CValidReg L s ((liftA T Q).star F) ∧ CValidReg L t ((liftA T Q).star F) ∧
      PoolEqAt s t ((liftA T Q).star F) := by
  apply (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).mp
  intro γ q hq
  obtain ⟨n, hn⟩ := (covers_input γ q).mp hq
  exact OuterSoundness.standard (h n) γ q hn

/-- Both allocation placements have an increasing cover of derivations
in the original signature, even for an unbounded precise predicate. -/
theorem alloc_cover (p : Placement) (n : ℕ)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (h : D (.reg .part L.wk r (input Q.wk ((spec SEOp.alloc).postAt w .unit) F.wk) ε)) :
    D (.eqReg true L (p.region Q SEOp.alloc w r)
      (.op SEOp.alloc w (CTm.havoc Q.wk r)) ((liftA T (upToSize Q n)).star F)) := by
  exact alloc_bounded p n hd (upToSize_le Q n) (fun _ _ hx => hx.2) h

variable {l : 𝔸} {h h' : Heap 𝔸}

omit [Infinite 𝔸] in
private theorem load {w : Heap 𝔸} {v : Val 𝔸} (h : Sub (Heap.single l v) w) :
    w.val l = some v := by
  obtain ⟨_, j⟩ := h
  exact Heap.join_val (join_comm j) (single_val_self _ _)

omit [Infinite 𝔸] in
private theorem unique_part (c : Chain l h) (d : Chain l h') {w : Heap 𝔸}
    (i : Sub h w) (j : Sub h' w) : h = h' := by
  induction c generalizing h' with
  | last =>
    cases d with
    | last => rfl
    | link a _ =>
      have h := (load i).symm.trans (load (Sub.trans ⟨_, join_comm a⟩ j))
      cases h
  | link a c ih =>
    have ha := load (Sub.trans ⟨_, join_comm a⟩ i)
    cases d with
    | last => cases ha.symm.trans (load j)
    | link b d =>
      have hb := load (Sub.trans ⟨_, join_comm b⟩ j)
      obtain rfl := Val.name.inj (Option.some.inj (ha.symm.trans hb))
      have eq := ih d (Sub.trans ⟨_, a⟩ i) (Sub.trans ⟨_, b⟩ j)
      rw [← eq] at b
      exact join_func a b

/-- The chain reached from the root determines a unique split. -/
theorem chains_determinate (γ : (model 𝔸).env [.base .loc]) :
    (((chains (𝔸 := 𝔸)).wk (A := .unit)).fam γ).Determinate := by
  rintro _ _ _ _ _ ⟨⟩ ⟨⟩ i j a b
  have e := unique_part a b ⟨_, i⟩ ⟨_, j⟩
  rw [← e] at j
  exact ⟨rfl, join_cancel i j⟩

private theorem away (l : 𝔸) (F : Finset 𝔸) (hl : l ∉ F) (n : ℕ) :
    ∃ u, Chain l u ∧ Disjoint u.dom F ∧ u.dom.card = n + 1 := by
  induction n generalizing l F with
  | zero =>
    exact ⟨_, .last l, by simpa using hl, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (insert l F)
    obtain ⟨u, cu, fu, hn⟩ := ih x (insert l F) hx
    have fresh : l ∉ u.dom := fun e => Finset.disjoint_left.mp fu e (Finset.mem_insert_self _ _)
    refine ⟨u.set l (.name x), .link (join_comm (Heap.join_single fresh _)) cu, ?_, ?_⟩
    · rw [Heap.set_dom, Finset.disjoint_insert_left]
      exact ⟨hl, fu.mono_right (Finset.subset_insert _ _)⟩
    · rw [Heap.set_dom, Finset.card_insert_of_notMem fresh, hn]

/-- Every positive size occurs even at a single fixed root. -/
theorem chains_size (γ : (model 𝔸).env [.base .loc]) (n : ℕ) :
    ∃ u ∈ (chains (𝔸 := 𝔸)).sat γ, u.dom.card = n + 1 := by
  obtain ⟨u, c, _, s⟩ := away γ.2 ∅ (Finset.notMem_empty _) n
  exact ⟨u, c, s⟩

/-- Precision alone does not give an existential thread-formula
cover. The obstruction is specific to this proof method. -/
theorem chains_no_cover :
    ¬ ∃ (A : sig.Ty) (φ : FmlIn (thr 𝔸) [A, .base .loc]) (U : Assn I [A, .base .loc]),
      φ.assn = liftA T U ∧ (chains (𝔸 := 𝔸)).Entails U.ex := by
  intro cover
  obtain ⟨n, hn⟩ := (cover_iff (chains (𝔸 := 𝔸))).mp cover
  obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
  obtain ⟨u, hu, size⟩ := chains_size (𝔸 := 𝔸) ((), a) n
  have small := hn ((), a) u hu
  omega

end SSA.HavocDerivations.Proofs
