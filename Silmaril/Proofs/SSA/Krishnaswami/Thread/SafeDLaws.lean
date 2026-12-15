module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Alg

variable {W : Type*} [SepAlg W]

/-- Regroup `(a · f) · b` as `(a · b) · f`. -/
private theorem join_xchg {a f af b w : W} (h1 : Join a f af) (h2 : Join af b w) :
    ∃ ab, Join a b ab ∧ Join ab f w := by
  obtain ⟨fb, h3, h4⟩ := join_assoc h1 h2
  exact join_assoc' h4 (join_comm h3)

end Alg

namespace Tree

section Embed

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X Y : Type u}

theorem proof_thrF_ret (x : X) :
    thrF (ret x : Tree S.R X) = (ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
  mapSig_ret _ _ x

theorem proof_thrF_bot : thrF (⊥ : Tree S.R X) = (⊥ : Tree (thrSigF 𝔸 Fml S).R X) :=
  mapSig_bot _ _

theorem proof_thrF_node (a : S.Act) (κ : S.R a → Tree S.R X) :
    thrF (node a κ) =
      node (⟨.inl a.kind, a.arg⟩ : (thrSigF 𝔸 Fml S).Act) fun b => thrF (κ b) :=
  mapSig_node _ _ a κ

theorem proof_thrF_node_mk (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X) :
    thrF (node (⟨k, v⟩ : S.Act) κ) =
      node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun b => thrF (κ b) :=
  proof_thrF_node (⟨k, v⟩ : S.Act) κ

theorem proof_forget_thrF (c : Tree S.R X) :
    forget (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = (thr c : Tree (thrSig 𝔸 S).R X) := by
  refine eq_of_bisim (fun u u' => ∃ c : Tree S.R X,
    u = forget (thrF c : Tree (thrSigF 𝔸 Fml S).R X) ∧ u' = thr c) ?_ ⟨c, rfl, rfl⟩
  rintro u u' ⟨c, rfl, rfl⟩
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · exact Or.inr (Or.inl ⟨by rw [proof_thrF_bot, forget_bot], thr_bot⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, by rw [proof_thrF_ret, forget_ret], thr_ret x⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨(⟨.inl k, v⟩ : (thrSig 𝔸 S).Act),
      fun r => forget (thrF (κ r) : Tree (thrSigF 𝔸 Fml S).R X), fun r => thr (κ r), ?_, ?_,
      fun r => ⟨κ r, rfl, rfl⟩⟩))
    · rw [proof_thrF_node_mk]
      exact forget_node (.inl k) v fun b => thrF (κ b)
    · exact thr_node_mk k v κ

end Embed

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

theorem proof_smul_thrF (π : FinPerm 𝔸) (c : Tree S.R X) :
    π • (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = thrF (π • c) :=
  smul_mapSig (fun _ _ => rfl) (fun _ _ _ => HEq.rfl) π c

theorem proof_thrF_supports {s : Set 𝔸} {c : Tree S.R X} (hs : Supports s c) :
    Supports s (thrF c : Tree (thrSigF 𝔸 Fml S).R X) :=
  fun π hπ => by rw [proof_smul_thrF, hs π hπ]

end Tree

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X] {Y : Type u} [Nominal 𝔸 Y]

section Nodes

variable {R : SafeRelD 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- A clause of `SafeDF` for another kind of node holds of a node. -/
local macro "other_node" : tactic =>
  `(tactic| (intros; first
      | (have h := Tree.node_kind_eq ‹Tree.node _ _ = Tree.node _ _›; cases h; done)
      | exact (Tree.ret_ne_node _ _ _ (Eq.symm ‹Tree.node _ _ = Tree.ret _›)).elim))

theorem proof_safeDF_ret {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ Q D) :
    M.SafeDF sem R Q Sp D (Tree.ret x) p where
  sup := hx
  ret _ e := Tree.ret_inj e ▸ hm
  stop κ e := (Tree.ret_ne_node _ _ κ e).elim
  base _ _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  fork _ _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  join _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  detach _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  newlock _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  acquire _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  release _ κ e := (Tree.ret_ne_node _ _ κ e).elim
  destroy _ κ e := (Tree.ret_ne_node _ _ κ e).elim

theorem proof_safeDF_bot : M.SafeDF sem R Q Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p where
  sup π _ := Tree.smul_bot π
  ret x e := (Tree.bot_ne_ret x e).elim
  stop κ e := (Tree.bot_ne_node _ κ e).elim
  base _ _ κ e := (Tree.bot_ne_node _ κ e).elim
  fork _ _ κ e := (Tree.bot_ne_node _ κ e).elim
  join _ κ e := (Tree.bot_ne_node _ κ e).elim
  detach _ κ e := (Tree.bot_ne_node _ κ e).elim
  newlock _ κ e := (Tree.bot_ne_node _ κ e).elim
  acquire _ κ e := (Tree.bot_ne_node _ κ e).elim
  release _ κ e := (Tree.bot_ne_node _ κ e).elim
  destroy _ κ e := (Tree.bot_ne_node _ κ e).elim

theorem proof_safeDF_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2)) :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  intro k' v' κ' e
  obtain rfl : k = k' := Sum.inl.inj (Tree.node_kind_eq e)
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
  exact h

theorem proof_safeDF_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp D) :
    M.SafeDF sem R Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · exact fun _ _ => hm

theorem proof_safeDF_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem P) {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      R (fun _ => ∅) (fun _ => sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp') :
    M.SafeDF sem R Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · intro P' Qf' κ' e
    obtain ⟨hv, rfl⟩ := Tree.node_mk_inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show ((P, Qf) : Fml × Fml) = (P', Qf') from hv)
    exact ⟨hP, pc, pp, hpc, hj, h⟩

theorem proof_safeDF_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, h⟩

theorem proof_safeDF_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : R Q Sp D (κ PUnit.unit) p₀) :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, he, h⟩

theorem proof_safeDF_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      R Q Sp (insert ℓ D) (κ ℓ) p') :
    M.SafeDF sem R Q Sp D
      (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · intro Rf' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨hP, pR, p₀, hm, hj, h⟩

theorem proof_safeDF_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      R Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, hh, hj, h⟩

theorem proof_safeDF_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' → R Q Sp D (κ PUnit.unit) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩

theorem proof_safeDF_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Rf, p₀, hj, h⟩

theorem proof_safeD_ret {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ Q D) :
    M.SafeD sem Q Sp D (Tree.ret x) p :=
  SafeD.fold (proof_safeDF_ret hx hm)

end Nodes

theorem SafeDF.proof_node_map {R₀ : SafeRelD 𝔸 S W Fml X} {R : SafeRelD 𝔸 S W Fml Y}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : M.SafeDF sem R₀ Q Sp D (Tree.node a κ) p)
    (hstop : p ∈ Sp D → p ∈ Sp' D)
    (hmain : ∀ D' r p', D ⊆ D' → R₀ Q Sp D' (κ r) p' → R Q' Sp' D' (κ' r) p')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ => ∅) (fun _ => sem Qf) D' (κ r) p' →
      R (fun _ => ∅) (fun _ => sem Qf) D' (κ' r) p') :
    M.SafeDF sem R Q' Sp' D (Tree.node a κ') p := by
  obtain ⟨k, v⟩ := a
  rcases k with k | k
  · refine proof_safeDF_base hsup fun g w hw => ?_
    obtain ⟨hnf, hst⟩ := hF.base k v κ rfl g w hw
    refine ⟨hnf, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs hd
    exact ⟨h', hj', hmain _ b _ (Finset.subset_union_left.trans Finset.subset_union_left) hr⟩
  · cases k with
    | fork =>
      obtain ⟨P, Qf⟩ : Fml × Fml := v
      obtain ⟨hP, pc, pp, hpc, hj, h⟩ := hF.fork P Qf κ rfl
      exact proof_safeDF_fork hsup hP hpc hj fun a ha =>
        ⟨hchild _ _ _ Qf (Finset.subset_insert a D) (h a ha).1, fun pp' hpp =>
          hmain _ _ _ (Finset.subset_insert a D) ((h a ha).2 pp' hpp)⟩
    | stop => exact proof_safeDF_stop hsup (hstop (hF.stop κ rfl))
    | join =>
      obtain ⟨Qf, p₀, hj, h⟩ := hF.join v κ rfl
      exact proof_safeDF_join hsup hj fun pq hpq p' hp' =>
        hmain _ _ _ Finset.subset_union_left (h pq hpq p' hp')
    | detach =>
      obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach v κ rfl
      exact proof_safeDF_detach hsup hj he (hmain _ _ _ subset_rfl h)
    | newlock =>
      obtain ⟨hP, pR, p₀, hm, hj, h⟩ := hF.newlock v κ rfl
      exact proof_safeDF_newlock hsup hP hm hj fun ℓ hl p' hp' =>
        hmain _ _ _ (Finset.subset_insert ℓ D) (h ℓ hl p' hp')
    | acquire =>
      obtain ⟨cl, p₀, hh, hj, h⟩ := hF.acquire v κ rfl
      exact proof_safeDF_acquire hsup hh hj fun pR hpR p₁ p' h1 h2 =>
        hmain _ _ _ Finset.subset_union_left (h pR hpR p₁ p' h1 h2)
    | release =>
      obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', h⟩ := hF.release v κ rfl
      exact proof_safeDF_release hsup hh hj hm hj' fun p' hp' =>
        hmain _ _ _ subset_rfl (h p' hp')
    | destroy =>
      obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy v κ rfl
      exact proof_safeDF_destroy hsup hj fun pR hpR p' hp' =>
        hmain _ _ _ Finset.subset_union_left (h pR hpR p' hp')

theorem SafeD.proof_conseq {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem Q Sp D c p) (hQ : ∀ D, Q D ⊆ Q' D) (hS : ∀ D, Sp D ⊆ Sp' D) :
    M.SafeD sem Q' Sp' D c p := by
  refine ⟨fun Q' Sp' D c p => M.SafeD sem Q' Sp' D c p ∨
    ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)),
      (∀ D, Q D ⊆ Q' D) ∧ (∀ D, Sp D ⊆ Sp' D) ∧ M.SafeD sem Q Sp D c p,
    Or.inr ⟨Q, Sp, hQ, hS, hs⟩, ?_⟩
  rintro Q' Sp' D c p (hs | ⟨Q, Sp, hQ, hS, hs⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ h => Or.inl h
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · exact proof_safeDF_bot
    · exact proof_safeDF_ret hs.supports (hQ D (hs.unfold.ret x rfl))
    · exact hs.unfold.proof_node_map hs.supports (fun h => hS D h)
        (fun _ _ _ _ h => Or.inr ⟨Q, Sp, hQ, hS, h⟩) (fun _ _ _ _ _ h => Or.inl h)

theorem SafeD.proof_bind {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeD sem Q Sp D c p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q D' → M.SafeD sem Q' Sp D' (d x) p') :
    M.SafeD sem Q' Sp D (Tree.bind c d) p := by
  refine ⟨fun Q' Sp D' t k => M.SafeD sem Q' Sp D' t k ∨
    ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (c : Tree (thrSigF 𝔸 Fml S).R X),
      t = Tree.bind c d ∧ D ⊆ D' ∧ M.SafeD sem Q Sp D' c k ∧
      ∀ D'' x p', D ⊆ D'' →
        Supports (↑D'' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
        (x, p') ∈ Q D'' → M.SafeD sem Q' Sp D'' (d x) p',
    Or.inr ⟨Q, c, rfl, subset_rfl, hc, hk⟩, ?_⟩
  rintro Q' Sp D' t k (hs | ⟨Q, c, rfl, hDD, hc, hk⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ h => Or.inl h
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind]
      exact proof_safeDF_bot
    · rw [Tree.ret_bind]
      exact (hk D' x k hDD hc.supports (hc.unfold.ret x rfl)).unfold.mono
        fun _ _ _ _ _ h => Or.inl h
    · have hsup := Tree.supports_bind hc.supports hd
      rw [← Finset.coe_union, Tree.bind_node] at hsup
      rw [Tree.bind_node]
      exact hc.unfold.proof_node_map
        (supports_mono (Finset.union_subset subset_rfl (hsd.trans hDD)) hsup) id
        (fun D'' r p' hD h => Or.inr ⟨Q, κ r, rfl, hDD.trans hD, h, hk⟩)
        (fun D'' r p' Qf hD h => Or.inr ⟨fun _ => ∅, κ r, rfl, hDD.trans hD, h,
          fun _ _ _ _ _ hm => False.elim hm⟩)

theorem SafeDF.proof_frame {R R' : SafeRelD 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p f pf : Part 𝔸 W Fml} (hF : M.SafeDF sem R Q Sp D c p) (hj : Join p f pf)
    (hmain : ∀ D' c' p' pf', Join p' f pf' → R Q Sp D' c' p' →
      R' (framePostD Q f) (frameStopD Sp f) D' c' pf')
    (hchild : ∀ (Qf : Fml) D' c' p',
      R (fun _ => ∅) (fun _ => sem Qf) D' c' p' → R' (fun _ => ∅) (fun _ => sem Qf) D' c' p') :
    M.SafeDF sem R' (framePostD Q f) (frameStopD Sp f) D c pf where
  sup := hF.sup
  ret x e := ⟨p, hj, hF.ret x e⟩
  stop κ e := ⟨p, hj, hF.stop κ e⟩
  base k' v κ e g w hw := by
    obtain ⟨g₁, hg₁, hw₁⟩ := join_assoc hj.1 hw
    obtain ⟨hnf, hst⟩ := hF.base k' v κ e g₁ w hw₁
    refine ⟨hnf, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs hd
    obtain ⟨h'', h1, h2⟩ := join_assoc' hj' hg₁
    exact ⟨h'', h2, hmain _ _ (h', p.2) _ ⟨h1, hj.2⟩ hr⟩
  fork P Qf κ e := by
    obtain ⟨hP, pc, pp, hpc, hj₀, hh⟩ := hF.fork P Qf κ e
    obtain ⟨ppf, h1, h2⟩ := join_assoc hj₀ hj
    refine ⟨hP, pc, ppf, hpc, h2, fun a ha => ⟨hchild Qf _ _ _ (hh a ha).1, fun pp' hpp => ?_⟩⟩
    obtain ⟨pp'', h3, h4⟩ := join_xchg h1 hpp
    exact hmain _ _ _ _ h4 ((hh a ha).2 pp'' h3)
  join a κ e := by
    obtain ⟨Qf, p₀, hj₀, hh⟩ := hF.join a κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    refine ⟨Qf, p₀f, h2, fun pq hpq p' hp' => ?_⟩
    obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
    exact hmain _ _ _ _ h4 (hh pq hpq p'' h3)
  detach a κ e := by
    obtain ⟨Qf, p₀, hj₀, he, hh⟩ := hF.detach a κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    exact ⟨Qf, p₀f, h2, he, hmain _ _ _ _ h1 hh⟩
  newlock Rf κ e := by
    obtain ⟨hP, pR, p₀, hm, hj₀, hh⟩ := hF.newlock Rf κ e
    obtain ⟨p₀f, h1, h2⟩ := join_assoc hj₀ hj
    refine ⟨hP, pR, p₀f, hm, h2, fun ℓ hl p' hp' => ?_⟩
    obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
    exact hmain _ _ _ _ h4 (hh ℓ hl p'' h3)
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, hh, hj₀, hc⟩ := hF.acquire ℓ κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    refine ⟨cl, p₀f, hh, h2, fun pR hpR p₁' p' hp₁ hp' => ?_⟩
    obtain ⟨p₁, h3, h4⟩ := join_xchg h1 hp₁
    obtain ⟨p'', h5, h6⟩ := join_xchg h4 hp'
    exact hmain _ _ _ _ h6 (hc pR hpR p₁ p'' h3 h5)
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, hh, hj₀, hm, hj₁, hc⟩ := hF.release ℓ κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    obtain ⟨p₁f, h3, h4⟩ := join_assoc hj₁ h1
    refine ⟨cl, p₀f, pR, p₁f, hh, h2, hm, h4, fun p' hp' => ?_⟩
    obtain ⟨p'', h5, h6⟩ := join_xchg h3 hp'
    exact hmain _ _ _ _ h6 (hc p'' h5)
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj₀, hh⟩ := hF.destroy ℓ κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    refine ⟨Rf, p₀f, h2, fun pR hpR p' hp' => ?_⟩
    obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
    exact hmain _ _ _ _ h4 (hh pR hpR p'' h3)

theorem SafeD.proof_frame {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p f pf : Part 𝔸 W Fml} (hs : M.SafeD sem Q Sp D c p) (hj : Join p f pf) :
    M.SafeD sem (framePostD Q f) (frameStopD Sp f) D c pf := by
  refine ⟨fun Q' Sp' D c k => M.SafeD sem Q' Sp' D c k ∨
    ∃ (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (h : Part 𝔸 W Fml), Q' = framePostD Q f ∧ Sp' = frameStopD Sp f ∧ Join h f k ∧
      M.SafeD sem Q Sp D c h,
    Or.inr ⟨Q, Sp, p, rfl, rfl, hj, hs⟩, ?_⟩
  rintro Q' Sp' D c k (hs | ⟨Q, Sp, h, rfl, rfl, hj, hs⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ h => Or.inl h
  · exact hs.unfold.proof_frame hj (fun _ _ p' _ hj' h => Or.inr ⟨Q, Sp, p', rfl, rfl, hj', h⟩)
      (fun _ _ _ _ h => Or.inl h)

theorem SafeD.proof_dagger {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p) ∈ J D → M.SafeD sem (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.SafeD sem Q Sp D (Tree.dagger c x) p := by
  let res : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X) → Tree (thrSigF 𝔸 Fml S).R Y := fun e =>
    Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))
  -- the rest of a round, then the loop: of the thread of the loop, or of a child
  let R : SafeRelD 𝔸 S W Fml Y := fun Q' Sp' D t k =>
    ∃ e, t = res e ∧ sc ⊆ D ∧
      ((Q = Q' ∧ Sp = Sp' ∧ M.SafeD sem (fun D => sumPost (Q D) (J D)) Sp D e k) ∨
        M.SafeD sem (fun _ => ∅) Sp' D e k)
  have hres : FunSupports (↑sc : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c)) := hcs.resume
  -- a node of a round
  have hnode : ∀ (Q₀ : Finset 𝔸 → Set ((Y ⊕ X) × Part 𝔸 W Fml)) Q' Sp' D
      (a : (thrSigF 𝔸 Fml S).Act)
      (κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) k,
      sc ⊆ D → M.SafeD sem Q₀ Sp' D (Tree.node a κ) k →
      (∀ D' r p', D ⊆ D' → M.SafeD sem Q₀ Sp' D' (κ r) p' → R Q' Sp' D' (res (κ r)) p') →
      M.SafeDF sem R Q' Sp' D (res (Tree.node a κ)) k := by
    intro Q₀ Q' Sp' D a κ k hscD he hmain
    have hsup := Tree.supports_bind he.supports hres
    rw [← Finset.coe_union, Tree.bind_node] at hsup
    show M.SafeDF sem R Q' Sp' D (Tree.bind (Tree.node a κ) _) k
    rw [Tree.bind_node]
    exact he.unfold.proof_node_map (supports_mono (Finset.union_subset subset_rfl hscD) hsup) id hmain
      fun D' r p' Qf hD h => ⟨κ r, rfl, hscD.trans hD, Or.inr h⟩
  -- a round of a child
  have hchild : ∀ Q' Sp' D e k, sc ⊆ D → M.SafeD sem (fun _ => ∅) Sp' D e k →
      M.SafeDF sem R Q' Sp' D (res e) k := by
    intro Q' Sp' D e k hscD he
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · show M.SafeDF sem R Q' Sp' D (Tree.bind ⊥ _) k
      rw [Tree.bot_bind]
      exact proof_safeDF_bot
    · exact False.elim (he.unfold.ret z rfl)
    · exact hnode _ Q' Sp' D a κ k hscD he fun D' r p' hD h =>
        ⟨κ r, rfl, hscD.trans hD, Or.inr h⟩
  -- a round that does not go back to the loop at once
  have aux : ∀ D e k, sc ⊆ D →
      M.SafeD sem (fun D => sumPost (Q D) (J D)) Sp D e k →
      (∀ x', e ≠ Tree.ret (Sum.inr x')) → M.SafeDF sem R Q Sp D (res e) k := by
    intro D e k hscD he hne
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · show M.SafeDF sem R Q Sp D (Tree.bind ⊥ _) k
      rw [Tree.bot_bind]
      exact proof_safeDF_bot
    · cases z with
      | inl y =>
        show M.SafeDF sem R Q Sp D (Tree.bind (Tree.ret (Sum.inl y)) _) k
        rw [Tree.ret_bind]
        exact proof_safeDF_ret (supports_ret_inl.1 he.supports) (he.unfold.ret _ rfl)
      | inr x' => exact (hne x' rfl).elim
    · exact hnode _ Q Sp D a κ k hscD he fun D' r p' hD h =>
        ⟨κ r, rfl, hscD.trans hD, Or.inl ⟨rfl, rfl, h⟩⟩
  refine ⟨R, ⟨Tree.ret (Sum.inr x),
    (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm, hsc,
    Or.inl ⟨rfl, rfl, proof_safeD_ret (supports_ret_inr.2 hx) hm⟩⟩, ?_⟩
  rintro Q' Sp' D t k ⟨e, rfl, hscD, (⟨rfl, rfl, he⟩ | he)⟩
  · by_cases hne : ∀ x', e ≠ Tree.ret (Sum.inr x')
    · exact aux D e k hscD he hne
    · obtain ⟨x', rfl⟩ : ∃ x', e = Tree.ret (Sum.inr x') := by
        by_contra hcon
        exact hne fun x' e' => hcon ⟨x', e'⟩
      have e0 : res (Tree.ret (Sum.inr x')) = Tree.dagger c x' := Tree.ret_bind _ _
      have hx' : Supports (↑D : Set 𝔸) (Tree.ret x' : Tree (thrSigF 𝔸 Fml S).R X) :=
        supports_ret_inr.1 he.supports
      have hm' : (x', k) ∈ J D := he.unfold.ret _ rfl
      by_cases hb : Tree.dagger c x' = ⊥
      · rw [e0, hb]
        exact proof_safeDF_bot
      · obtain ⟨x'', hsil, hnr, heq⟩ := Tree.dagger_ne_bot hb
        have hinv : ∀ {x₁ x₂ : X}, Tree.Silent c x₁ x₂ →
            Supports (↑D : Set 𝔸) (Tree.ret x₁ : Tree (thrSigF 𝔸 Fml S).R X) → (x₁, k) ∈ J D →
            Supports (↑D : Set 𝔸) (Tree.ret x₂ : Tree (thrSigF 𝔸 Fml S).R X) ∧ (x₂, k) ∈ J D := by
          intro x₁ x₂ hs
          induction hs with
          | refl x => exact fun h1 h2 => ⟨h1, h2⟩
          | step h1 _ ih =>
            intro hs1 hm1
            have := hc D _ k hscD hs1 hm1
            rw [h1] at this
            exact ih (supports_ret_inr.1 this.supports) (this.unfold.ret _ rfl)
        obtain ⟨hx'', hm''⟩ := hinv hsil hx' hm'
        rw [e0, heq, Tree.dagger_fix]
        exact aux D (c x'') k hscD (hc D x'' k hscD hx'' hm'') hnr
  · exact hchild Q' Sp' D e k hscD he

theorem Safe.proof_safeD {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} (hs : M.Safe {emp} D c h Q) (τ : Tok 𝔸 Fml) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) :
    M.SafeD sem (fun D' => {y | y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) Sp D
      (Tree.thrF c) ((h, τ) : Part 𝔸 W Fml) := by
  refine ⟨fun Q' Sp' D' c' p' => ∃ (c : Tree S.R X) (h : W),
      Q' = (fun D' => {y | y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) ∧ Sp' = Sp ∧
      c' = Tree.thrF c ∧ p' = (h, τ) ∧ M.Safe {emp} D' c h Q,
    ⟨c, h, rfl, rfl, rfl, rfl, hs⟩, ?_⟩
  rintro _ _ D _ _ ⟨c, h, rfl, rfl, rfl, rfl, hs⟩
  have hsup := Tree.proof_thrF_supports (𝔸 := 𝔸) (Fml := Fml) hs.supports
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · rw [Tree.proof_thrF_bot]
    exact proof_safeDF_bot
  · rw [Tree.proof_thrF_ret] at hsup ⊢
    exact proof_safeDF_ret hsup ⟨rfl, hs.ret_mem⟩
  · rw [Tree.proof_thrF_node_mk] at hsup ⊢
    refine proof_safeDF_base hsup fun g w hj => ?_
    obtain ⟨hnf, hst⟩ := hs.unfold.2.2 emp h g w rfl (join_emp h) hj
    refine ⟨hnf _ κ rfl, fun B b w' hstep hd => ?_⟩
    obtain ⟨O₁, hO, hmem, hsub, hdis⟩ := hstep
    obtain ⟨h', s', hs', hI, hj', hg', hr⟩ := hst B (supp (b, w')) (κ b) w'
      ⟨⟨k, v⟩, κ, O₁, b, rfl, hO, hmem, hsub, ⟨D, hs.supports, hd⟩, hdis, rfl, rfl⟩ hd
    obtain rfl : s' = emp := hI
    obtain rfl := join_func (join_emp h') hj'
    exact ⟨h', hg', κ b, h', rfl, rfl, rfl, rfl, hr⟩

end Machine

end SSA
