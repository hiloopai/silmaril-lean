module

public import Silmaril.SSA.Krishnaswami.Thread.SafeLaws.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeLaws.lean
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

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {X : Type u} [Nominal 𝔸 X] {Y : Type u} [Nominal 𝔸 Y]

section Nodes

variable {R : SafeRel 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- A clause of `SafeTF` for another kind of node holds of a node. -/
local macro "other_node" : tactic =>
  `(tactic| (intros; first
      | (have h := Tree.node_kind_eq ‹Tree.node _ _ = Tree.node _ _›; cases h; done)
      | exact (Tree.ret_ne_node _ _ _ (Eq.symm ‹Tree.node _ _ = Tree.ret _›)).elim
      | exact (Tree.bot_ne_node _ _ (Eq.symm ‹Tree.node _ _ = ⊥›)).elim))

theorem proof_safeTF_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  intro k' v' κ' e
  obtain rfl : k = k' := Sum.inl.inj (Tree.node_kind_eq e)
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
  exact h

theorem proof_safeTF_stop {κ : (thrSig 𝔸 S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    (hm : p ∈ Sp O D) :
    M.SafeTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · exact fun _ _ => hm

theorem proof_safeTF_fork {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {pc pp : Part 𝔸 W Fml} (hQ : supp Qf ⊆ D) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (h : ∀ a ∉ D,
      R (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp' m O) :
    M.SafeTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro κ' e
    obtain ⟨-, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, pc, pp, hQ, hj, hn, h⟩

theorem proof_safeTF_join {a : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (hb : tot → Below (lvl Qf) m O)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, hb, h⟩

theorem proof_safeTF_detach {a : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : R Q Sp D (κ PUnit.unit) p₀ m O) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, he, h⟩

theorem proof_safeTF_newlock {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    {Rf : Fml} {pR p₀ : Part 𝔸 W Fml} (hR : supp Rf ⊆ D) (hm : pR ∈ sem Rf)
    (hj : Join pR p₀ p) (hn : tot → NoHeld pR)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      R Q Sp (insert ℓ D) (κ ℓ) p' m O) :
    M.SafeTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro κ' e
    obtain ⟨-, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Rf, pR, p₀, hR, hm, hj, hn, h⟩

theorem proof_safeTF_acquire {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p) (hb : tot → Below (lvl cl.fml) m O)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, hh, hj, hb, h⟩

theorem proof_safeTF_release {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (hn : tot → NoHeld pR)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      R Q Sp D (κ PUnit.unit) p' m (O.erase (lvl cl.fml))) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩

theorem proof_safeTF_destroy {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m O) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Rf, p₀, hj, h⟩

end Nodes

theorem SafeTF.proof_node_map {R₀ : SafeRel 𝔸 S W Fml X} {R : SafeRel 𝔸 S W Fml Y}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    {κ' : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : M.SafeTF tot sem lvl R₀ Q Sp D (Tree.node a κ) p m O)
    (hstop : p ∈ Sp O D → p ∈ Sp' O D)
    (hmain : ∀ D' r p' O', D ⊆ D' → R₀ Q Sp D' (κ r) p' m O' → R Q' Sp' D' (κ' r) p' m O')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ _ => ∅) (stopPost tot sem Qf) D' (κ r) p' (lvl Qf) ∅ →
      R (fun _ _ => ∅) (stopPost tot sem Qf) D' (κ' r) p' (lvl Qf) ∅) :
    M.SafeTF tot sem lvl R Q' Sp' D (Tree.node a κ') p m O := by
  obtain ⟨k, v⟩ := a
  rcases k with k | k
  · refine proof_safeTF_base hsup fun g w hw => ?_
    obtain ⟨hnf, hne, hst⟩ := hF.base k v κ rfl g w hw
    refine ⟨hnf, hne, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs hd
    exact ⟨h', hj', hmain _ b _ _ (Finset.subset_union_left.trans Finset.subset_union_left) hr⟩
  · cases k with
    | fork =>
      obtain ⟨Qf, pc, pp, hQ, hj, hn, h⟩ := hF.fork κ rfl
      exact proof_safeTF_fork hsup hQ hj hn fun a ha =>
        ⟨hchild _ _ _ Qf (Finset.subset_insert a D) (h a ha).1, fun pp' hpp =>
          hmain _ _ _ _ (Finset.subset_insert a D) ((h a ha).2 pp' hpp)⟩
    | stop => exact proof_safeTF_stop hsup (hstop (hF.stop κ rfl))
    | join =>
      obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join v κ rfl
      exact proof_safeTF_join hsup hj hb fun pq hpq p' hp' =>
        hmain _ _ _ _ Finset.subset_union_left (h pq hpq p' hp')
    | detach =>
      obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach v κ rfl
      exact proof_safeTF_detach hsup hj he (hmain _ _ _ _ subset_rfl h)
    | newlock =>
      obtain ⟨Rf, pR, p₀, hR, hm, hj, hn, h⟩ := hF.newlock κ rfl
      exact proof_safeTF_newlock hsup hR hm hj hn fun ℓ hl p' hp' =>
        hmain _ _ _ _ (Finset.subset_insert ℓ D) (h ℓ hl p' hp')
    | acquire =>
      obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire v κ rfl
      exact proof_safeTF_acquire hsup hh hj hb fun pR hpR p₁ p' h1 h2 =>
        hmain _ _ _ _ Finset.subset_union_left (h pR hpR p₁ p' h1 h2)
    | release =>
      obtain ⟨cl, p₀, pR, p₁, hh, hj, hm, hj', hn, h⟩ := hF.release v κ rfl
      exact proof_safeTF_release hsup hh hj hm hj' hn fun p' hp' =>
        hmain _ _ _ _ subset_rfl (h p' hp')
    | destroy =>
      obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy v κ rfl
      exact proof_safeTF_destroy hsup hj fun pR hpR p' hp' =>
        hmain _ _ _ _ Finset.subset_union_left (h pR hpR p' hp')

theorem SafeT.proof_conseq {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeT tot sem lvl Q Sp D c p m O) (hQ : ∀ O D, Q O D ⊆ Q' O D)
    (hS : ∀ O D, Sp O D ⊆ Sp' O D) : M.SafeT tot sem lvl Q' Sp' D c p m O := by
  refine ⟨fun Q' Sp' D c p m O => M.SafeT tot sem lvl Q' Sp' D c p m O ∨
    ∃ Q Sp, (∀ O D, Q O D ⊆ Q' O D) ∧ (∀ O D, Sp O D ⊆ Sp' O D) ∧
      M.SafeT tot sem lvl Q Sp D c p m O,
    Or.inr ⟨Q, Sp, hQ, hS, hs⟩, ?_⟩
  rintro Q' Sp' D c p m O (hs | ⟨Q, Sp, hQ, hS, hs⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ _ _ h => Or.inl h
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · exact safeTF_bot (hs.unfold.bot rfl)
    · exact safeTF_ret hs.supports (hQ O D (hs.unfold.ret x rfl))
    · exact hs.unfold.proof_node_map hs.supports (fun h => hS O D h)
        (fun _ _ _ _ _ h => Or.inr ⟨Q, Sp, hQ, hS, h⟩) (fun _ _ _ _ _ h => Or.inl h)

theorem SafeTot.proof_conseq {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) (hQ : ∀ O D, Q O D ⊆ Q' O D)
    (hS : ∀ O D, Sp O D ⊆ Sp' O D) : M.SafeTot tot sem lvl Q' Sp' D c p m O := by
  refine SafeTot.induction (P := fun Q Sp D c p m O => ∀ (Q' : PostT 𝔸 W Fml X)
    (Sp' : PostP 𝔸 W Fml), (∀ O D, Q O D ⊆ Q' O D) → (∀ O D, Sp O D ⊆ Sp' O D) →
      M.SafeTot tot sem lvl Q' Sp' D c p m O) ?_ hs Q' Sp' hQ hS
  intro Q Sp D c p m O hF Q' Sp' hQ hS
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact SafeTot.fold (safeTF_bot (hF.bot rfl))
  · exact safeTot_ret hF.sup (hQ O D (hF.ret x rfl))
  · exact SafeTot.fold (hF.proof_node_map hF.sup (fun h => hS O D h)
      (fun _ _ _ _ _ h => h.2 Q' Sp' hQ hS) (fun _ _ _ _ _ h => h.1))

theorem SafeT.proof_bind {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {d : X → Tree (thrSig 𝔸 S).R Y}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ} {Q : PostT 𝔸 W Fml X}
    {Q' : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeT tot sem lvl Q Sp D c p m O)
    (hk : ∀ O' D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p') ∈ Q O' D' → M.SafeT tot sem lvl Q' Sp D' (d x) p' m O') :
    M.SafeT tot sem lvl Q' Sp D (Tree.bind c d) p m O := by
  refine ⟨fun Q' Sp D' t k m O => M.SafeT tot sem lvl Q' Sp D' t k m O ∨
    ∃ (Q : PostT 𝔸 W Fml X) (c : Tree (thrSig 𝔸 S).R X),
      t = Tree.bind c d ∧ D ⊆ D' ∧ M.SafeT tot sem lvl Q Sp D' c k m O ∧
      ∀ O' D'' x p', D ⊆ D'' →
        Supports (↑D'' : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
        (x, p') ∈ Q O' D'' → M.SafeT tot sem lvl Q' Sp D'' (d x) p' m O',
    Or.inr ⟨Q, c, rfl, subset_rfl, hc, hk⟩, ?_⟩
  rintro Q' Sp D' t k m O (hs | ⟨Q, c, rfl, hDD, hc, hk⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ _ _ h => Or.inl h
  · rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · rw [Tree.bot_bind]
      exact safeTF_bot (hc.unfold.bot rfl)
    · rw [Tree.ret_bind]
      exact (hk O D' x k hDD hc.supports (hc.unfold.ret x rfl)).unfold.mono
        fun _ _ _ _ _ _ _ h => Or.inl h
    · have hsup := Tree.supports_bind hc.supports hd
      rw [← Finset.coe_union, Tree.bind_node] at hsup
      rw [Tree.bind_node]
      exact hc.unfold.proof_node_map
        (supports_mono (Finset.union_subset subset_rfl (hsd.trans hDD)) hsup) id
        (fun D'' r p' O' hD h => Or.inr ⟨Q, κ r, rfl, hDD.trans hD, h, hk⟩)
        (fun D'' r p' Qf hD h => Or.inr ⟨fun _ _ => ∅, κ r, rfl, hDD.trans hD, h,
          fun _ _ _ _ _ _ hm => False.elim hm⟩)

theorem SafeTot.proof_bind {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X}
    {d : X → Tree (thrSig 𝔸 S).R Y} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeTot tot sem lvl Q Sp D c p m O)
    (hk : ∀ O' D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p') ∈ Q O' D' → M.SafeTot tot sem lvl Q' Sp D' (d x) p' m O') :
    M.SafeTot tot sem lvl Q' Sp D (Tree.bind c d) p m O := by
  refine SafeTot.induction (P := fun Q Sp D c p m O => ∀ Q' : PostT 𝔸 W Fml Y, sd ⊆ D →
    (∀ O' D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p') ∈ Q O' D' → M.SafeTot tot sem lvl Q' Sp D' (d x) p' m O') →
    M.SafeTot tot sem lvl Q' Sp D (Tree.bind c d) p m O) ?_ hc Q' hsd hk
  intro Q Sp D c p m O hF Q' hsd hk
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.bot_bind]
    exact SafeTot.fold (safeTF_bot (hF.bot rfl))
  · rw [Tree.ret_bind]
    exact hk O D x p subset_rfl hF.sup (hF.ret x rfl)
  · have hsup := Tree.supports_bind hF.sup hd
    rw [← Finset.coe_union, Tree.bind_node] at hsup
    rw [Tree.bind_node]
    exact SafeTot.fold (hF.proof_node_map
      (supports_mono (Finset.union_subset subset_rfl hsd) hsup) id
      (fun D' r p' O' hD h => h.2 Q' (hsd.trans hD) fun O'' D'' x p'' hD' =>
        hk O'' D'' x p'' (hD.trans hD'))
      (fun D' r p' Qf hD h => h.2 (fun _ _ => ∅) (hsd.trans hD)
        fun _ _ _ _ _ _ hm => False.elim hm))

theorem SafeTF.proof_frame {R R' : SafeRel 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hF : M.SafeTF tot sem lvl R Q Sp D c p m O) (hj : Join p f pf)
    (hmain : ∀ D' c' p' pf' O', Join p' f pf' → R Q Sp D' c' p' m O' →
      R' (framePostT Q f) (frameStop Sp f) D' c' pf' m O')
    (hchild : ∀ (Qf : Fml) D' c' p',
      R (fun _ _ => ∅) (stopPost tot sem Qf) D' c' p' (lvl Qf) ∅ →
      R' (fun _ _ => ∅) (stopPost tot sem Qf) D' c' p' (lvl Qf) ∅) :
    M.SafeTF tot sem lvl R' (framePostT Q f) (frameStop Sp f) D c pf m O where
  sup := hF.sup
  bot := hF.bot
  ret x e := ⟨p, hj, hF.ret x e⟩
  stop κ e := ⟨p, hj, hF.stop κ e⟩
  base k' v κ e g w hw := by
    obtain ⟨g₁, hg₁, hw₁⟩ := join_assoc hj.1 hw
    obtain ⟨hnf, hne, hst⟩ := hF.base k' v κ e g₁ w hw₁
    refine ⟨hnf, hne, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs hd
    obtain ⟨h'', h1, h2⟩ := join_assoc' hj' hg₁
    exact ⟨h'', h2, hmain _ _ (h', p.2) _ _ ⟨h1, hj.2⟩ hr⟩
  fork κ e := by
    obtain ⟨Qf, pc, pp, hQ, hj₀, hn, hh⟩ := hF.fork κ e
    obtain ⟨ppf, h1, h2⟩ := join_assoc hj₀ hj
    refine ⟨Qf, pc, ppf, hQ, h2, hn, fun a ha => ⟨hchild Qf _ _ _ (hh a ha).1, fun pp' hpp => ?_⟩⟩
    obtain ⟨pp'', h3, h4⟩ := join_xchg h1 hpp
    exact hmain _ _ _ _ _ h4 ((hh a ha).2 pp'' h3)
  join a κ e := by
    obtain ⟨Qf, p₀, hj₀, hb, hh⟩ := hF.join a κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    refine ⟨Qf, p₀f, h2, hb, fun pq hpq p' hp' => ?_⟩
    obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
    exact hmain _ _ _ _ _ h4 (hh pq hpq p'' h3)
  detach a κ e := by
    obtain ⟨Qf, p₀, hj₀, he, hh⟩ := hF.detach a κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    exact ⟨Qf, p₀f, h2, he, hmain _ _ _ _ _ h1 hh⟩
  newlock κ e := by
    obtain ⟨Rf, pR, p₀, hR, hm, hj₀, hn, hh⟩ := hF.newlock κ e
    obtain ⟨p₀f, h1, h2⟩ := join_assoc hj₀ hj
    refine ⟨Rf, pR, p₀f, hR, hm, h2, hn, fun ℓ hl p' hp' => ?_⟩
    obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
    exact hmain _ _ _ _ _ h4 (hh ℓ hl p'' h3)
  acquire ℓ κ e := by
    obtain ⟨cl, p₀, hh, hj₀, hb, hc⟩ := hF.acquire ℓ κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    refine ⟨cl, p₀f, hh, h2, hb, fun pR hpR p₁' p' hp₁ hp' => ?_⟩
    obtain ⟨p₁, h3, h4⟩ := join_xchg h1 hp₁
    obtain ⟨p'', h5, h6⟩ := join_xchg h4 hp'
    exact hmain _ _ _ _ _ h6 (hc pR hpR p₁ p'' h3 h5)
  release ℓ κ e := by
    obtain ⟨cl, p₀, pR, p₁, hh, hj₀, hm, hj₁, hn, hc⟩ := hF.release ℓ κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    obtain ⟨p₁f, h3, h4⟩ := join_assoc hj₁ h1
    refine ⟨cl, p₀f, pR, p₁f, hh, h2, hm, h4, hn, fun p' hp' => ?_⟩
    obtain ⟨p'', h5, h6⟩ := join_xchg h3 hp'
    exact hmain _ _ _ _ _ h6 (hc p'' h5)
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj₀, hh⟩ := hF.destroy ℓ κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    refine ⟨Rf, p₀f, h2, fun pR hpR p' hp' => ?_⟩
    obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
    exact hmain _ _ _ _ _ h4 (hh pR hpR p'' h3)

theorem SafeT.proof_frame {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeT tot sem lvl Q Sp D c p m O) (hj : Join p f pf) :
    M.SafeT tot sem lvl (framePostT Q f) (frameStop Sp f) D c pf m O := by
  refine ⟨fun Q' Sp' D c k m O => M.SafeT tot sem lvl Q' Sp' D c k m O ∨
    ∃ Q Sp h, Q' = framePostT Q f ∧ Sp' = frameStop Sp f ∧ Join h f k ∧
      M.SafeT tot sem lvl Q Sp D c h m O,
    Or.inr ⟨Q, Sp, p, rfl, rfl, hj, hs⟩, ?_⟩
  rintro Q' Sp' D c k m O (hs | ⟨Q, Sp, h, rfl, rfl, hj, hs⟩)
  · exact hs.unfold.mono fun _ _ _ _ _ _ _ h => Or.inl h
  · exact hs.unfold.proof_frame hj (fun _ _ p' _ _ hj' h => Or.inr ⟨Q, Sp, p', rfl, rfl, hj', h⟩)
      (fun _ _ _ _ h => Or.inl h)

theorem SafeTot.proof_frame {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) (hj : Join p f pf) :
    M.SafeTot tot sem lvl (framePostT Q f) (frameStop Sp f) D c pf m O := by
  refine SafeTot.induction (P := fun Q Sp D c p m O => ∀ pf, Join p f pf →
    M.SafeTot tot sem lvl (framePostT Q f) (frameStop Sp f) D c pf m O) ?_ hs pf hj
  intro Q Sp D c p m O hF pf hj
  exact SafeTot.fold (hF.proof_frame hj (fun _ _ _ _ _ hj' h => h.2 _ hj') (fun _ _ _ _ h => h.1))

theorem SafeT.proof_dagger {c : X → Tree (thrSig 𝔸 S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : PostT 𝔸 W Fml Y} {J : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
    (hbot : tot → ∀ O D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) → (x, p) ∈ J O D →
      Tree.dagger c x ≠ ⊥)
    (hc : ∀ O D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p) ∈ J O D →
      M.SafeT tot sem lvl (fun O D => sumPost (Q O D) (J O D)) Sp D (c x) p m O)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} {O : Finset ℕ} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X)) (hm : (x, p) ∈ J O D) :
    M.SafeT tot sem lvl Q Sp D (Tree.dagger c x) p m O := by
  let res : Tree (thrSig 𝔸 S).R (Y ⊕ X) → Tree (thrSig 𝔸 S).R Y := fun e =>
    Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))
  -- the rest of a round, then the loop: of the thread of the loop, or of a child
  let R : SafeRel 𝔸 S W Fml Y := fun Q' Sp' D t k m' O =>
    ∃ e, t = res e ∧ sc ⊆ D ∧
      ((Q = Q' ∧ Sp = Sp' ∧ m = m' ∧
          M.SafeT tot sem lvl (fun O D => sumPost (Q O D) (J O D)) Sp D e k m O) ∨
        M.SafeT tot sem lvl (fun _ _ => ∅) Sp' D e k m' O)
  have hres : FunSupports (↑sc : Set 𝔸) (Sum.elim Tree.ret (Tree.dagger c)) := hcs.resume
  -- a node of a round
  have hnode : ∀ (Q₀ : PostT 𝔸 W Fml (Y ⊕ X)) Q' Sp' D
      (a : (thrSig 𝔸 S).Act) (κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R (Y ⊕ X)) k m' O,
      sc ⊆ D → M.SafeT tot sem lvl Q₀ Sp' D (Tree.node a κ) k m' O →
      (∀ D' r p' O', D ⊆ D' → M.SafeT tot sem lvl Q₀ Sp' D' (κ r) p' m' O' →
        R Q' Sp' D' (res (κ r)) p' m' O') →
      M.SafeTF tot sem lvl R Q' Sp' D (res (Tree.node a κ)) k m' O := by
    intro Q₀ Q' Sp' D a κ k m' O hscD he hmain
    have hsup := Tree.supports_bind he.supports hres
    rw [← Finset.coe_union, Tree.bind_node] at hsup
    show M.SafeTF tot sem lvl R Q' Sp' D (Tree.bind (Tree.node a κ) _) k m' O
    rw [Tree.bind_node]
    exact he.unfold.proof_node_map (supports_mono (Finset.union_subset subset_rfl hscD) hsup) id hmain
      fun D' r p' Qf hD h => ⟨κ r, rfl, hscD.trans hD, Or.inr h⟩
  -- a round of a child
  have hchild : ∀ Q' Sp' D e k m' O, sc ⊆ D →
      M.SafeT tot sem lvl (fun _ _ => ∅) Sp' D e k m' O →
      M.SafeTF tot sem lvl R Q' Sp' D (res e) k m' O := by
    intro Q' Sp' D e k m' O hscD he
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · show M.SafeTF tot sem lvl R Q' Sp' D (Tree.bind ⊥ _) k m' O
      rw [Tree.bot_bind]
      exact safeTF_bot (he.unfold.bot rfl)
    · exact False.elim (he.unfold.ret z rfl)
    · exact hnode _ Q' Sp' D a κ k m' O hscD he fun D' r p' O' hD h =>
        ⟨κ r, rfl, hscD.trans hD, Or.inr h⟩
  -- a round that does not go back to the loop at once
  have aux : ∀ D e k O, sc ⊆ D →
      M.SafeT tot sem lvl (fun O D => sumPost (Q O D) (J O D)) Sp D e k m O →
      (∀ x', e ≠ Tree.ret (Sum.inr x')) → M.SafeTF tot sem lvl R Q Sp D (res e) k m O := by
    intro D e k O hscD he hne
    rcases Tree.cases e with rfl | ⟨z, rfl⟩ | ⟨a, κ, rfl⟩
    · show M.SafeTF tot sem lvl R Q Sp D (Tree.bind ⊥ _) k m O
      rw [Tree.bot_bind]
      exact safeTF_bot (he.unfold.bot rfl)
    · cases z with
      | inl y =>
        show M.SafeTF tot sem lvl R Q Sp D (Tree.bind (Tree.ret (Sum.inl y)) _) k m O
        rw [Tree.ret_bind]
        exact safeTF_ret (supports_ret_inl.1 he.supports) (he.unfold.ret _ rfl)
      | inr x' => exact (hne x' rfl).elim
    · exact hnode _ Q Sp D a κ k m O hscD he fun D' r p' O' hD h =>
        ⟨κ r, rfl, hscD.trans hD, Or.inl ⟨rfl, rfl, rfl, h⟩⟩
  refine ⟨R, ⟨Tree.ret (Sum.inr x),
    (Tree.ret_bind (Sum.inr x) (Sum.elim Tree.ret (Tree.dagger c))).symm, hsc,
    Or.inl ⟨rfl, rfl, rfl, safeT_ret (supports_ret_inr.2 hx) hm⟩⟩, ?_⟩
  rintro Q' Sp' D t k m' O ⟨e, rfl, hscD, (⟨rfl, rfl, rfl, he⟩ | he)⟩
  · by_cases hne : ∀ x', e ≠ Tree.ret (Sum.inr x')
    · exact aux D e k O hscD he hne
    · obtain ⟨x', rfl⟩ : ∃ x', e = Tree.ret (Sum.inr x') := by
        by_contra hcon
        exact hne fun x' e' => hcon ⟨x', e'⟩
      have e0 : res (Tree.ret (Sum.inr x')) = Tree.dagger c x' := Tree.ret_bind _ _
      have hx' : Supports (↑D : Set 𝔸) (Tree.ret x' : Tree (thrSig 𝔸 S).R X) :=
        supports_ret_inr.1 he.supports
      have hm' : (x', k) ∈ J O D := he.unfold.ret _ rfl
      by_cases hb : Tree.dagger c x' = ⊥
      · rw [e0, hb]
        exact safeTF_bot fun ht => hbot ht O D x' k hscD hx' hm' hb
      · obtain ⟨x'', hsil, hnr, heq⟩ := Tree.dagger_ne_bot hb
        have hinv : ∀ {x₁ x₂ : X}, Tree.Silent c x₁ x₂ →
            Supports (↑D : Set 𝔸) (Tree.ret x₁ : Tree (thrSig 𝔸 S).R X) → (x₁, k) ∈ J O D →
            Supports (↑D : Set 𝔸) (Tree.ret x₂ : Tree (thrSig 𝔸 S).R X) ∧ (x₂, k) ∈ J O D := by
          intro x₁ x₂ hs
          induction hs with
          | refl x => exact fun h1 h2 => ⟨h1, h2⟩
          | step h1 _ ih =>
            intro hs1 hm1
            have := hc O D _ k hscD hs1 hm1
            rw [h1] at this
            exact ih (supports_ret_inr.1 this.supports) (this.unfold.ret _ rfl)
        obtain ⟨hx'', hm''⟩ := hinv hsil hx' hm'
        rw [e0, heq, Tree.dagger_fix]
        exact aux D (c x'') k O hscD (hc O D x'' k hscD hx'' hm'') hnr
  · exact hchild Q' Sp' D e k m' O hscD he

theorem SafeTot.proof_dagger {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {c : X → Tree (thrSig 𝔸 S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : PostT 𝔸 W Fml Y} {J : ι → PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
    (hc : ∀ n O D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p) ∈ J n O D →
      M.SafeTot tot sem lvl (fun O D => sumPost (Q O D) {y | ∃ n', r n' n ∧ y ∈ J n' O D}) Sp D
        (c x) p m O)
    {n : ι} {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} {O : Finset ℕ} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X)) (hm : (x, p) ∈ J n O D) :
    M.SafeTot tot sem lvl Q Sp D (Tree.dagger c x) p m O := by
  induction n using hr.induction generalizing D x p O with
  | _ n ih =>
    rw [Tree.dagger_fix]
    refine SafeTot.proof_bind hcs.resume hsc (hc n O D x p hsc hx hm) fun O' D' z p' hD hz hz' => ?_
    cases z with
    | inl y => exact safeTot_ret (supports_ret_inl.1 hz) hz'
    | inr x' =>
      obtain ⟨n', hn', hm'⟩ := hz'
      exact ih n' hn' (hsc.trans hD) (supports_ret_inr.1 hz) hm'

end Machine

end SSA
