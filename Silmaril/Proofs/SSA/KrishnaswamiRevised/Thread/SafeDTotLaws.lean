module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDTotLaws.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

variable {R : SafeRelDT 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- A clause of `SafeDTF` for another kind of node holds of a node. -/
local macro "other_node" : tactic =>
  `(tactic| (intros; first
      | (have h := Tree.node_kind_eq ‹Tree.node _ _ = Tree.node _ _›; cases h; done)
      | exact (Tree.ret_ne_node _ _ _ (Eq.symm ‹Tree.node _ _ = Tree.ret _›)).elim
      | exact (Tree.bot_ne_node _ _ (Eq.symm ‹Tree.node _ _ = ⊥›)).elim))

theorem proof_safeDTF_baseRev {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  intro k' v' κ' e
  obtain rfl : k = k' := Sum.inl.inj (Tree.node_kind_eq e)
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
  exact h

theorem proof_safeDTF_stopRev
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp O D) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · exact fun _ _ => hm

theorem proof_safeDTF_forkRev {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem P) {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (h : ∀ a ∉ D,
      R (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp' m O) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro P' Qf' κ' e
    obtain ⟨hv, rfl⟩ := Tree.node_mk_inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show ((P, Qf) : Fml × Fml) = (P', Qf') from hv)
    exact ⟨hP, pc, pp, hpc, hj, hn, h⟩

theorem proof_safeDTF_joinRev {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (hb : tot → Below (lvl Qf) m O)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, hb, h⟩

theorem proof_safeDTF_detachRev {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : R Q Sp D (κ PUnit.unit) p₀ m O) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, he, h⟩

theorem proof_safeDTF_newlockRev {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (hn : tot → NoHeld pR)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      R Q Sp (insert ℓ D) (κ ℓ) p' m O) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro Rf' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨hP, pR, p₀, hm, hj, hn, h⟩

theorem proof_safeDTF_acquireRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p) (hb : tot → Below (lvl cl.fml) m O)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, hh, hj, hb, h⟩

theorem proof_safeDTF_releaseRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true) (hpr : Precise sem cl.fml)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (hn : tot → NoHeld pR)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      R Q Sp D (κ PUnit.unit) p' m (O.erase (lvl cl.fml))) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩

theorem proof_safeDTF_destroyRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m O) :
    M.SafeDTFRev tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O := by
  constructor <;> try other_node
  · exact hs
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Rf, p₀, hj, h⟩

theorem proof_safeDTot_baseRev {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.SafeDTotRev tot sem lvl Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O) :
    M.SafeDTotRev tot sem lvl Q Sp D
      (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p m O :=
  SafeDTotRev.fold (proof_safeDTF_baseRev hs h)

end Nodes

theorem SafeDTFRev.proof_node_map {R₀ : SafeRelDT 𝔸 S W Fml X} {R : SafeRelDT 𝔸 S W Fml Y}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : M.SafeDTFRev tot sem lvl R₀ Q Sp D (Tree.node a κ) p m O)
    (hstop : p ∈ Sp O D → p ∈ Sp' O D)
    (hmain : ∀ D' r p' O', D ⊆ D' → R₀ Q Sp D' (κ r) p' m O' → R Q' Sp' D' (κ' r) p' m O')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ _ => ∅) (stopPost tot sem Qf) D' (κ r) p' (lvl Qf) ∅ →
      R (fun _ _ => ∅) (stopPost tot sem Qf) D' (κ' r) p' (lvl Qf) ∅) :
    M.SafeDTFRev tot sem lvl R Q' Sp' D (Tree.node a κ') p m O := by
  obtain ⟨k, v⟩ := a
  rcases k with k | k
  · refine proof_safeDTF_baseRev hsup fun g w hw => ?_
    obtain ⟨hnf, hne, hst⟩ := hF.base k v κ rfl g w hw
    refine ⟨hnf, hne, fun B b w' hs hd => ?_⟩
    obtain ⟨h', hj', hr⟩ := hst B b w' hs hd
    exact ⟨h', hj', hmain _ b _ _ (Finset.subset_union_left.trans Finset.subset_union_left) hr⟩
  · cases k with
    | fork =>
      obtain ⟨P, Qf⟩ : Fml × Fml := v
      obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ rfl
      exact proof_safeDTF_forkRev hsup hP hpc hj hn fun a ha =>
        ⟨hchild _ _ _ Qf (Finset.subset_insert a D) (h a ha).1, fun pp' hpp =>
          hmain _ _ _ _ (Finset.subset_insert a D) ((h a ha).2 pp' hpp)⟩
    | stop => exact proof_safeDTF_stopRev hsup (hstop (hF.stop κ rfl))
    | join =>
      obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join v κ rfl
      exact proof_safeDTF_joinRev hsup hj hb fun pq hpq p' hp' =>
        hmain _ _ _ _ Finset.subset_union_left (h pq hpq p' hp')
    | detach =>
      obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach v κ rfl
      exact proof_safeDTF_detachRev hsup hj he (hmain _ _ _ _ subset_rfl h)
    | newlock =>
      obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock v κ rfl
      exact proof_safeDTF_newlockRev hsup hP hm hj hn fun ℓ hl p' hp' =>
        hmain _ _ _ _ (Finset.subset_insert ℓ D) (h ℓ hl p' hp')
    | acquire =>
      obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire v κ rfl
      exact proof_safeDTF_acquireRev hsup hh hj hb fun pR hpR p₁ p' h1 h2 =>
        hmain _ _ _ _ Finset.subset_union_left (h pR hpR p₁ p' h1 h2)
    | release =>
      obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release v κ rfl
      exact proof_safeDTF_releaseRev hsup hh hpr hj hm hj' hn fun p' hp' =>
        hmain _ _ _ _ subset_rfl (h p' hp')
    | destroy =>
      obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy v κ rfl
      exact proof_safeDTF_destroyRev hsup hj fun pR hpR p' hp' =>
        hmain _ _ _ _ Finset.subset_union_left (h pR hpR p' hp')

theorem SafeDTotRev.proof_weaken {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D D' : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) (hD : D ⊆ D')
    (hQ : ∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q' O D₂)
    (hSp : ∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp' O D₂) :
    M.SafeDTotRev tot sem lvl Q' Sp' D' c p m O := by
  refine SafeDTotRev.induction (P := fun Q Sp D c p m O => ∀ (Q' : PostT 𝔸 W Fml X)
    (Sp' : PostP 𝔸 W Fml) (D' : Finset 𝔸), D ⊆ D' →
      (∀ O D₁ D₂, D₁ ⊆ D₂ → Q O D₁ ⊆ Q' O D₂) → (∀ O D₁ D₂, D₁ ⊆ D₂ → Sp O D₁ ⊆ Sp' O D₂) →
      M.SafeDTotRev tot sem lvl Q' Sp' D' c p m O) ?_ hs Q' Sp' D' hD hQ hSp
  intro Q Sp D c p m O hF Q' Sp' D' hD hQ hSp
  exact SafeDTotRev.fold
    { sup := supports_mono hD hF.sup
      bot := hF.bot
      ret := fun x e => hQ O D D' hD (hF.ret x e)
      stop := fun κ e => hSp O D D' hD (hF.stop κ e)
      base := fun k v κ e g w hj => by
        obtain ⟨hnf, hne, hst⟩ := hF.base k v κ e g w hj
        refine ⟨hnf, hne, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', hr⟩ := hst B b w' hstep (hd.mono_right hD)
        exact ⟨h', hj', hr.2 Q' Sp' _
          (Finset.union_subset_union_left (Finset.union_subset_union_left hD)) hQ hSp⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, hn, h⟩ := hF.fork P Qf κ e
        refine ⟨hP, pc, pp, hpc, hj, hn, fun a ha => ?_⟩
        have ha' : a ∉ D := fun h' => ha (hD h')
        exact ⟨(h a ha').1.2 _ _ _ (Finset.insert_subset_insert a hD)
            (fun _ _ _ _ => Set.Subset.rfl) (fun _ _ _ _ => Set.Subset.rfl),
          fun pp' hpp => ((h a ha').2 pp' hpp).2 Q' Sp' _ (Finset.insert_subset_insert a hD)
            hQ hSp⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, hb, fun pq hpq p' hp' =>
          (h pq hpq p' hp').2 Q' Sp' _ (Finset.union_subset_union_left hD) hQ hSp⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, h.2 Q' Sp' _ hD hQ hSp⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, hn, h⟩ := hF.newlock Rf κ e
        exact ⟨hP, pR, p₀, hm, hj, hn, fun ℓ hl p' hp' =>
          (h ℓ (fun h' => hl (hD h')) p' hp').2 Q' Sp' _ (Finset.insert_subset_insert ℓ hD)
            hQ hSp⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire ℓ κ e
        exact ⟨cl, p₀, hh, hj, hb, fun pR hpR p₁ p' h1 h2 =>
          (h pR hpR p₁ p' h1 h2).2 Q' Sp' _ (Finset.union_subset_union_left hD) hQ hSp⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, h⟩ := hF.release ℓ κ e
        exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', hn, fun p' hp' =>
          (h p' hp').2 Q' Sp' _ hD hQ hSp⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun pR hpR p' hp' =>
          (h pR hpR p' hp').2 Q' Sp' _ (Finset.union_subset_union_left hD) hQ hSp⟩ }

theorem SafeDTotRev.proof_conseq {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) (hQ : ∀ O D, Q O D ⊆ Q' O D)
    (hS : ∀ O D, Sp O D ⊆ Sp' O D) : M.SafeDTotRev tot sem lvl Q' Sp' D c p m O := by
  refine SafeDTotRev.induction (P := fun Q Sp D c p m O => ∀ (Q' : PostT 𝔸 W Fml X)
    (Sp' : PostP 𝔸 W Fml), (∀ O D, Q O D ⊆ Q' O D) → (∀ O D, Sp O D ⊆ Sp' O D) →
      M.SafeDTotRev tot sem lvl Q' Sp' D c p m O) ?_ hs Q' Sp' hQ hS
  intro Q Sp D c p m O hF Q' Sp' hQ hS
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact SafeDTotRev.fold (safeDTF_botRev (hF.bot rfl))
  · exact safeDTot_retRev hF.sup (hQ O D (hF.ret x rfl))
  · exact SafeDTotRev.fold (hF.proof_node_map hF.sup (fun h => hS O D h)
      (fun _ _ _ _ _ h => h.2 Q' Sp' hQ hS) (fun _ _ _ _ _ h => h.1))

theorem SafeDTotRev.proof_bind {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeDTotRev tot sem lvl Q Sp D c p m O)
    (hk : ∀ O' D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q O' D' → M.SafeDTotRev tot sem lvl Q' Sp D' (d x) p' m O') :
    M.SafeDTotRev tot sem lvl Q' Sp D (Tree.bind c d) p m O := by
  refine SafeDTotRev.induction (P := fun Q Sp D c p m O => ∀ Q' : PostT 𝔸 W Fml Y, sd ⊆ D →
    (∀ O' D' x p', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q O' D' → M.SafeDTotRev tot sem lvl Q' Sp D' (d x) p' m O') →
    M.SafeDTotRev tot sem lvl Q' Sp D (Tree.bind c d) p m O) ?_ hc Q' hsd hk
  intro Q Sp D c p m O hF Q' hsd hk
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · rw [Tree.bot_bind]
    exact SafeDTotRev.fold (safeDTF_botRev (hF.bot rfl))
  · rw [Tree.ret_bind]
    exact hk O D x p subset_rfl hF.sup (hF.ret x rfl)
  · have hsup := Tree.supports_bind hF.sup hd
    rw [← Finset.coe_union, Tree.bind_node] at hsup
    rw [Tree.bind_node]
    exact SafeDTotRev.fold (hF.proof_node_map
      (supports_mono (Finset.union_subset subset_rfl hsd) hsup) id
      (fun D' r p' O' hD h => h.2 Q' (hsd.trans hD) fun O'' D'' x p'' hD' =>
        hk O'' D'' x p'' (hD.trans hD'))
      (fun D' r p' Qf hD h => h.2 (fun _ _ => ∅) (hsd.trans hD)
        fun _ _ _ _ _ _ hm => False.elim hm))

theorem SafeDTFRev.proof_frame {R R' : SafeRelDT 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hF : M.SafeDTFRev tot sem lvl R Q Sp D c p m O) (hj : Join p f pf)
    (hmain : ∀ D' c' p' pf' O', Join p' f pf' → R Q Sp D' c' p' m O' →
      R' (framePostT Q f) (frameStop Sp f) D' c' pf' m O')
    (hchild : ∀ (Qf : Fml) D' c' p',
      R (fun _ _ => ∅) (stopPost tot sem Qf) D' c' p' (lvl Qf) ∅ →
      R' (fun _ _ => ∅) (stopPost tot sem Qf) D' c' p' (lvl Qf) ∅) :
    M.SafeDTFRev tot sem lvl R' (framePostT Q f) (frameStop Sp f) D c pf m O where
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
  fork P Qf κ e := by
    obtain ⟨hP, pc, pp, hpc, hj₀, hn, hh⟩ := hF.fork P Qf κ e
    obtain ⟨ppf, h1, h2⟩ := join_assoc hj₀ hj
    refine ⟨hP, pc, ppf, hpc, h2, hn, fun a ha =>
      ⟨hchild Qf _ _ _ (hh a ha).1, fun pp' hpp => ?_⟩⟩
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
  newlock Rf κ e := by
    obtain ⟨hP, pR, p₀, hm, hj₀, hn, hh⟩ := hF.newlock Rf κ e
    obtain ⟨p₀f, h1, h2⟩ := join_assoc hj₀ hj
    refine ⟨hP, pR, p₀f, hm, h2, hn, fun ℓ hl p' hp' => ?_⟩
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
    obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj₀, hm, hj₁, hn, hc⟩ := hF.release ℓ κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    obtain ⟨p₁f, h3, h4⟩ := join_assoc hj₁ h1
    refine ⟨cl, p₀f, pR, p₁f, hh, hpr, h2, hm, h4, hn, fun p' hp' => ?_⟩
    obtain ⟨p'', h5, h6⟩ := join_xchg h3 hp'
    exact hmain _ _ _ _ _ h6 (hc p'' h5)
  destroy ℓ κ e := by
    obtain ⟨Rf, p₀, hj₀, hh⟩ := hF.destroy ℓ κ e
    obtain ⟨p₀f, h1, h2⟩ := join_xchg hj₀ hj
    refine ⟨Rf, p₀f, h2, fun pR hpR p' hp' => ?_⟩
    obtain ⟨p'', h3, h4⟩ := join_xchg h1 hp'
    exact hmain _ _ _ _ _ h4 (hh pR hpR p'' h3)

theorem SafeDTotRev.proof_frame {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) (hj : Join p f pf) :
    M.SafeDTotRev tot sem lvl (framePostT Q f) (frameStop Sp f) D c pf m O := by
  refine SafeDTotRev.induction (P := fun Q Sp D c p m O => ∀ pf, Join p f pf →
    M.SafeDTotRev tot sem lvl (framePostT Q f) (frameStop Sp f) D c pf m O) ?_ hs pf hj
  intro Q Sp D c p m O hF pf hj
  exact SafeDTotRev.fold (hF.proof_frame hj (fun _ _ _ _ _ hj' h => h.2 _ hj') (fun _ _ _ _ h => h.1))

theorem SafeDTotRev.proof_dagger {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : PostT 𝔸 W Fml Y} {J : ι → PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
    (hc : ∀ n O D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) → (x, p) ∈ J n O D →
      M.SafeDTotRev tot sem lvl (fun O D => sumPost (Q O D) {y | ∃ n', r n' n ∧ y ∈ J n' O D}) Sp D
        (c x) p m O)
    {n : ι} {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} {O : Finset ℕ} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (hm : (x, p) ∈ J n O D) :
    M.SafeDTotRev tot sem lvl Q Sp D (Tree.dagger c x) p m O := by
  induction n using hr.induction generalizing D x p O with
  | _ n ih =>
    rw [Tree.dagger_fix]
    refine SafeDTotRev.proof_bind hcs.resume hsc (hc n O D x p hsc hx hm) fun O' D' z p' hD hz hz' => ?_
    cases z with
    | inl y => exact safeDTot_retRev (supports_ret_inl.1 hz) hz'
    | inr x' =>
      obtain ⟨n', hn', hm'⟩ := hz'
      exact ih n' hn' (hsc.trans hD) (supports_ret_inr.1 hz) hm'

theorem SafeDTotRev.proof_safeTot {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) :
    M.SafeTot tot sem lvl Q Sp D (Tree.forget c) p m O := by
  refine SafeDTotRev.induction (P := fun Q Sp D c p m O =>
    M.SafeTot tot sem lvl Q Sp D (Tree.forget c) p m O) ?_ hs
  intro Q Sp D c p m O hF
  have hsup := Tree.forget_supports hF.sup
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, v⟩, κ, rfl⟩
  · rw [Tree.forget_bot]
    exact SafeTot.fold (safeTF_bot (hF.bot rfl))
  · rw [Tree.forget_ret] at hsup ⊢
    exact safeTot_ret hsup (hF.ret x rfl)
  · rw [Tree.forget_node] at hsup ⊢
    rcases k with k | k
    · refine safeTot_base hsup fun g w hj => ?_
      obtain ⟨hnf, hne, hst⟩ := hF.base k v κ rfl g w hj
      refine ⟨hnf, hne, fun B b w' hstep hd => ?_⟩
      obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
      exact ⟨h', hj', hr.2⟩
    · cases k with
      | fork =>
        obtain ⟨P, Qf⟩ : Fml × Fml := v
        obtain ⟨-, pc, pp, -, hj, hn, h⟩ := hF.fork P Qf κ rfl
        have hQf : Supports (↑D : Set 𝔸) Qf := fun π hπ =>
          congrArg Prod.snd (supports_arg (Tree.supports_node_act hF.sup) π hπ)
        exact safeTot_fork hsup (supp_subset hQf) hj hn fun a ha =>
          ⟨(h a ha).1.2, fun pp' hpp => ((h a ha).2 pp' hpp).2⟩
      | stop => exact safeTot_stop hsup (hF.stop κ rfl)
      | join =>
        obtain ⟨Qf, p₀, hj, hb, h⟩ := hF.join v κ rfl
        exact safeTot_join hsup hj hb fun pq hpq p' hp' => (h pq hpq p' hp').2
      | detach =>
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach v κ rfl
        exact safeTot_detach hsup hj he h.2
      | newlock =>
        obtain ⟨-, pR, p₀, hm, hj, hn, h⟩ := hF.newlock v κ rfl
        have hRf : Supports (↑D : Set 𝔸) (show Fml from v) :=
          supports_arg (S' := thrSigF 𝔸 Fml S) (k := .inr .newlock)
            (Tree.supports_node_act hF.sup)
        exact safeTot_newlock hsup (supp_subset hRf) hm hj hn fun ℓ hl p' hp' =>
          (h ℓ hl p' hp').2
      | acquire =>
        obtain ⟨cl, p₀, hh, hj, hb, h⟩ := hF.acquire v κ rfl
        exact safeTot_acquire hsup hh hj hb fun pR hpR p₁ p' h1 h2 => (h pR hpR p₁ p' h1 h2).2
      | release =>
        obtain ⟨cl, p₀, pR, p₁, hh, -, hj, hm, hj', hn, h⟩ := hF.release v κ rfl
        exact safeTot_release hsup hh hj hm hj' hn fun p' hp' => (h p' hp').2
      | destroy =>
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy v κ rfl
        exact safeTot_destroy hsup hj fun pR hpR p' hp' => (h pR hpR p' hp').2

theorem SafeDTotRev.proof_safeD {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeDTotRev tot sem lvl Q Sp D c p m O) :
    M.SafeDRev sem (fun D => {y | ∃ O, y ∈ Q O D}) (fun D => {y | ∃ O, y ∈ Sp O D}) D c p := by
  refine SafeDTotRev.induction (P := fun Q Sp D c p _ _ =>
    M.SafeDRev sem (fun D => {y | ∃ O, y ∈ Q O D}) (fun D => {y | ∃ O, y ∈ Sp O D}) D c p) ?_ hs
  intro Q Sp D c p m O hF
  exact SafeDRev.fold
    { sup := hF.sup
      ret := fun x e => ⟨O, hF.ret x e⟩
      stop := fun κ e => ⟨O, hF.stop κ e⟩
      base := fun k v κ e g w hj => by
        obtain ⟨hnf, -, hst⟩ := hF.base k v κ e g w hj
        refine ⟨hnf, fun B b w' hstep hd => ?_⟩
        obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
        exact ⟨h', hj', hr.2⟩
      fork := fun P Qf κ e => by
        obtain ⟨hP, pc, pp, hpc, hj, -, h⟩ := hF.fork P Qf κ e
        exact ⟨hP, pc, pp, hpc, hj, fun a ha =>
          ⟨(h a ha).1.2.conseq (fun _ _ hy => hy.elim fun _ hy' => False.elim hy')
              (fun _ _ hy => hy.elim fun _ hy' => hy'.1),
            fun pp' hpp => ((h a ha).2 pp' hpp).2⟩⟩
      join := fun a κ e => by
        obtain ⟨Qf, p₀, hj, -, h⟩ := hF.join a κ e
        exact ⟨Qf, p₀, hj, fun pq hpq p' hp' => (h pq hpq p' hp').2⟩
      detach := fun a κ e => by
        obtain ⟨Qf, p₀, hj, he, h⟩ := hF.detach a κ e
        exact ⟨Qf, p₀, hj, he, h.2⟩
      newlock := fun Rf κ e => by
        obtain ⟨hP, pR, p₀, hm, hj, -, h⟩ := hF.newlock Rf κ e
        exact ⟨hP, pR, p₀, hm, hj, fun ℓ hl p' hp' => (h ℓ hl p' hp').2⟩
      acquire := fun ℓ κ e => by
        obtain ⟨cl, p₀, hh, hj, -, h⟩ := hF.acquire ℓ κ e
        exact ⟨cl, p₀, hh, hj, fun pR hpR p₁ p' h1 h2 => (h pR hpR p₁ p' h1 h2).2⟩
      release := fun ℓ κ e => by
        obtain ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', -, h⟩ := hF.release ℓ κ e
        exact ⟨cl, p₀, pR, p₁, hh, hpr, hj, hm, hj', fun p' hp' => (h p' hp').2⟩
      destroy := fun ℓ κ e => by
        obtain ⟨Rf, p₀, hj, h⟩ := hF.destroy ℓ κ e
        exact ⟨Rf, p₀, hj, fun pR hpR p' hp' => (h pR hpR p' hp').2⟩ }

theorem Safe.proof_safeDTot_opRev {a : S.Act} {Q : Finset 𝔸 → Set (S.R a × W)} {D : Finset 𝔸} {h : W}
    (hs : M.Safe {emp} D (Tree.op a) h Q)
    (hnb : tot → ∀ g w, Join h g w → M.step a w ≠ some ∅)
    (τ : Tok 𝔸 Fml) (Sp : PostP 𝔸 W Fml) (m : WithTop ℕ) (O : Finset ℕ) :
    M.SafeDTotRev tot sem lvl (fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) Sp D
      (Tree.thrF (Tree.op a)) ((h, τ) : Part 𝔸 W Fml) m O := by
  obtain ⟨k, v⟩ := a
  have hsup := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) hs.supports
  have e : (Tree.thrF (Tree.op (⟨k, v⟩ : S.Act)) : Tree (thrSigF 𝔸 Fml S).R (S.Ret k)) =
      Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun b => Tree.thrF (Tree.ret b) :=
    Tree.thrF_node_mk k v Tree.ret
  rw [e] at hsup ⊢
  refine proof_safeDTot_baseRev hsup fun g w hj => ?_
  obtain ⟨hnf, hst⟩ := hs.unfold.2.2 emp h g w rfl (join_emp h) hj
  refine ⟨hnf _ Tree.ret rfl, fun ht => hnb ht g w hj, fun B b w' hstep hd => ?_⟩
  obtain ⟨O₁, hO, hmem, hsub, hdis⟩ := hstep
  obtain ⟨h', s', hs', hI, hj', hg', hr⟩ := hst B (supp (b, w')) (Tree.ret b) w'
    ⟨⟨k, v⟩, Tree.ret, O₁, b, rfl, hO, hmem, hsub, ⟨D, hs.supports, hd⟩, hdis, rfl, rfl⟩ hd
  obtain rfl : s' = emp := hI
  obtain rfl := join_func (join_emp h') hj'
  refine ⟨h', hg', ?_⟩
  have hb := Tree.thrF_supports (𝔸 := 𝔸) (Fml := Fml) hr.supports
  rw [Tree.thrF_ret] at hb
  have key : M.SafeDTotRev tot sem lvl (fun O' D' => {y | O' = O ∧ y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'})
      Sp (D ∪ supp w ∪ supp (b, w')) (Tree.ret b) ((h', τ) : Part 𝔸 W Fml) m O :=
    safeDTot_retRev hb ⟨rfl, rfl, hr.ret_mem⟩
  exact (Tree.thrF_ret (𝔸 := 𝔸) (Fml := Fml) (S := S) b).symm ▸ key

end Machine

end SSA
