module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolThSet.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms

/-! New commuting diagrams for a fork on Neel Krishnaswami's SSA pool. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

noncomputable abbrev spawn (P Q : Fml) (c : Thread) (r : 𝔸 → Thread) : Thread :=
  Tree.node ⟨.inr .fork, (P, Q)⟩ (Sum.elim r fun _ => c)

/-- Pool immediately after a fork, with both threads still at their first node. -/
def park (σ : Cfg 𝔸 S W Fml X) (t a : 𝔸) (Q : Fml)
    (c r : Thread) (pc pp : Resource) : Cfg 𝔸 S W Fml X :=
  (((σ.setThr a c pc).withTbl (σ.toTbl.thIns a (Q, .running))).setThr t r pp).setTok a Q

/-- The second fork was already taken, but neither of its branches has run. -/
inductive Ahead (M : Machine 𝔸 S W) (sem : Fml → Set Resource) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (t a : 𝔸) :
    Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop
  | mk {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {P Q : Fml}
      {c : Thread} {r : 𝔸 → Thread} {p pc pp p' : Resource} :
      Known E D σ q → a ∉ D → σ.pool.val t = some (spawn P Q c r, p) →
      Precise sem P → pc ∈ sem P → Join pc pp p → Join pp (hdl W a Q) p' →
      Ahead M sem E t a (D, σ, q) (insert a D, park σ t a Q c (r a) pc p', q)

theorem fresh_run {z : Resource} (hK : Known E D σ q) (hf : FitsAt sem σ (E.part q) z)
    (ha : a ∉ D) : a ∉ z.2.2.2.dom := by
  have hs := Cfg.supports_prod hK.pool
    (supports_iff_supp.2 (hK.env.supp_part subset_rfl hK.state)) hf.prod
  exact fun he => ha (FMap.dom_subset_of_supports
    (fun π hπ => congrArg (fun x : Resource => x.2.2.2) (hs π hπ)) he)

theorem fresh_tbl (hK : Known E D σ q) (ha : a ∉ D) : σ.th.val a = none :=
  FMap.val_eq_none (fun hm => ha (FMap.dom_subset_of_supports
    (Tbl.supports_iff.mp (Cfg.supports_tbl hK.pool)).2 hm))

variable {P Q : Fml} {c : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}
  {p pc pp p' : Part 𝔸 W Fml}

theorem park_step {z : Resource} (hK : Known E D σ q) (hf : FitsAt sem σ (E.part q) z)
    (ha : a ∉ D) (ht : σ.pool.val t = some (spawn P Q c r, p))
    (hP : Precise sem P) (hc : pc ∈ sem P) (hj : Join pc pp p) (hh : Join pp (hdl W a Q) p') :
    Step M sem σ (E.part q) t {a} {a} (park σ t a Q c (r a) pc p') := by
  have hi := Cfg.ids_subset hK.pool
  exact .fork ht hP hc hj (fun hm => ha (hi (Finset.mem_union_left _ hm)))
    (fun hm => ha (hi (Finset.mem_union_right _ hm))) (.fork a Q (fresh_tbl hK ha) hh)
    hf.prod (fresh_run hK hf ha)

theorem Ahead.step {v : State} (h : Ahead M sem E t a (D, σ, q) v)
    (hf : Fits sem σ (E.part q)) : (sys M sem E).step (D, σ, q) v := by
  cases h with
  | mk hk ha ht hP hc hj hh =>
    obtain ⟨z, hz⟩ := hf
    have hw := hk.supp_whole hz
    have hd : Disjoint {a} (D ∪ supp z.1) := by simpa [Finset.union_eq_left.mpr hw] using ha
    have e : D ∪ {a} ∪ supp z.1 = insert a D := by
      rw [Finset.union_right_comm, Finset.union_eq_left.mpr hw, Finset.union_singleton]
    rw [← e]
    exact EStep.mk hz (park_step hk hz ha ht hP hc hj hh) hd

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem park_carry (b : Thread) (d : Thread) :
    CarriesTh (fun σ τ => σ.pool.val t = some (b, p) ∧ τ = park σ t a Q c d pc p')
      (fun s => s ≠ a ∧ s ≠ t) a (some (Q, .running)) := by
  constructor
  · rintro σ _ T ⟨ht, rfl⟩ _
    exact ⟨ht, rfl⟩
  · rintro σ _ s e x ⟨ht, rfl⟩ ⟨hsa, hst⟩
    refine ⟨(FMap.val_insert_of_ne _ hst.symm _).trans ht, ?_⟩
    simp only [park, Cfg.setThr, Cfg.setTok, Cfg.withTbl]
    rw [fmap_insert_comm _ hst.symm, fmap_insert_comm _ hsa.symm]
  · rintro σ _ s ⟨ht, rfl⟩ ⟨hsa, hst⟩
    refine ⟨(FMap.val_erase_of_ne _ hst.symm).trans ht, ?_⟩
    simp only [park, Cfg.dropThr, Cfg.setThr, Cfg.setTok, Cfg.withTbl]
    rw [fmap_erase_insert_comm _ hst.symm, fmap_erase_insert_comm _ hsa.symm]
  · rintro σ _ s x y ⟨ht, rfl⟩ _
    exact ⟨ht, rfl⟩
  · rintro σ _ s R ⟨ht, rfl⟩ ⟨hsa, _⟩
    refine ⟨ht, ?_⟩
    simp only [park, Cfg.setThr, Cfg.setTok, Cfg.withTbl]
    rw [fmap_insert_comm _ hsa.symm]
  · rintro σ _ s ⟨ht, rfl⟩ ⟨hsa, _⟩
    refine ⟨ht, ?_⟩
    simp only [park, Cfg.setThr, Cfg.setTok, Cfg.dropTok, Cfg.withTbl]
    rw [fmap_erase_insert_comm _ hsa.symm]

theorem handle_dom {p : Resource} (hp : supp p ⊆ D) : p.2.1.dom ⊆ D :=
  FMap.dom_subset_of_supports
    (fun π hπ => congrArg (fun x : Resource => x.2.1) (supports_iff_supp.mpr hp π hπ))

theorem Ahead.other (hW : NomSepAlg.W1 𝔸 W) {v : State} {s : 𝔸} {B N : Finset 𝔸} {z : Resource}
    (h : Ahead M sem E t a (D, σ, q) v)
    (hf : FitsAt sem σ (E.part q) z) (hs : Step M sem σ (E.part q) s B N τ)
    (hd : Disjoint B (D ∪ supp z.1)) (hst : s ≠ t) (han : a ∉ D ∪ N ∪ supp z.1) :
    ∃ v', (sys M sem E).step v v' ∧ Ahead M sem E t a (D ∪ N ∪ supp z.1, τ, q) v' := by
  cases h with
  | @mk _ _ _ P Q c r p pc pp p' hk ha ht hP hc hj hh =>
    have hsa : s ≠ a := fun e => ha (e ▸ Cfg.ids_subset hk.pool (Finset.mem_union_left _ hs.mem_pool))
    have hab : a ∉ B := fun hm => han (Finset.mem_union_left _ (Finset.mem_union_right _ (hs.made_subset hm)))
    let ξ := park σ t a Q c (r a) pc p'
    have hfork := park_step (M := M) hk hf ha ht hP hc hj hh
    obtain ⟨z', hf', hw, htok⟩ := hfork.fitsAt hf
    specialize hw (not_base_node ht)
    have he : ξ.pool.val s = σ.pool.val s :=
      (FMap.val_insert_of_ne _ hst _).trans (FMap.val_insert_of_ne _ hsa _)
    have hn : ∀ c p, σ.pool.val s = some (c, p) → p.2.1.val a = none := fun _ _ hx =>
      FMap.val_eq_none (fun hm => ha (handle_dom (Cfg.supports_thr hk.pool hx).2.2 hm))
    obtain ⟨_, hs', ht', rfl⟩ := hs.carry_th (park_carry (spawn P Q c r) (r a))
      (τ := ξ) (g' := E.part q) ⟨ht, rfl⟩ ⟨hsa, hst⟩ rfl hsa hab hn he
      (FMap.val_insert_of_ne _ hsa _) (by
        intro y hy
        rw [hy.func hf.prod]
        refine ⟨z', hf'.prod, hw, fun b hb hnb hm => ?_⟩
        rcases Finset.mem_union.mp (htok hm) with h | h
        · exact hnb h
        · exact hab (Finset.mem_singleton.mp h ▸ hb)) (by
        intro b hB hp ho
        have hba : b ≠ a := fun e => hab (by rw [hB, e]; exact Finset.mem_singleton_self _)
        have hbt : b ≠ t := fun e => hp (e ▸ FMap.mem_dom_of_eq_some ht)
        exact ⟨by simpa [ξ, park, Cfg.setTok, Cfg.withTbl, Cfg.setThr, hba, hbt] using hp, ho, hba, hbt⟩) (by
        intro _ _ x _ hx
        obtain ⟨ht', he'⟩ := (park_carry (spawn P Q c r) (r a)).dropThr (τ := ξ) ⟨ht, rfl⟩ ⟨hsa, hst⟩
        exact ⟨x, hx, ht', congrArg (fun u => u.setRest x) he'⟩)
    have hK' := Known.step (M := M) hW (s := (D, σ, q)) hk (EStep.mk hf hs hd)
    refine ⟨_, ?_, Ahead.mk hK' han ht' hP hc hj hh⟩
    have hd' : Disjoint B (insert a D ∪ supp z'.1) := by
      rw [hw, Finset.insert_union, Finset.disjoint_insert_right]
      exact ⟨hab, hd⟩
    simpa only [sys, Finset.insert_union, hw] using (EStep.mk hf' hs' hd')

private theorem fresh_label {l : Lbl 𝔸 W Fml} {U U' : Tbl 𝔸 W Fml} {g g' : Resource}
    (he : EAct sem U g l U' g') (ha : U.th.val a = none) (hr : a ∉ g.2.2.2.dom)
    (hb : a ∉ l.made) : l.thrOf ≠ some a ∧ a ∉ l.new := by
  cases l with
  | fork b Q => simpa [Lbl.made, Lbl.new, Lbl.thrOf, eq_comm] using hb
  | stop b x =>
    have h : b ≠ a := by
      rintro rfl
      cases he with
      | stop _ _ _ _ he _ => rw [ha] at he; cases he
      | gone _ _ _ hj _ _ => exact hr (FMap.mem_dom_of_eq_some (runTok_sub (Sub.of_join_right hj)))
      | node hn _ => exact hn
    simp [Lbl.new, Lbl.thrOf, h]
  | join b x =>
    have h : b ≠ a := by
      rintro rfl
      obtain ⟨_, _, _, he, _⟩ := (he.tact_of_plain trivial).join_inv
      rw [ha] at he
      cases he
    simp [Lbl.new, Lbl.thrOf, h]
  | detach b =>
    have h : b ≠ a := by
      rintro rfl
      obtain ⟨_, _, _, _, he, _⟩ := (he.tact_of_plain trivial).detach_inv
      rw [ha] at he
      cases he
    simp [Lbl.new, Lbl.thrOf, h]
  | newlock | acquire | release | destroy => simp [Lbl.new, Lbl.thrOf]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
private theorem park_move {g g' : Resource} {l : MvLbl 𝔸 W Fml X} {d : Thread}
    (hm : Move sem σ g l τ g') (ht : t ∈ σ.pool.dom) (ha : σ.th.val a = none)
    (ho : a ∉ σ.out.dom) (hr : a ∉ g.2.2.2.dom) (hb : a ∉ l.made) :
    Move sem (park σ t a Q c d pc p') g l (park τ t a Q c d pc p') g' := by
  cases hm with
  | quiet he => exact .quiet he
  | node he hd =>
    obtain ⟨hn, hna⟩ := fresh_label he ha hr hb
    refine .node (he.thSet hn (some (Q, .running))).1 ?_
    simpa [park, Cfg.setThr, Cfg.setTok, Cfg.withTbl, Finset.insert_comm t a,
      Finset.insert_eq_of_mem ht, Finset.disjoint_insert_right, hna] using hd
  | @cont _ b x p pp hx hj hk =>
    have hba : b ≠ a := fun e => ho (e ▸ FMap.mem_dom_of_eq_some hx)
    let ξ := park σ t a Q c d pc p'
    have he : ξ.tok.val b = σ.tok.val b := FMap.val_insert_of_ne _ hba _
    have hj' : Join p (ξ.tokPart b) pp := by simpa only [Cfg.tokPart, he] using hj
    have hm' := Move.cont (sem := sem) (σ := ξ) hx hj' hk
    rw [he] at hm'
    simpa only [ξ, park, Cfg.dropTok, Cfg.dropOut, Cfg.setTok, Cfg.setThr, Cfg.withTbl,
      fmap_erase_insert_comm _ hba.symm] using hm'

theorem Ahead.move {u v u' : State} {acc : Bool} (h : Ahead M sem E t a u v)
    (hm : (sys M sem E).move u acc u') (ha' : a ∉ u'.1) :
    ∃ v', (sys M sem E).move v acc v' ∧ Ahead M sem E t a u' v' := by
  cases h with
  | @mk D σ q P Q c r p pc pp p' hk ha ht hP hc hj hh =>
    have hk' := Known.move (s := (D, σ, q)) hk hm
    cases hm with
    | @mk _ _ τ _ q' B N l z hf he hm hf₁ hd =>
      have hab : a ∉ B := fun h => ha' (Finset.mem_union_left _ (Finset.mem_union_right _
        (hk.env.known _ _ _ _ _ _ he h)))
      have ho : a ∉ σ.out.dom := fun h => ha (Cfg.ids_subset hk.pool (Finset.mem_union_right _ h))
      have hr : a ∉ (E.part q).2.2.2.dom := by
        intro h
        obtain ⟨⟨R⟩, hR⟩ := FMap.mem_dom_iff.mp h
        exact fresh_run hk hf ha (FMap.mem_dom_of_eq_some (Cfg.env_whole hf.prod hR))
      have ht' : τ.pool.val t = some (spawn P Q c r, p) := hm.ids.1 ▸ ht
      have hm' := park_move (Q := Q) (c := c) (d := r a) (pc := pc) (p' := p') hm
        (FMap.mem_dom_of_eq_some ht) (fresh_tbl hk ha) ho hr (fun h => hab (hk.env.fresh _ _ _ _ _ _ he h))
      obtain ⟨_, hf', hw⟩ := (park_step (M := M) hk hf ha ht hP hc hj hh).fitsAt_fst hf (not_base_node ht)
      obtain ⟨_, hf₁⟩ := hf₁
      have hf'' := (park_step (M := M) hk' hf₁ ha' ht' hP hc hj hh).fits ⟨_, hf₁⟩
      refine ⟨_, ?_, Ahead.mk hk' ha' ht' hP hc hj hh⟩
      have hd' : Disjoint B (insert a D ∪ supp z.1) := by
        rw [Finset.insert_union, Finset.disjoint_insert_right]
        exact ⟨hab, hd⟩
      rw [← hw] at hd'
      simpa only [sys, Finset.insert_union, hw] using
        (EMove.mk (mv := fun q B N l q' => E.move q B N l acc q') hf' he hm' hf'' hd')

end SSA.Pool.ThreadLaws
