module

public import Silmaril.SSA.SignatureRestriction.Pool.Defs

/-! Exact steps of the open pool, including the names made and learnt. -/

public section

namespace SSA.SignatureRestriction.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {𝔸 W F X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 F] {S U : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij)
  {M : Machine 𝔸 U W} {sem : F → Set (Part 𝔸 W F)}

variable {σ δ : Cfg 𝔸 S W F X} {τ : Cfg 𝔸 U W F X} {t : 𝔸}
  {c : Tree (thrSigF 𝔸 F S).R X} {p g z : Part 𝔸 W F} {B N : Finset 𝔸}

include hf in
theorem supp_reply (k : S.Kind) (b : U.Ret (f.kind k)) (w : W) :
    supp (𝔸 := 𝔸) (f.ret k b, w) = supp (b, w) := by
  rw [supp_prod, supp_prod, ActSig.Hom.supp_ret hf]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
private theorem lookup (h : σ.pool.val t = some (c, p)) :
    (pool hf σ).pool.val t = some (Tree.relabel f hf c, p) :=
  congrArg (Option.map _) h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
private theorem lookup_back {d : Tree (thrSigF 𝔸 F U).R X}
    (h : (pool hf σ).pool.val t = some (d, p)) :
    ∃ c, σ.pool.val t = some (c, p) ∧ Tree.relabel f hf c = d := by
  obtain ⟨⟨c, p'⟩, he, eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hc, rfl⟩ := Prod.mk.inj eq
  exact ⟨c, he, hc⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
private theorem setThr (t : 𝔸) (c : Tree (thrSigF 𝔸 F S).R X) (p : Part 𝔸 W F) :
    pool hf (σ.setThr t c p) = (pool hf σ).setThr t (Tree.relabel f hf c) p := by
  unfold Cfg.setThr pool
  congr 1
  apply FMap.ext_val
  funext a
  by_cases h : a = t <;> simp [h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
private theorem dropThr (t : 𝔸) :
    pool hf (σ.dropThr t) = (pool hf σ).dropThr t := by
  unfold Cfg.dropThr pool
  congr 1
  apply FMap.ext_val
  funext a
  by_cases h : a = t <;> simp [h]

private theorem parts : (pool hf σ).part g = σ.part g := by
  funext i
  cases i with
  | thr t => simp only [Cfg.part, pool, FMap.val_mapVal]; cases σ.pool.val t <;> rfl
  | _ => rfl

theorem pool_one (T : Tbl 𝔸 W F) (t : 𝔸) (c : Tree (thrSigF 𝔸 F S).R X)
    (p : Part 𝔸 W F) (o : Option F) :
    pool hf (Cfg.one T t c p o) = Cfg.one T t (Tree.relabel f hf c) p o := by
  unfold Cfg.one pool
  congr 1
  apply FMap.ext_val
  funext a
  by_cases h : a = t <;> simp [h]

theorem fitsAt_iff : FitsAt sem (pool hf σ) g z ↔ FitsAt sem σ g z := by
  constructor <;> intro h <;> refine ⟨?_, h.agree, h.good, h.out⟩
  · rw [← parts hf]; exact h.prod
  · rw [parts hf]; exact h.prod

theorem fits_iff : Fits sem (pool hf σ) g ↔ Fits sem σ g := by
  exact exists_congr fun _ => fitsAt_iff hf

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
theorem atBot_iff : (pool hf σ).AtBot ↔ σ.AtBot := by
  constructor
  · rintro ⟨t, p, h⟩
    obtain ⟨c, he, hc⟩ := lookup_back hf h
    exact ⟨t, p, Tree.relabel_eq_bot.mp hc ▸ he⟩
  · rintro ⟨t, p, h⟩
    exact ⟨t, p, (Tree.relabel_bot f hf) ▸ lookup hf h⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
/-- An empty live pool reflects equality, even if the action map merges opcodes. -/
theorem empty_inj (he : σ.pool.dom = ∅) (h : pool hf σ = pool hf δ) : σ = δ := by
  have hd : σ.pool.dom = δ.pool.dom := congrArg (fun τ => τ.pool.dom) h
  have hp : σ.pool = δ.pool := by
    apply FMap.ext_val
    funext t
    rw [FMap.not_mem_dom_iff.mp (by simp [he] : t ∉ σ.pool.dom),
      FMap.not_mem_dom_iff.mp (by simp [← hd, he] : t ∉ δ.pool.dom)]
  cases σ; cases δ
  obtain ⟨rfl, _, rfl, rfl, rfl⟩ := Cfg.mk.inj h
  cases hp; rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] in
private theorem updates (s : Cfg 𝔸 S W F X) :
    (∀ T, pool hf (s.withTbl T) = (pool hf s).withTbl T) ∧
    (∀ t Q, pool hf (s.setTok t Q) = (pool hf s).setTok t Q) ∧
    (∀ t, pool hf (s.dropTok t) = (pool hf s).dropTok t) ∧
    (∀ t x p, pool hf (s.putOut t x p) = (pool hf s).putOut t x p) ∧
    (∀ r, pool hf (s.setRest r) = (pool hf s).setRest r) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩


omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] in
theorem base_back {k : U.Kind} {v : U.Arg k}
    {κ : U.Ret k → Tree (thrSigF 𝔸 F U).R X}
    (he : Tree.relabel f hf c = Tree.node ⟨.inl k, v⟩ κ) :
    ∃ (l : S.Kind) (a : S.Arg l) (η : S.Ret l → Tree (thrSigF 𝔸 F S).R X),
      c = Tree.node ⟨.inl l, a⟩ η := by
  rcases c.cases with h | ⟨x, h⟩ | ⟨⟨l | l, a⟩, η, h⟩
  · rw [h, Tree.relabel_bot] at he
    exact (Tree.bot_ne_node _ _ he).elim
  · rw [h, Tree.relabel_ret] at he
    exact (Tree.ret_ne_node _ _ _ he).elim
  · exact ⟨l, a, η, h⟩
  · rw [h, Tree.relabel_thr f hf l a η] at he
    cases congrArg ActSig.Act.kind (Tree.node_act_inj he)

theorem step (hs : Step (M.restrict f) sem σ g t B N δ) :
    Step M sem (pool hf σ) g t B N (pool hf δ) := by
  cases hs with
  | @base k v κ p e z B b w' h' ht hp hj ha hr =>
    obtain ⟨r, rfl⟩ := (hf k).2 b
    rw [setThr, supp_reply hf]
    have hh := lookup hf ht
    rw [Tree.relabel_act f hf k v κ] at hh
    exact .base hh (by rw [parts]; exact hp) hj ((Machine.restrict_actStep hf).mp ha) hr
  | ret ht =>
    rw [(updates hf _).2.2.2.1, dropThr]
    exact .ret (by simpa only [Tree.relabel_ret] using lookup hf ht)
  | fork ht hp hm hj hd ho ha hb hn =>
    simp only [updates, setThr]
    have hh := lookup hf ht
    erw [Tree.relabel_thr f hf] at hh
    exact .fork hh hp hm hj hd ho ha (by rw [parts]; exact hb) hn
  | stop ht ho he hp =>
    simp only [updates, dropThr]
    have hh := lookup hf ht
    erw [Tree.relabel_thr f hf] at hh
    exact .stop hh ho he hp
  | stopRest ht ho hp he hj =>
    simp only [updates, dropThr]
    have hh := lookup hf ht
    erw [Tree.relabel_thr f hf] at hh
    exact .stopRest hh ho hp he hj
  | join ht ha | detach ht ha | newlock ht ha | acquire ht ha | release ht ha | destroy ht ha =>
    rw [setThr]
    have hh := lookup hf ht
    erw [Tree.relabel_thr f hf] at hh
    first
    | exact .join hh ha
    | exact .detach hh ha
    | exact .newlock hh ha
    | exact .acquire hh ha
    | exact .release hh ha
    | exact .destroy hh ha

theorem step_back (hs : Step M sem (pool hf σ) g t B N τ) :
    ∃ δ, Step (M.restrict f) sem σ g t B N δ ∧ pool hf δ = τ := by
  cases hs with
  | base ht hp hj ha hr =>
    obtain ⟨c, hh, he⟩ := lookup_back hf ht
    obtain ⟨l, a, η, rfl⟩ := base_back hf he
    rw [Tree.relabel_act] at he
    obtain rfl := Sum.inl.inj (congrArg ActSig.Act.kind (Tree.node_act_inj he))
    obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj he)).2
    obtain rfl := Tree.node_inj he
    rw [parts] at hp
    have hh' := Step.base (sem := sem) hh hp hj ((Machine.restrict_actStep hf).mpr ha) hr
    rw [supp_reply hf] at hh'
    exact ⟨_, hh', setThr hf _ _ _⟩
  | ret ht =>
    obtain ⟨c, hh, he⟩ := lookup_back hf ht
    rw [Tree.relabel_eq_ret.mp he] at hh
    exact ⟨_, .ret hh, by simp only [updates, dropThr]⟩
  | fork ht hp hm hj hd ho ha hb hn =>
    obtain ⟨c, hh, he⟩ := lookup_back hf ht
    obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr he
    rw [parts] at hb
    exact ⟨_, .fork hh hp hm hj hd ho ha hb hn, by simp only [updates, setThr]⟩
  | stop ht ho he hp =>
    obtain ⟨c, hh, hc⟩ := lookup_back hf ht
    obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr hc
    exact ⟨_, .stop hh ho he hp, by simp only [updates, dropThr]; rfl⟩
  | stopRest ht ho hp he hj =>
    obtain ⟨c, hh, hc⟩ := lookup_back hf ht
    obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr hc
    exact ⟨_, .stopRest hh ho hp he hj, by simp only [updates, dropThr]⟩
  | join ht ha | detach ht ha | newlock ht ha | acquire ht ha | release ht ha | destroy ht ha =>
    obtain ⟨c, hh, he⟩ := lookup_back hf ht
    obtain ⟨κ, rfl, rfl⟩ := Tree.relabel_eq_thr he
    first
    | exact ⟨_, .join hh ha, setThr hf _ _ _⟩
    | exact ⟨_, .detach hh ha, setThr hf _ _ _⟩
    | exact ⟨_, .newlock hh ha, setThr hf _ _ _⟩
    | exact ⟨_, .acquire hh ha, setThr hf _ _ _⟩
    | exact ⟨_, .release hh ha, setThr hf _ _ _⟩
    | exact ⟨_, .destroy hh ha, setThr hf _ _ _⟩

theorem move {l : MvLbl 𝔸 W F X} (h : Move sem σ g l δ p) :
    Move sem (pool hf σ) g l (pool hf δ) p := by
  cases h with
  | quiet h => exact .quiet h
  | node h hd => exact .node h hd
  | cont h hj hg => exact .cont h hj hg

theorem move_back {l : MvLbl 𝔸 W F X} (h : Move sem (pool hf σ) g l τ p) :
    ∃ δ, Move sem σ g l δ p ∧ pool hf δ = τ := by
  cases h with
  | quiet h => exact ⟨_, .quiet h, rfl⟩
  | node h hd => exact ⟨_, .node h hd, rfl⟩
  | cont h hj hg => exact ⟨_, .cont h hj hg, rfl⟩

theorem fault_iff : Fault M sem (pool hf σ) g ↔ Fault (M.restrict f) sem σ g := by
  constructor <;> intro hs
  · cases hs with
    | base ht hp ha =>
      obtain ⟨c, hh, he⟩ := lookup_back hf ht
      obtain ⟨l, a, η, rfl⟩ := base_back hf he
      rw [Tree.relabel_act] at he
      obtain rfl := Sum.inl.inj (congrArg ActSig.Act.kind (Tree.node_act_inj he))
      obtain rfl := eq_of_heq (ActSig.Act.mk.inj (Tree.node_act_inj he)).2
      rw [parts] at hp
      exact .base hh hp ((M.restrict_step_eq_none f _ _).mpr ha)
    | fork ht ha | stop ht ha | join ht ha | detach ht ha | newlock ht ha
    | acquire ht ha | release ht ha | destroy ht ha =>
      obtain ⟨c, hh, he⟩ := lookup_back hf ht
      obtain ⟨κ, rfl, _⟩ := Tree.relabel_eq_thr he
      first
      | exact .fork hh ha | exact .stop hh ha | exact .join hh ha | exact .detach hh ha
      | exact .newlock hh ha | exact .acquire hh ha | exact .release hh ha | exact .destroy hh ha
  · cases hs with
    | base ht hp ha =>
      have hh := lookup hf ht
      erw [Tree.relabel_act f hf] at hh
      exact .base hh (by rw [parts]; exact hp) ((M.restrict_step_eq_none f _ _).mp ha)
    | fork ht ha | stop ht ha | join ht ha | detach ht ha | newlock ht ha
    | acquire ht ha | release ht ha | destroy ht ha =>
      have hh := lookup hf ht
      erw [Tree.relabel_thr f hf] at hh
      first
      | exact .fork hh ha | exact .stop hh ha | exact .join hh ha | exact .detach hh ha
      | exact .newlock hh ha | exact .acquire hh ha | exact .release hh ha | exact .destroy hh ha

end SSA.SignatureRestriction.Proofs
