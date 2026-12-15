module

public import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolCarry.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

section FMaps

variable {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸]

theorem proof_fmap_insert_comm (m : FMap 𝔸 β) {a b : 𝔸} (h : a ≠ b) (x y : β) :
    (m.insert a x).insert b y = (m.insert b y).insert a x :=
  FMap.ext_val (funext fun k => by
    by_cases hka : k = a
    · subst hka
      simp [h]
    · by_cases hkb : k = b
      · subst hkb
        simp [hka]
      · simp [hka, hkb])

theorem proof_fmap_erase_insert_comm (m : FMap 𝔸 β) {a b : 𝔸} (h : a ≠ b) (x : β) :
    (m.insert a x).erase b = (m.erase b).insert a x :=
  FMap.ext_val (funext fun k => by
    by_cases hka : k = a
    · subst hka
      simp [h]
    · by_cases hkb : k = b
      · subst hkb
        simp [hka]
      · simp [hka, hkb])

theorem proof_fmap_erase_insert_self (m : FMap 𝔸 β) (a : 𝔸) (x : β) :
    (m.insert a x).erase a = m.erase a :=
  FMap.ext_val (funext fun k => by
    by_cases hka : k = a
    · subst hka
      simp
    · simp [hka])

theorem proof_fmap_insert_eq_self {m : FMap 𝔸 β} {a : 𝔸} {x : β} (h : m.val a = some x) :
    m.insert a x = m :=
  FMap.ext_val (funext fun k => by
    by_cases hka : k = a
    · subst hka
      simp [h]
    · simp [hka])

theorem proof_fmap_single_insert (a : 𝔸) (x y : β) : (FMap.single a x).insert a y = FMap.single a y :=
  FMap.ext_val (funext fun k => by
    by_cases hka : k = a
    · subst hka
      simp
    · simp [hka])

end FMaps

theorem proof_bigJoin_shift {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {i j : ι} {a fr x : L} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hx : BigJoin f s x) (ha : Join a fr (f i)) :
    ∃ b, Join (f j) fr b ∧ BigJoin (Function.update (Function.update f j b) i a) s x := by
  obtain ⟨e, E, he, hje, -, hiE⟩ := BigJoin.take2 hi hj hij hx
  obtain ⟨y, hy, hay⟩ := join_assoc ha hiE
  obtain ⟨b, hb, hbe⟩ := join_assoc' hy hje
  exact ⟨b, join_comm hb, BigJoin.keep2 hi hj hij he hbe hay⟩

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem TAct.proof_restrict {T₀ T₀' T T' : Tbl 𝔸 W Fml} {g g' gf g'f : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h₀ : TAct sem T₀ g l T₀' g') (h : TAct sem T gf l T' g'f) (hsub : Sub g gf) :
    TAct sem T g l T' g' := by
  cases h₀ with
  | fork a Q ha hj =>
    obtain ⟨ha', -, rfl⟩ := h.fork_inv
    exact .fork a Q ha' hj
  | stop a Q pq ha hpq hj =>
    obtain ⟨Q', ha', hpq', -, rfl⟩ := h.stop_inv
    exact .stop a Q' pq ha' hpq' hj
  | join a Q pq hj ha hj' =>
    obtain ⟨Q', p₀, hjf, ha', -, rfl⟩ := h.join_inv
    obtain rfl : Q = Q' := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.trans (Sub.of_join_right hj) hsub)).symm.trans
        (hdl_sub (Sub.of_join_right hjf))))
    exact .join a Q pq hj ha' hj'
  | detach a Q e hj hQ ha he =>
    obtain ⟨Q', e', hjf, -, ha', he', rfl⟩ := h.detach_inv
    obtain rfl : Q = Q' := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.trans (Sub.of_join_right hj) hsub)).symm.trans
        (hdl_sub (Sub.of_join_right hjf))))
    exact .detach a Q e' hj hQ ha' he'
  | newlock ℓ R pR hP hl hpR hj hj' =>
    obtain ⟨p₀, -, hl', -, -, -, rfl⟩ := h.newlock_inv
    exact .newlock ℓ R pR hP hl' hpR hj hj'
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    obtain ⟨cl', p₀, p₁, -, hjf, hl', -, -, rfl⟩ := h.acquire_inv
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hjf)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.trans (Sub.of_join_right hj) hsub) hcz).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjf) hcz).1
    rw [← hfml] at hl' ⊢
    exact .acquire ℓ cl r hh hj hl' hj₁ hj'
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    obtain ⟨cl', p₀, p₁, -, hjf, hl', -, -, -, rfl⟩ := h.release_inv
    obtain ⟨cz, hcz, -⟩ := cell_sub (Sub.of_join_right hjf)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.trans (Sub.of_join_right hj) hsub) hcz).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjf) hcz).1
    rw [← hfml] at hl' ⊢
    exact .release ℓ cl pR hh hj hl' hpR hj₀ hj'
  | destroy ℓ R r hj hl hj' =>
    obtain ⟨R', p₀, hjf, hl', -, rfl⟩ := h.destroy_inv
    obtain rfl : R = R' := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.trans (Sub.of_join_right hj) hsub)).symm.trans
        (cell_full_sub (Sub.of_join_right hjf))))
    exact .destroy ℓ R r hj hl' hj'

theorem EAct.proof_frame {T T' : Tbl 𝔸 W Fml} {g g' f gf g'f : Part 𝔸 W Fml} {l : Lbl 𝔸 W Fml}
    (h : EAct sem T g l T' g') (hgf : Join g f gf) (hgf' : Join g' f g'f) :
    EAct sem T gf l T' g'f := by
  cases h with
  | fork a Q hact hj =>
    obtain ⟨x, hx, hxr⟩ := join_xchg hj hgf'
    exact .fork a Q (hact.frame hgf hx) hxr
  | stop a Q pq hj hth hact =>
    obtain ⟨x, hx, hxr⟩ := join_xchg hj hgf
    exact .stop a Q pq hxr hth (hact.frame hx hgf')
  | gone a Q pq hj hth hq =>
    obtain ⟨x, hx, hxr⟩ := join_xchg hj hgf
    obtain rfl := join_func hgf' hx
    exact .gone a Q pq hxr hth hq
  | node hl hact => exact .node hl (hact.frame hgf hgf')

theorem EAct.proof_restrict {T₀ T₀' T T' : Tbl 𝔸 W Fml} {g g' f gf g'f : Part 𝔸 W Fml}
    {l : Lbl 𝔸 W Fml} (h₀ : EAct sem T₀ g l T₀' g') (h : EAct sem T gf l T' g'f)
    (hgf : Join g f gf) (hgf' : Join g' f g'f) : EAct sem T g l T' g' := by
  cases h with
  | fork a Q hact hj =>
    cases h₀ with
    | fork _ _ hact₀ hj₀ => exact .fork a Q (hact₀.proof_restrict hact (Sub.of_join_left hgf)) hj₀
    | node hl _ => exact hl.elim
  | stop a Q pq hj hth hact =>
    obtain ⟨Q', hth', hpq, hjp, rfl⟩ := hact.stop_inv
    obtain ⟨g₁, hg₁, hg₁f⟩ := join_assoc' hjp hgf'
    obtain ⟨u, hu, huf⟩ := join_xchg hg₁f hj
    obtain rfl := join_cancel huf hgf
    exact .stop a Q pq hu hth (.stop a Q' pq hth' hpq hg₁)
  | gone a Q pq hj hth hq =>
    obtain ⟨u, hu, huf⟩ := join_xchg hgf' hj
    obtain rfl := join_cancel huf hgf
    exact .gone a Q pq hu hth hq
  | node hl hact =>
    cases h₀ with
    | fork _ _ _ _ => exact hl.elim
    | stop _ _ _ _ _ _ => exact hl.elim
    | gone _ _ _ _ _ _ => exact hl.elim
    | node _ hact₀ => exact .node hl (hact₀.proof_restrict hact (Sub.of_join_left hgf))

theorem Move.proof_ok {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') : MvOk sem g l g' := by
  cases h with
  | quiet h => exact h
  | node hact _ => exact ⟨_, _, hact⟩
  | cont _ hpp' hj => exact ⟨_, hpp', hj⟩

theorem MvOk.proof_smul [Nominal 𝔸 X]
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X} (h : MvOk sem g l g') :
    MvOk sem (π • g) (π • l) (π • g') := by
  cases l with
  | quiet => exact congrArg (fun x : Tok 𝔸 Fml => π • x) h
  | node l =>
    obtain ⟨T, T', hact⟩ := h
    exact ⟨π • T, π • T', hact.smul hsem π⟩
  | cont t x p o =>
    obtain ⟨p', h1, h2⟩ := h
    refine ⟨π • p', ?_, NomSepAlg.join_smul π h2⟩
    rw [← smul_optTok]
    exact NomSepAlg.join_smul π h1

theorem Move.proof_frame {σ σ' : Cfg 𝔸 S W Fml X} {g g' f gf g'f : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : Move sem σ g l σ' g') (hgf : Join g f gf)
    (hgf' : Join g' f g'f) : Move sem σ gf l σ' g'f := by
  cases h with
  | quiet h =>
    refine .quiet ?_
    have h1 := hgf.2
    rw [← h] at h1
    exact join_func hgf'.2 h1
  | node hact hnew => exact .node (hact.proof_frame hgf hgf') hnew
  | cont ho hpp' hj =>
    obtain ⟨x, hx, hxp⟩ := join_xchg hj hgf'
    obtain rfl := join_func hgf hx
    exact .cont ho hpp' hxp

theorem Move.proof_restrict {σ σ' : Cfg 𝔸 S W Fml X} {g g' f gf g'f : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} (h : Move sem σ gf l σ' g'f) (hok : MvOk sem g l g')
    (hgf : Join g f gf) (hgf' : Join g' f g'f) : Move sem σ g l σ' g' := by
  cases h with
  | quiet _ => exact .quiet hok
  | node hact hnew =>
    obtain ⟨T₀, T₀', h₀⟩ := hok
    exact .node (h₀.proof_restrict hact hgf hgf') hnew
  | cont ho hpp' _ =>
    obtain ⟨p'', h1, h2⟩ := hok
    obtain rfl := join_func hpp' h1
    exact .cont ho hpp' h2

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_carry {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop}
    (hc : Carries R ok) {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (hR : R σ τ) (hok : ok s)
    (htbl : τ.toTbl = σ.toTbl) (hs : τ.pool.val s = σ.pool.val s)
    (htok : τ.tok.val s = σ.tok.val s)
    (hprod : ∀ e, BigJoin (σ.part g) (σ.slots.erase (.thr s)) e →
      BigJoin (τ.part g') (τ.slots.erase (.thr s)) e)
    (hfork : ∀ a z, B = {a} → a ∉ σ.pool.dom → a ∉ σ.out.dom →
      BigJoin (σ.part g) σ.slots z → a ∉ z.2.2.2.dom → a ∉ τ.pool.dom ∧ a ∉ τ.out.dom ∧ ok a)
    (hrest : ∀ c p r', σ.pool.val s = some (c, p) → Join p σ.rest r' →
      ∃ r'', Join p τ.rest r'' ∧ R ((σ.dropThr s).setRest r') ((τ.dropThr s).setRest r'')) :
    ∃ τ', Step M sem τ g' s B N τ' ∧ R σ' τ' := by
  cases h with
  | base ht he hpe hact hj' =>
    exact ⟨_, Step.base (hs.trans ht) (hprod _ he) hpe hact hj', hc.setThr _ _ hR hok⟩
  | @fork P Q κ p pc pp pp' z a T' ht hP hpc hsplit hap hao hact hz haz =>
    obtain ⟨hap', hao', hoka⟩ := hfork a z rfl hap hao hz haz
    have hact' : TAct sem τ.toTbl pp (.fork a Q) T' pp' := by rw [htbl]; exact hact
    have hz' : BigJoin (τ.part g') τ.slots z := by
      obtain ⟨e, he, hpe⟩ := hz.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
      rw [Cfg.part_thr_of ht] at hpe
      have hts : Slot.thr s ∈ τ.slots :=
        Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some (hs.trans ht))
      have hpe' : Join (τ.part g' (.thr s)) e z := by
        rw [Cfg.part_thr_of (hs.trans ht)]; exact hpe
      have h1 := BigJoin.put (Finset.notMem_erase _ _) (hprod e he) hpe'
      rwa [Finset.insert_erase hts, Function.update_eq_self] at h1
    exact ⟨_, Step.fork (hs.trans ht) hP hpc hsplit hap' hao' hact' hz' haz,
      hc.setTok Q (hc.setThr _ _ (hc.tbl T' (hc.setThr _ _ hR hoka)) hok) hoka⟩
  | @stop κ p Q ht htk hth hpQ =>
    have hth' : τ.th.val s = some (Q, .running) := by
      rw [show τ.th = σ.th from congrArg Tbl.th htbl]; exact hth
    refine ⟨_, Step.stop (hs.trans ht) (htok.trans htk) hth' hpQ, ?_⟩
    rw [htbl]
    exact hc.dropTok (hc.dropThr (hc.tbl _ hR) hok) hok
  | @stopRest κ p r' Q ht htk hpQ hth hr =>
    obtain ⟨r'', hr'', hR'⟩ := hrest _ _ _ ht hr
    have hth' : τ.th.val s = none := by
      rw [show τ.th = σ.th from congrArg Tbl.th htbl]; exact hth
    exact ⟨_, Step.stopRest (hs.trans ht) (htok.trans htk) hpQ hth' hr'', hc.dropTok hR' hok⟩
  | ret ht => exact ⟨_, Step.ret (hs.trans ht), hc.putOut _ _ (hc.dropThr hR hok) hok⟩
  | @join a κ p pq p' T' ht hact =>
    have hact' : TAct sem τ.toTbl p (.join a pq) T' p' := by rw [htbl]; exact hact
    exact ⟨_, Step.join (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR) hok⟩
  | @detach a κ p p' T' ht hact =>
    have hact' : TAct sem τ.toTbl p (.detach a) T' p' := by rw [htbl]; exact hact
    exact ⟨_, Step.detach (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR) hok⟩
  | @newlock Rf κ p r p' ℓ T' ht hact =>
    have hact' : TAct sem τ.toTbl p (.newlock ℓ Rf r) T' p' := by rw [htbl]; exact hact
    exact ⟨_, Step.newlock (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR) hok⟩
  | @acquire ℓ κ p r p' T' ht hact =>
    have hact' : TAct sem τ.toTbl p (.acquire ℓ r) T' p' := by rw [htbl]; exact hact
    exact ⟨_, Step.acquire (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR) hok⟩
  | @release ℓ κ p r p' T' ht hact =>
    have hact' : TAct sem τ.toTbl p (.release ℓ r) T' p' := by rw [htbl]; exact hact
    exact ⟨_, Step.release (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR) hok⟩
  | @destroy ℓ κ p r p' T' ht hact =>
    have hact' : TAct sem τ.toTbl p (.destroy ℓ r) T' p' := by rw [htbl]; exact hact
    exact ⟨_, Step.destroy (hs.trans ht) hact', hc.setThr _ _ (hc.tbl T' hR) hok⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_carry {R : Cfg 𝔸 S W Fml X → Cfg 𝔸 S W Fml X → Prop} {ok : 𝔸 → Prop}
    (hc : Carries R ok) {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hR : R σ τ) (htbl : τ.toTbl = σ.toTbl)
    (hnew : ∀ l₀, l = .node l₀ → Disjoint l₀.new (σ.pool.dom ∪ σ.out.dom) →
      Disjoint l₀.new (τ.pool.dom ∪ τ.out.dom))
    (hcont : ∀ t x p o, l = .cont t x p o →
      τ.out.val t = σ.out.val t ∧ τ.tok.val t = σ.tok.val t ∧ ok t) :
    ∃ τ', Move sem τ g l τ' g' ∧ R σ' τ' := by
  cases h with
  | quiet h => exact ⟨τ, .quiet h, hR⟩
  | @node _ l₀ T' hact hn =>
    have hact' : EAct sem τ.toTbl g l₀ T' g' := by rw [htbl]; exact hact
    exact ⟨_, .node hact' (hnew l₀ rfl hn), hc.tbl T' hR⟩
  | @cont _ t x p p' ho hpp' hj =>
    obtain ⟨e, ek, hokt⟩ := hcont _ _ _ _ rfl
    have hpt : τ.tokPart t = σ.tokPart t := by
      unfold Cfg.tokPart
      rw [ek]
    have hm := Move.cont (sem := sem) (g := g) (g' := g') (e.trans ho)
      (by rw [hpt]; exact hpp') hj
    rw [ek] at hm
    exact ⟨_, hm, hc.dropTok (hc.dropOut hR hokt) hokt⟩

end Pool

end SSA
