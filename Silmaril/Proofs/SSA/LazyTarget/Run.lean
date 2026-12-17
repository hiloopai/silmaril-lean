module

public import Silmaril.SSA.LazyTarget.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazy.Defs
import Silmaril.SSA.KrishnaswamiPoolLazyInv.Thread.PoolLazyProph.Thms
import Silmaril.SSA.LazyProphecy.Thms
import Silmaril.Proofs.SSA.LazyTarget.Construction

/- Independent Silmaril proof (2026-12-17) for the initial target of (S6) in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15.
   SC/Thread/PoolLazyBack at 4648594c6300d96144a76f874f32d20dd76526cc.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4648594c.SC.Pool.Entry.Proofs

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (stripTok stripTok_empty markHeld_empty LibSt)
open scoped Pointwise ProdAlg

universe u
variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml X Y Z : Type u}

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

/-- If private names have no table entries, agreement rules out a handle
or a lock cell at such a name in the source rest slot. Run tokens need
their own premise. -/
private theorem restKeys {sem : Fml → Set (Part 𝔸 W Fml)} {σ : Cfg 𝔸 S W Fml Z}
    {P : Finset 𝔸} {g : Part 𝔸 W Fml} (fit : Fits sem σ g)
    (apart : Disjoint P (σ.lk.dom ∪ σ.th.dom)) (runs : Disjoint σ.rest.2.2.2.dom P) :
    Disjoint (tkn σ.rest) P := by
  obtain ⟨z, hf⟩ := fit
  obtain ⟨_, _, j⟩ := hf.prod.take Cfg.rest_mem_slots
  obtain ⟨_, th, lk, _⟩ := part_join_iff.mp j
  refine Finset.disjoint_left.mpr fun a ha hp => ?_
  have h := Finset.disjoint_left.mp apart hp
  simp only [tkn, Finset.mem_union] at ha
  rcases ha with (ha | ha) | ha
  · have e : σ.th.val a = none := FMap.not_mem_dom_iff.mp fun hh => h (Finset.mem_union_right _ hh)
    have mem : a ∈ z.2.1.dom := by rw [FMap.join_dom th]; exact Finset.mem_union_left _ ha
    exact (z.2.1.hdom a).mp mem (by rw [hf.agree.hdls, e]; rfl)
  · have e : σ.lk.val a = none := FMap.not_mem_dom_iff.mp fun hh => h (Finset.mem_union_left _ hh)
    have mem : a ∈ z.2.2.1.dom := by rw [FMap.join_dom lk]; exact Finset.mem_union_left _ ha
    exact (z.2.2.1.hdom a).mp mem (by rw [hf.agree.cells, e]; rfl)
  · exact Finset.disjoint_left.mp runs ha hp

private theorem supports_product {ι : Type u} [DecidableEq ι] {f : ι → Part 𝔸 W Fml}
    {s : Finset ι} {z : Part 𝔸 W Fml} {A : Set 𝔸} (h : BigJoin f s z)
    (hs : ∀ i ∈ s, Supports A (f i)) : Supports A z := by
  induction h with
  | empty => exact fun π _ => NomSepAlg.smul_emp π
  | @insert i s r z _ _ hj ih =>
    have h₁ := hs i (Finset.mem_insert_self ..)
    have h₂ := ih fun a ha => hs _ (Finset.mem_insert_of_mem ha)
    intro π hπ
    have h' := NomSepAlg.join_smul π hj
    rw [h₁ π hπ, h₂ π hπ] at h'
    exact join_func h' hj

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {σ : Cfg 𝔸 S W Fml Z} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable [Nominal 𝔸 Z]
  {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {o : LibSt 𝔸 S W Fml Y E.Q}
  {sn B N : Finset 𝔸} {t : 𝔸} {v : Z} {p : Part 𝔸 W Fml} {k : Option Fml}
  {acc : Bool} {q : (Env.lazyOf M sem E G Rs).Q}

/-- From the start over a liberal observer, any first continuation gives an
ordinary rest state. The old observer is unchanged. The initial support
avoids the new stand-ins. The label contributes all names of the transferred
resources, and none of those can be a stand-in. -/
theorem resume
    (perm : (Env.lazyOf M sem E G Rs).move
      (.inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o sn))
      B N (.cont t v p k) acc q) (hs : Supports (↑sn : Set 𝔸) (stripTok o.priv o.prod))
    (fresh : Disjoint sn B) :
    q = .inl (lzOf q) ∧ (lzOf q).env = o ∧ sn ∪ N ⊆ (lzOf q).seen ∧ AtEntry (lzOf q) := by
  rcases q with x | ⟨y, m⟩
  · obtain ⟨ht | hp | ⟨_, h, _⟩, _, hd⟩ := perm
    · obtain ⟨ht, _⟩ := ht
      cases ht with
      | out h _ _ _ _ => exact h.not_cont.elim
      | resume _ _ _ _ hprod =>
        let l := MvLbl.cont t v p k
        let A := (sn ∪ B ∪ l.names) \ (∅ ∪ B)
        have ha : sn ⊆ A := by
          intro a h
          have hh := Finset.disjoint_left.mp fresh h
          simp [A, h, hh]
        have hl : l.names ⊆ A := by
          change Disjoint l.names (∅ ∪ B) at hd
          intro a h
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h, Finset.disjoint_left.mp hd h⟩
        have ho := hs.mono (Finset.coe_subset.mpr ha)
        have ht : t ∈ A := hl (by simp [l, MvLbl.names])
        have hr : Supports (↑A : Set 𝔸) p := supports_iff_supp.mpr fun a h =>
          hl (by simp [l, MvLbl.names, h])
        have hk : Supports (↑A : Set 𝔸) k := supports_iff_supp.mpr fun a h =>
          hl (by simp [l, MvLbl.names, h])
        have htkn : Supports (↑A : Set 𝔸) (optTok W t k) := fun π hπ => by
          rw [smul_optTok, hπ t ht, hk π hπ]
        refine ⟨rfl, rfl, Finset.subset_union_left, rfl, rfl, rfl, rfl, rfl, hprod, ?_, ho⟩
        have he : Supports (↑A : Set 𝔸) (emp : Part 𝔸 W Fml) := fun π _ => NomSepAlg.smul_emp π
        apply supports_product (A := (↑A : Set 𝔸)) hprod
        intro i _
        cases i with
        | env => exact ho
        | rest | out | ent | lock => exact he
        | thr a =>
          by_cases eq : a = t
          · subst a
            simpa [Cfg.part, Cfg.setThr, Cfg.putTok] using hr
          · simpa [Cfg.part, Cfg.setThr, Cfg.putTok, FMap.val_insert_of_ne _ eq] using he
        | tok a =>
          by_cases eq : a = t
          · subst a
            cases k <;> simpa [Cfg.part, Cfg.setThr, Cfg.putTok, Cfg.tokPart] using htkn
          · cases k <;>
              simpa [Cfg.part, Cfg.setThr, Cfg.putTok, Cfg.tokPart, FMap.insert, FMap.erase, eq] using he
    · cases hp.1
    · exact h.not_cont.elim
  · obtain ⟨_, bd, _⟩ := perm
    have need : ∀ (l : MvLbl 𝔸 W Fml Z) (x y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)),
        LzBd x l y → x.wait.Nonempty := by
      intro l x y h
      induction h with
      | one mem _ _ _ => exact ⟨_, mem⟩
      | more _ _ _ _ ih => exact ih
    exact ((need _ _ _ bd).ne_empty rfl).elim

/-- A system move from the lazy start that changes the outbox must take
a result. Its made names are fresh for the initial known set. -/
theorem of_move {σ₀ : Cfg 𝔸 S W Fml Z} {D₀ D : Finset 𝔸}
    (move : (sys M sem (Env.lazyOf M sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o sn))
      acc (D, σ, q)) (out : σ₀.out ≠ σ.out)
    (hs : Supports (↑sn : Set 𝔸) (stripTok o.priv o.prod)) (sub : sn ⊆ D₀) :
    q = .inl (lzOf q) ∧ (lzOf q).env = o ∧ AtEntry (lzOf q) := by
  cases move with
  | mk _ per hm _ fresh =>
    cases hm with
    | quiet | node => exact (out rfl).elim
    | cont =>
      obtain ⟨he, henv, _, hr⟩ := resume per hs (fresh.symm.mono_left (sub.trans Finset.subset_union_left))
      exact ⟨he, henv, hr⟩

/-- When the initial observer remembers all the known names, the successor
remembers the entire new domain. A later prediction cannot target that domain. -/
theorem of_known {σ₀ : Cfg 𝔸 S W Fml Z} {D₀ D : Finset 𝔸}
    (move : (sys M sem (Env.lazyOf M sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀))
      acc (D, σ, q)) (out : σ₀.out ≠ σ.out)
    (known : Known (Env.lazyOf M sem E G Rs) D₀ σ₀
      (.inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀))) :
    q = .inl (lzOf q) ∧ (lzOf q).env = o ∧ D ⊆ (lzOf q).seen ∧ AtEntry (lzOf q) := by
  have hs : Supports (↑D₀ : Set 𝔸) (stripTok o.priv o.prod) := by
    intro π hπ
    have he := Sum.inl.inj (known.state π hπ)
    exact congrArg (fun s : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q) => s.prod) he
  cases move with
  | mk hf per hm _ fresh =>
    cases hm with
    | quiet | node => exact (out rfl).elim
    | cont =>
      obtain ⟨he, henv, hk, hr⟩ := resume per hs (fresh.symm.mono_left Finset.subset_union_left)
      exact ⟨he, henv, Finset.union_subset hk
        ((known.supp_whole hf).trans (Finset.subset_union_left.trans hk)), hr⟩

variable {D : Finset 𝔸}
  {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}

/-- Choose the final list from the run, then construct a target for it.
The first transition supplies the fitting whole. No requirement on marks,
action safety, or the source invariant is needed for the construction. -/
theorem target_of_seq (fz : Z → Y) (h0 : f 0 = ((D, σ, .inl x), ⟨∅⟩))
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hx : AtEntry x)
    (hold : BigJoin (x.env.pool.part (E.part x.env.env)) x.env.pool.slots x.env.prod)
    (hd : Disjoint x.env.pool.pool.dom σ.pool.dom)
    (ha : ∀ s c r, σ.pool.val s = some (c, r) → Disjoint (tkn r) x.env.priv)
    (hj : Disjoint σ.tok.dom x.env.priv) (hr : Disjoint (tkn σ.rest) x.env.priv) :
    ∃ bs : List (𝔸 × 𝔸), (∃ n, ∀ j, n ≤ j → (lzOf (f j).1.2.2).bound = bs) ∧
      (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      let U := (bs.map Prod.snd).toFinset
      let τ := (bdPerm bs • x.pool).withTbl σ.toTbl
      ∃ y z, LzBackT M sem E fz bs ⟨∅⟩ D σ x.shown x (D ∪ U) τ y ∧
        FitsAt sem σ x.shown z ∧ FitsAt sem τ (stripTok y.priv y.prod) z ∧
        y.free = x.env.free ∪ (U \ D) := by
  have init : (lzOf (f 0).1.2.2).boundApart := by
    rw [h0]
    change ∀ c ∈ x.bound, _
    simp [hx.history]
  obtain ⟨_, bs, stab, _, hp⟩ := SSA.V35c1ddb8.SC.Pool.PrAt.of_moves
    (q := fun i => (f i).1.2.2) (fun i => bk_tr_cases (htr i) (hout i)) init
  have fit : Fits sem σ x.shown := by
    have h := htr 0
    rw [h0] at h
    generalize f (0 + 1) = w at h
    rcases h with st | ⟨a, mv, _⟩
    · cases st with | mk hf _ _ => exact ⟨_, hf⟩
    · obtain ⟨u, gh⟩ := w
      cases mv with | mk hf _ _ _ _ => exact ⟨_, hf⟩
  obtain ⟨z, hf⟩ := fit
  have hh := hp 0
  have ho := hout 0
  rw [h0] at hh ho
  obtain ⟨y, hy, fit', he⟩ := target (M := M) fz D hx ho hf hold hd ha hj hr hh
  exact ⟨bs, stab, hp, y, z, hy, hf, fit', he⟩

/-- From a known first handoff with the whole initial domain remembered,
all future targets are new for the post-handoff domain. With the source
invariant at entry, only two extra run-token exclusions are needed to
obtain the author's *full* relation at that index. -/
theorem related_of_known (fz : Z → Y) {own : W → Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml Z} {D₀ : Finset 𝔸}
    (move : (sys M sem (Env.lazyOf M sem E G Rs)).move
      (D₀, σ₀, .inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀))
      acc (D, σ, q)) (out : σ₀.out ≠ σ.out)
    (known : Known (Env.lazyOf M sem E G Rs) D₀ σ₀
      (.inl (SSA.V2a3fbcd1.SC.Pool.LzSt.start S Y (stripTok o.priv o.prod) o D₀)))
    (h0 : f 0 = ((D, σ, q), ⟨∅⟩))
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (inv : BackInvAt M sem E own G Rs (f 0))
    (ht : Disjoint σ.tok.dom o.priv) (hr : Disjoint σ.rest.2.2.2.dom o.priv) :
    ∃ bs, (∀ i, PrAt bs (lzOf (f i).1.2.2)) ∧
      let U := (bs.map Prod.snd).toFinset
      Disjoint U D ∧ ∃ y, y.free = o.free ∪ U ∧
        LzBack M sem E fz own G bs ⟨∅⟩ D σ ((Env.lazyOf M sem E G Rs).part q)
          (lzOf q) (D ∪ U) ((bdPerm bs • (lzOf q).pool).withTbl σ.toTbl) y := by
  obtain ⟨he, he', hk, hx⟩ := of_known move out known
  have fit : Fits sem σ ((Env.lazyOf M sem E G Rs).part q) := by
    cases move with | mk _ _ _ hf _ => exact hf
  rw [h0] at inv
  rw [← he'] at ht hr
  have init : f 0 = ((D, σ, .inl (lzOf q)), ⟨∅⟩) := h0.trans (by rw [← he])
  obtain ⟨bs, _, hp, y, z, hy, _, _, hf⟩ :=
    target_of_seq fz init htr hout hx inv.libProd inv.libThr inv.tsOld ht
      (restKeys fit inv.libPrivApart hr)
  have p := hp 0
  rw [h0] at p
  obtain ⟨pre, eq, proph⟩ := p
  change bs = pre ++ (lzOf q).bound at eq
  erw [hx.history, List.append_nil] at eq
  subst pre
  let U := (bs.map Prod.snd).toFinset
  have dis : Disjoint U D := by
    refine Finset.disjoint_left.mpr fun a ha hm => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact proph.seen b hb (hk hm)
  have es : (Env.lazyOf M sem E G Rs).part q = (lzOf q).shown := by rw [he]; rfl
  refine ⟨bs, hp, dis, y, ?_, LzBack.iff.mpr ⟨?_, inv⟩⟩
  · erw [he', show U \ D = U from Finset.sdiff_eq_self_of_disjoint dis] at hf
    exact hf
  · rwa [es]

end SSA.V4648594c.SC.Pool.Entry.Proofs
