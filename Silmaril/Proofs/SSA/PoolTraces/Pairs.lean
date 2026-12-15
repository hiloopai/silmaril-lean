module

public import Silmaril.SSA.PoolTraces.Pairs.Defs

/-! Synchronized split and merge. Uses Neel Krishnaswami's step lemmas
for SSA pools. Cancellation identifies the two readings of a successor. -/

public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {E : Env 𝔸 W Fml X} {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {σ τ a b c : Cfg 𝔸 S W Fml X} {s s' : Whole S E} {v v' : PairState S E}

section Splits
omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

private theorem cancelMix {α β : Type*} {m i j k : FMap α β}
    (h : Mix m i k) (g : Mix m j k) : i = j := by
  apply FMap.ext_val
  funext t
  rcases h t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases g t with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · exact h1.symm.trans g1
  · exact h1.symm.trans (g1.trans (h2.trans g2.symm))
  · exact h2.trans (g2.symm.trans (h1.symm.trans g1))
  · exact h2.trans g2.symm

private theorem cancelLeft (h : Split σ a b) (g : Split σ c b) : a = c := by
  obtain ⟨T, p, k, o, r⟩ := a
  obtain ⟨T', p', k', o', r'⟩ := c
  obtain rfl : T = T' := h.tbl.trans g.tbl.symm
  obtain rfl : p = p' := cancelMix h.pool g.pool
  obtain rfl : k = k' := cancelMix h.tok g.tok
  obtain rfl : o = o' := cancelMix h.out g.out
  obtain rfl : r = r' := join_cancel h.rest g.rest
  rfl

private theorem flipSplit (h : Split σ a b) :
    Split σ (b.withTbl σ.toTbl) (bare a) :=
  ⟨rfl, rfl, h.pool.symm, h.tok.symm, h.tokR, h.tokL, h.out.symm, join_comm h.rest⟩

private theorem cancelRight (h : Split σ a b) (g : Split σ a c) : b = c := by
  have hh := congrArg bare (cancelLeft (flipSplit h) (flipSplit g))
  change b.withTbl Tbl.nil = c.withTbl Tbl.nil at hh
  conv at hh =>
    lhs; rw [← h.nil]
  conv at hh =>
    rhs; rw [← g.nil]
  exact hh

theorem swap (h : Aligned sem s v) : Aligned sem s v.swap := by
  have hs := flipSplit h.split
  rw [← h.split.tbl, h.table] at hs
  exact ⟨h.names, h.outer, h.table.symm, hs, h.rightPart, h.leftPart, h.fits, h.ids⟩

theorem align {D : Finset 𝔸} {q : E.Q} (h : Split σ a b)
    (hf : Fits sem σ (E.part q)) (hi : σ.pool.dom ∪ σ.out.dom ⊆ D) :
    ∃ g k, Aligned sem (D, σ, q) (⟨D, a, b.withTbl σ.toTbl, g, k, q⟩ : PairState S E) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨g, hg⟩ := h.side_exists hz.prod
  obtain ⟨k, hk⟩ := (flipSplit h).side_exists hz.prod
  have e : bare (b.withTbl σ.toTbl) = b := by
    change b.withTbl Tbl.nil = b
    rw [← h.nil]
    rfl
  refine ⟨g, k, rfl, rfl, h.tbl, ?_, ?_, hk, ⟨z, hz⟩, hi⟩
  · exact e.symm ▸ h
  · exact e.symm ▸ hg

end Splits



omit [Nominal 𝔸 X] in
private theorem passive {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    {g g' : Part 𝔸 W Fml} (hs : BStep M sem a t B N l b) (hm : Move sem σ g l τ g') :
    τ = σ.withTbl τ.toTbl := by
  cases l with
  | quiet => rw [hm.quiet_inv.1]; rfl
  | node _ => obtain ⟨_, _, _, rfl⟩ := hm.node_inv; rfl
  | cont _ _ _ _ => cases hs

private theorem splitActive (hw : NomSepAlg.W1 𝔸 W) {D B N : Finset 𝔸} {q : E.Q} {z : Part 𝔸 W Fml}
    {t : 𝔸} (h : Aligned sem (D, σ, q) v) (hf : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) t B N τ) (hd : Disjoint B (D ∪ supp z.1))
    (hg : Good M sem D σ (E.part q)) (ht : t ∈ v.left.pool.dom) :
    ∃ v', Acting M sem E v v' ∧ Aligned sem (D ∪ N ∪ supp z.1, τ, q) v' := by
  obtain ⟨D₀, x, y, g, k, q₀⟩ := v
  obtain rfl : D₀ = D := h.names.symm
  obtain rfl : q₀ = q := h.outer.symm
  obtain ⟨⟨u, p⟩, hu⟩ := FMap.mem_dom_iff.mp ht
  have hL : Split σ x (bare y) := h.split
  have hR : Split σ y (bare x) := (swap h).split
  obtain ⟨x', hx, hL'⟩ := hs.split_left hL h.leftPart hf hu
  obtain ⟨b', k', l, y', hb, hk, hm, hR'⟩ := hs.split_right hw hR h.rightPart hf
    (hg.safe t u p (hL.pool.left hu)) (hd.mono_right Finset.subset_union_left) hu
  have ey : y' = y.withTbl x'.toTbl := (passive hb hm).trans
    (congrArg y.withTbl (hR'.tbl.trans hL'.tbl.symm))
  subst y'
  have hflip := flipSplit hL'
  rw [← hL'.tbl] at hflip
  obtain rfl : b' = bare x' := cancelRight hR' hflip
  obtain ⟨z', hf'⟩ := hs.fits ⟨z, hf⟩
  exact ⟨_, .mk (hL.fitsAt_left h.leftPart hf) (hR.fitsAt_left h.rightPart hf)
    hx hd hb hm ⟨z', hR'.fitsAt_left hk hf'⟩ hk, rfl, rfl, rfl, hL', h.leftPart, hk,
    ⟨z', hf'⟩, hs.ids.trans ((Finset.union_subset_union_left h.ids).trans Finset.subset_union_left)⟩

section Outer
omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

private def receive (x : Cfg 𝔸 S W Fml X) : MvLbl 𝔸 W Fml X → Cfg 𝔸 S W Fml X
  | .cont t _ _ _ => if t ∈ x.out.dom then bare ((x.dropOut t).dropTok t) else bare x
  | _ => bare x

private theorem unique (h : Aligned sem s v) (h' : Aligned sem s v')
    (he : bare v.right = bare v'.right) : v = v' := by
  have hx := cancelLeft h.split (he.symm ▸ h'.split)
  have hy : v.right = v'.right := by
    have e := congrArg (fun a => a.withTbl s.2.1.toTbl) he
    conv at e =>
      lhs; rw [← h.split.tbl, h.table]
    conv at e =>
      rhs; rw [← h'.split.tbl, h'.table]
    exact e
  have hq := h.outer.symm.trans h'.outer
  have hg := h.leftPart
  have hk := h.rightPart
  rw [hy, hq] at hg
  rw [hx, hq] at hk
  have e := h.names.symm.trans h'.names
  have eg := hg.func h'.leftPart
  have ek := hk.func h'.rightPart
  cases v; cases v'; cases e; cases hx; cases hy; cases eg; cases ek; cases hq; rfl

private theorem splitOuter {D D' B N : Finset 𝔸} {q q' : E.Q} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (h : Aligned sem (D, σ, q) v) (hd : D ⊆ D') (he : E.move q B N l acc q')
    (hm : Move sem σ (E.part q) l τ (E.part q')) (hf : Fits sem τ (E.part q')) :
    ∃ v', Aligned sem (D', τ, q') v' ∧ Sees sem v v' B N l acc ∧
      bare v'.left = receive v.left l ∧ bare v'.right = receive v.right l := by
  obtain ⟨D₀, x, y, g, k, q₀⟩ := v
  obtain rfl : D₀ = D := h.names.symm
  obtain rfl : q₀ = q := h.outer.symm
  have hL : Split σ x (bare y) := h.split
  have hi : τ.pool.dom ∪ τ.out.dom ⊆ D' := by
    rw [hm.ids.1]
    exact (Finset.union_subset_union_right hm.ids.2).trans (h.ids.trans hd)
  rcases hm.split_env hf hL h.leftPart with ⟨x', g', hs, hg, hm', hn⟩ | ⟨t, z, p, r, rfl, ho, hj, hj', hs, hg⟩
  · obtain ⟨g₀, k', ha⟩ := align (E := E) hs hf hi
    obtain rfl : g₀ = g' := ha.leftPart.func hg
    obtain ⟨w, hw⟩ := hf
    refine ⟨_, ha, ⟨l, .env ⟨rfl, he⟩ hn hm.ok hg, hm', w, hs.fitsAt_left hg hw⟩, ?_⟩
    change bare x' = receive x l ∧ bare y = receive y l
    cases l with
    | quiet => rw [hm'.quiet_inv.1]; exact ⟨rfl, rfl⟩
    | node _ => obtain ⟨_, _, _, rfl⟩ := hm'.node_inv; exact ⟨rfl, rfl⟩
    | cont t z p o =>
      obtain ⟨ho, _, _, rfl⟩ := hm'.cont_inv
      have hx : t ∈ x.out.dom := FMap.mem_dom_of_eq_some ho
      have hy : t ∉ y.out.dom := FMap.not_mem_dom_iff.mpr (hL.out.right_none ho)
      simp only [receive, ite_eq_left hx, ite_eq_right hy, and_self]
  · obtain ⟨g₀, k', ha⟩ := align (E := E) hs hf hi
    obtain rfl : g₀ = g := ha.leftPart.func hg
    obtain ⟨w, hw⟩ := hf
    refine ⟨_, ha, ⟨.quiet, .take ⟨rfl, he⟩ ho hj hj' hg, .quiet rfl, w, hs.fitsAt_left hg hw⟩, ?_⟩
    have hx : t ∉ x.out.dom := FMap.not_mem_dom_iff.mpr (hL.out.left_none ho)
    have hy : t ∈ y.out.dom := FMap.mem_dom_of_eq_some ho
    simp only [receive, ite_eq_right hx, ite_eq_left hy, true_and]
    rfl

end Outer

private structure Exact {α β : Type u} (U : Sys α) (V : Sys β) (R : α → β → Prop) : Prop where
  step : ∀ s v t, R s v → U.step s t → ∃ w, V.step v w ∧ R t w
  move : ∀ s v b t, R s v → U.move s b t → ∃ w, V.move v b w ∧ R t w
  bot : ∀ s v, R s v → U.bot s → V.bot v

private theorem Exact.sim {α β : Type u} {U : Sys α} {V : Sys β} {R : α → β → Prop}
    (h : Exact U V R) : Sys.Sim U V R where
  step := h.step
  move s v b t hr hm := by
    obtain ⟨w, hw, ht⟩ := h.move s v b t hr hm
    exact ⟨b, w, hw, id, ht⟩
  bot := h.bot

private theorem Exact.runs {α β : Type u} {U : Sys α} {V : Sys β} {R : α → β → Prop}
    (h : Exact U V R) {xs : ℕ → α} {ticks : ℕ → Tick} {v : β} (h₀ : R (xs 0) v)
    (hr : Runs U ticks xs) :
    ∃ ys, ys 0 = v ∧ Runs V ticks ys ∧ ∀ n, R (xs n) (ys n) := by
  let P := fun n => {x : β // R (xs n) x}
  have hn : ∀ n (x : P n), ∃ y : P (n + 1), (ticks n).rel V x.val y.val := by
    intro n x
    have ht := hr n
    cases he : ticks n <;> rw [he] at ht
    · change xs n = xs (n + 1) at ht
      exact ⟨⟨x.val, ht ▸ x.property⟩, rfl⟩
    · obtain ⟨w, hw, ha⟩ := h.step _ _ _ x.property ht
      exact ⟨⟨w, ha⟩, hw⟩
    · obtain ⟨w, hw, ha⟩ := h.move _ _ _ _ x.property ht
      exact ⟨⟨w, ha⟩, hw⟩
  choose f hf using hn
  let ys : ∀ n, P n := Nat.rec ⟨v, h₀⟩ f
  exact ⟨fun n => (ys n).val, rfl, fun n => hf n (ys n), fun n => (ys n).property⟩

private theorem splitExact (hw : NomSepAlg.W1 𝔸 W) :
    Exact (sys M sem E) (paired M sem E)
      (fun s v => Aligned sem s v ∧ Good M sem s.1 s.2.1 (E.part s.2.2)) where
  step := by
    rintro _ v _ ⟨h, hg⟩ hs
    have hg' := EStep.good hs hg
    cases hs with
    | mk hf hstep hd =>
      rcases h.split.pool.mem_dom.mp hstep.mem_pool with hl | hr
      · obtain ⟨v', hh, ha⟩ := splitActive hw h hf hstep hd hg hl
        exact ⟨v', .inl hh, ha, hg'⟩
      · obtain ⟨v', hh, ha⟩ := splitActive hw (swap h) hf hstep hd hg hr
        exact ⟨v'.swap, .inr hh, swap ha, hg'⟩
  move := by
    rintro _ v b _ ⟨h, hg⟩ hm
    have hg' := EMove.good hm hg
    cases hm with
    | @mk D σ τ q q' B N l z hf he hmv hf' hd =>
      have hD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
      obtain ⟨v₁, h₁, m₁, _, e₁⟩ := splitOuter h hD he hmv hf'
      obtain ⟨v₂, h₂, m₂, e₂, _⟩ := splitOuter (swap h) hD he hmv hf'
      have hv : v₁ = v₂.swap := unique h₁ (swap h₂) (e₁.trans e₂.symm)
      have hq : q = v.outer := h.outer
      have hn : D = v.names := h.names
      rw [hq] at hf
      refine ⟨v₁, ⟨B, N, l, z, h.split.fitsAt_left h.leftPart hf,
        (swap h).split.fitsAt_left h.rightPart hf, hn ▸ hd, ?_, h₁.table, m₁, ?_⟩, h₁, hg'⟩
      · rw [← hn]; exact h₁.names.symm
      · rw [hv]; exact m₂
  bot _ _ h := h.1.split.atBot_iff.mp

omit [Nominal 𝔸 X] in
private theorem mergeActive (ha : Acting M sem E v v') (h : Aligned sem s v) :
    ∃ t, (sys M sem E).step s t ∧ Aligned sem t v' := by
  obtain ⟨D₀, σ, q₀⟩ := s
  cases ha with
  | @mk D a b a' g k k' q t B N z l hf _ hs hd _ _ _ hk' =>
    obtain rfl : D₀ = D := h.names
    obtain rfl : q₀ = q := h.outer
    obtain ⟨_, hf₀⟩ := h.fits
    have hF := h.split.fitsAt_of_left h.leftPart hf₀.out hf
    have hi := (Finset.union_subset_union h.split.pool_sub_right h.split.out_sub_right).trans h.ids
    obtain ⟨τ, hs', hp⟩ := hs.merge_left h.split h.leftPart hF
      (hd.mono_right (hi.trans Finset.subset_union_left))
    exact ⟨_, .mk hF hs' hd, rfl, rfl, rfl, hp, h.leftPart, hk', hs'.fits ⟨z, hF⟩,
      hs'.ids.trans ((Finset.union_subset_union_left h.ids).trans Finset.subset_union_left)⟩

section Outside
omit [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

private theorem envInv {E' : Env 𝔸 W Fml X} {q q' : E'.Q} {g g' : Part 𝔸 W Fml}
    {B N l acc} (h : BsEnv sem E' (a, g, q) B N l acc (b, g', q')) :
    BigJoin (b.part (E'.part q')) b.slots g' ∧
      ((b = a ∧ E'.move q B N l acc q' ∧
          (∀ l₀, l = .node l₀ → Disjoint l₀.new (a.pool.dom ∪ a.out.dom)) ∧
          MvOk sem (E'.part q) l (E'.part q')) ∨
        ∃ t x r r', b = (a.dropOut t).dropTok t ∧ l = .quiet ∧ g' = g ∧
          E'.move q B N (.cont t x r (a.tok.val t)) acc q' ∧ a.out.val t = some (x, r) ∧
          Join r (a.tokPart t) r' ∧ Join (E'.part q) r' (E'.part q')) := by
  cases h with
  | env hm hn hok hg => exact ⟨hg, .inl ⟨rfl, hm, hn, hok⟩⟩
  | take hm ho hj hj' hg => exact ⟨hg, .inr ⟨_, _, _, _, rfl, rfl, rfl, hm, ho, hj, hj'⟩⟩

private theorem side {B N l acc} (h : Sees sem v v' B N l acc) :
    BigJoin ((bare v'.right).part (E.part v'.outer)) (bare v'.right).slots v'.leftPart := by
  obtain ⟨a, hm, _, _⟩ := h
  exact (envInv hm).1

private theorem restore {B N l acc} (h : Sees sem v v' B N l acc)
    (hp : Split σ v.left (bare v.right))
    (hg : BigJoin ((bare v.right).part (E.part v.outer)) (bare v.right).slots v.leftPart) :
    E.move v.outer B N l acc v'.outer ∧ ∃ τ,
      Move sem σ (E.part v.outer) l τ (E.part v'.outer) ∧ Split τ v'.left (bare v'.right) := by
  obtain ⟨a, hm, hmv, _⟩ := h
  obtain ⟨hg', h'⟩ := envInv hm
  rcases h' with ⟨he, ⟨rfl, hmvE⟩, hn, hok⟩ | ⟨t, x, r, r', he, rfl, _, ⟨hl, hmvE⟩, ho, hj, hj'⟩
  · rw [he] at hg' ⊢
    exact ⟨hmvE, hmv.merge_env hok hn hp hg hg'⟩
  · subst l
    rw [he, hmv.quiet_inv.1]
    have ht := FMap.mem_dom_of_eq_some ho
    have hp' := (hp.dropOut_right (hp.out.left_none ho)).dropTok_right
      (hp.tokL t (Finset.mem_union_right _ ht))
    refine ⟨hmvE, _, ?_, hp'⟩
    rw [hp.tokPart_right_out ht] at hj
    rw [hp.tok_right_out ht]
    exact .cont (hp.out.right ho) hj hj'

end Outside

omit [Nominal 𝔸 X] in
private theorem mergeExact :
    Exact (paired M sem E) (sys M sem E) (fun v s => Aligned sem s v) where
  step := by
    rintro v s v' h (ha | ha)
    · exact mergeActive ha h
    · obtain ⟨t, hs, ht⟩ := mergeActive ha (swap h)
      exact ⟨t, hs, swap ht⟩
  move := by
    rintro v ⟨D, σ, q⟩ acc v' h ⟨B, N, l, z, hf, _, hd, hn, ht, hl, hr⟩
    obtain rfl : D = v.names := h.names
    obtain rfl : q = v.outer := h.outer
    obtain ⟨_, hf₀⟩ := h.fits
    have hF := h.split.fitsAt_of_left h.leftPart hf₀.out hf
    obtain ⟨he, τ, hm, hp⟩ := restore hl h.split h.leftPart
    have hL := side hl
    obtain ⟨_, _, _, z', hf'⟩ := hl
    have hfit : Fits sem τ (E.part v'.outer) :=
      ⟨z', hp.fitsAt_of_left hL (hm.out_disj hF.out) hf'⟩
    refine ⟨_, .mk hF he hm hfit hd, hn.symm, rfl, ht, hp, hL, side hr, hfit, ?_⟩
    rw [hm.ids.1, hn]
    exact (Finset.union_subset_union_right hm.ids.2).trans
      ((h.ids.trans Finset.subset_union_left).trans Finset.subset_union_left)
  bot _ _ h := h.split.atBot_iff.mpr

omit [Nominal 𝔸 X] in
theorem acting_views (h : Acting M sem E v v') :
    (W3 M sem E).a v.view v'.view ∧ (W3 M sem E).b v.swap.view v'.swap.view := by
  cases h with
  | mk hf hf₂ hs hd hb hm hf' hg =>
    exact ⟨.mk hf hs hd, .mk hf₂ (.mk hb hg) hm hf' hd⟩

omit [Nominal 𝔸 X] in
private theorem sees_view {B N l b z} (h : Sees sem v v' B N l b)
    (hf : FitsAt sem v.left v.leftPart z) (hd : Disjoint B (v.names ∪ supp z.1))
    (hn : v'.names = v.names ∪ N ∪ supp z.1) : (W3 M sem E).m v.view b v'.view := by
  obtain ⟨a, hm, hm', hf'⟩ := h
  obtain ⟨hg, he⟩ := envInv hm
  have he' : BsEnv sem E v.view.2.2 B N a b v'.view.2.2 := by
    change BsEnv sem E (bare v.right, v.leftPart, v.outer) B N a b
      (bare v'.right, v'.leftPart, v'.outer)
    rcases he with ⟨eq, he₀, hn, hok⟩ | ⟨t, x, r, r', eq, rfl, hk, he₀, ho, hj, hj'⟩
    · rw [eq] at hg ⊢
      exact .env he₀.2 hn hok hg
    · rw [eq, hk] at hg ⊢
      exact .take he₀.2 ho hj hj' hg
  change (W3 M sem E).m v.view b (v'.names, v'.left, v'.view.2.2)
  rw [hn]
  exact .mk hf he' hm' hf' hd

omit [Nominal 𝔸 X] in
theorem external_views {b : Bool} (h : External sem v b v') :
    (W3 M sem E).m v.view b v'.view ∧ (W3 M sem E).m v.swap.view b v'.swap.view := by
  obtain ⟨_, _, _, _, hl, hr, hd, hn, _, hL, hR⟩ := h
  exact ⟨sees_view hL hl hd hn, sees_view hR hr hd hn⟩

theorem split (hw : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (paired M sem E)
      (fun s v => Aligned sem s v ∧ Good M sem s.1 s.2.1 (E.part s.2.2)) :=
  (splitExact hw).sim

omit [Nominal 𝔸 X] in
theorem merge :
    Sys.Sim (paired M sem E) (sys M sem E) (fun v s => Aligned sem s v) :=
  mergeExact.sim

variable {xs : ℕ → Whole S E} {ys : ℕ → PairState S E} {ticks : ℕ → Tick}

theorem split_run (hw : NomSepAlg.W1 𝔸 W) (h : Aligned sem (xs 0) v)
    (hg : Good M sem (xs 0).1 (xs 0).2.1 (E.part (xs 0).2.2))
    (hr : Runs (sys M sem E) ticks xs) :
    ∃ ys, ys 0 = v ∧ Runs (paired M sem E) ticks ys ∧ ∀ i, Aligned sem (xs i) (ys i) := by
  obtain ⟨ys, he, hy, hh⟩ := (splitExact hw).runs ⟨h, hg⟩ hr
  exact ⟨ys, he, hy, fun i => (hh i).1⟩

omit [Nominal 𝔸 X] in
theorem merge_run (h : Aligned sem s (ys 0)) (hr : Runs (paired M sem E) ticks ys) :
    ∃ xs, xs 0 = s ∧ Runs (sys M sem E) ticks xs ∧ ∀ i, Aligned sem (xs i) (ys i) :=
  mergeExact.runs h hr

omit [Nominal 𝔸 X] in
theorem local_runs (hr : Runs (paired M sem E) ticks ys) :
    Runs (W3 M sem E).joined ticks (fun i => (ys i).view) ∧
    Runs (W3 M sem E).joined ticks (fun i => (ys i).swap.view) := by
  have both (i : ℕ) :
      (ticks i).rel (W3 M sem E).joined (ys i).view (ys (i + 1)).view ∧
      (ticks i).rel (W3 M sem E).joined (ys i).swap.view (ys (i + 1)).swap.view := by
    have ht := hr i
    cases he : ticks i <;> rw [he] at ht
    · change ys i = ys (i + 1) at ht
      rw [ht]
      exact ⟨rfl, rfl⟩
    · rcases ht with ha | ha
      · obtain ⟨hl, hr⟩ := acting_views ha
        exact ⟨.inl hl, .inr hr⟩
      · obtain ⟨hr, hl⟩ := acting_views ha
        exact ⟨.inr hl, .inl hr⟩
    · exact external_views (M := M) ht
  exact ⟨fun i => (both i).1, fun i => (both i).2⟩

end SSA.Pool.PoolTraces.Proofs
