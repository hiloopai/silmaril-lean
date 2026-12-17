module

public import Silmaril.SSA.KrishnaswamiLazyBackOk.Thread.PoolLazyBackCase.Thms
public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawDetach.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyBackOwn.lean
   Revision 292a06459da26711d8b4d83684745d756f962404. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V292a0645.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt LbThr)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem bdPerm_seen {Q : Type u} {pre : List (𝔸 × 𝔸)} {x : LzSt 𝔸 S W Fml Y Q} {D : Finset 𝔸}
    (hP : Proph pre x) (hwD : x.wait ⊆ D) {n : 𝔸} (hn : n ∈ D) :
    bdPerm pre n ∈ D ∪ (pre.map Prod.snd).toFinset := by
  rcases bdPerm_mem pre n with h | h | h
  · rw [h]
    exact Finset.mem_union_left _ hn
  · refine Finset.mem_union_left _ (hwD ?_)
    simp only [List.mem_toFinset, List.mem_map] at h
    obtain ⟨c, hc, hc'⟩ := h
    rw [← hc']
    exact hP.wait c hc
  · exact Finset.mem_union_right _ h

private def Lbl.isLk : SSA.Pool.Lbl 𝔸 W Fml → Bool
  | .newlock _ _ _ => true
  | .acquire _ _ => true
  | .release _ _ => true
  | .destroy _ _ => true
  | _ => false

private theorem _root_.SSA.Pool.TAct.upd {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') :
    (∀ n, n ≠ (Lbl.ent l) → T'.lk.val n = T.lk.val n ∧ T'.th.val n = T.th.val n) ∧
      ((Lbl.isLk l) = true → T'.th = T.th) ∧ ((Lbl.isLk l) = false → T'.lk = T.lk) := by
  cases h <;>
    refine ⟨fun n hn => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp_all [Lbl.isLk, Lbl.ent, Tbl.thIns, Tbl.thDel, Tbl.lkIns, Tbl.lkDel, FMap.val_insert_of_ne,
      FMap.val_erase_of_ne]

private theorem _root_.SSA.Pool.TAct.transfer {T T' T₂ : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') (hlk : (Lbl.isLk l) = true → T₂.lk.val (Lbl.ent l) = T.lk.val (Lbl.ent l))
    (hth : (Lbl.isLk l) = false → T₂.th.val (Lbl.ent l) = T.th.val (Lbl.ent l)) :
    ∃ T₂', TAct sem T₂ p l T₂' p' ∧ ((Lbl.isLk l) = true → T₂'.lk.val (Lbl.ent l) = T'.lk.val (Lbl.ent l)) ∧
      ((Lbl.isLk l) = false → T₂'.th.val (Lbl.ent l) = T'.th.val (Lbl.ent l)) := by
  cases h with
  | fork a Q hn hj =>
    have hth := hth rfl
    exact ⟨_, TAct.fork a Q (hth.trans hn) hj, fun h => absurd h (by simp [Lbl.isLk]),
      fun _ => by simp [Tbl.thIns, Lbl.ent]⟩
  | stop a Q pq h1 h2 h3 =>
    have hth := hth rfl
    exact ⟨_, TAct.stop a Q pq (hth.trans h1) h2 h3, fun h => absurd h (by simp [Lbl.isLk]),
      fun _ => by simp [Tbl.thIns, Lbl.ent]⟩
  | join a Q pq h1 h2 h3 =>
    have hth := hth rfl
    exact ⟨_, TAct.join a Q pq h1 (hth.trans h2) h3, fun h => absurd h (by simp [Lbl.isLk]),
      fun _ => by simp [Tbl.thDel, Lbl.ent]⟩
  | detach a Q e h1 h2 h3 h4 =>
    have hth := hth rfl
    exact ⟨_, TAct.detach a Q e h1 h2 (hth.trans h3) h4, fun h => absurd h (by simp [Lbl.isLk]),
      fun _ => by simp [Tbl.thDel, Lbl.ent]⟩
  | newlock ℓ R pR h1 h2 h3 h4 h5 =>
    have hlk := hlk rfl
    exact ⟨_, TAct.newlock ℓ R pR h1 (hlk.trans h2) h3 h4 h5, fun _ => by simp [Tbl.lkIns, Lbl.ent],
      fun h => absurd h (by simp [Lbl.isLk])⟩
  | acquire ℓ cl r h1 h2 h3 h4 h5 =>
    have hlk := hlk rfl
    exact ⟨_, TAct.acquire ℓ cl r h1 h2 (hlk.trans h3) h4 h5, fun _ => by simp [Tbl.lkIns, Lbl.ent],
      fun h => absurd h (by simp [Lbl.isLk])⟩
  | release ℓ cl pR h1 h2 h3 h4 h5 h6 =>
    have hlk := hlk rfl
    exact ⟨_, TAct.release ℓ cl pR h1 h2 (hlk.trans h3) h4 h5 h6,
      fun _ => by simp [Tbl.lkIns, Lbl.ent], fun h => absurd h (by simp [Lbl.isLk])⟩
  | destroy ℓ R r h1 h2 h3 =>
    have hlk := hlk rfl
    exact ⟨_, TAct.destroy ℓ R r h1 (hlk.trans h2) h3, fun _ => by simp [Tbl.lkDel, Lbl.ent],
      fun h => absurd h (by simp [Lbl.isLk])⟩

omit [Infinite 𝔸] [Nominal 𝔸 Z] in
private theorem BackTbl.update {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x x₁ : LzSt 𝔸 S W Fml Y Q} {σ' σ'' : Cfg 𝔸 S W Fml Y} {ℓ : 𝔸}
    (h : BackTbl ρ Pc σ x σ') (hℓ : ρ ℓ = ℓ)
    (hlk : ∀ n, n ≠ ℓ → x₁.pool.lk.val n = x.pool.lk.val n)
    (hth : ∀ n, n ≠ ℓ → x₁.pool.th.val n = x.pool.th.val n)
    (hpr : ∀ n, n ≠ ℓ → (n ∈ x₁.priv ↔ n ∈ x.priv))
    (hpl : ∀ n, n ≠ ℓ → (n ∈ x₁.park.2.2.1.dom ↔ n ∈ x.park.2.2.1.dom))
    (hph : ∀ n, n ≠ ℓ → (n ∈ x₁.park.2.1.dom ↔ n ∈ x.park.2.1.dom))
    (hlk' : ∀ n, n ≠ ℓ → σ''.lk.val n = σ'.lk.val n)
    (hth' : ∀ n, n ≠ ℓ → σ''.th.val n = σ'.th.val n)
    (hatl : σ''.lk.val ℓ =
      match (ρ • x₁.pool).lk.val ℓ with
      | some e => if ℓ ∈ x₁.priv ∨ e.2.isHeld = false then some e else σ.lk.val ℓ
      | none => if ℓ ∈ Pc ∨ ℓ ∈ x₁.park.2.2.1.dom then none else σ.lk.val ℓ)
    (hatt : σ''.th.val ℓ =
      if ℓ ∈ (ρ • x₁.pool).th.dom then
        (if ℓ ∈ x₁.priv ∨ ℓ ∈ σ.th.dom then (ρ • x₁.pool).th.val ℓ else none)
      else if ℓ ∈ Pc ∨ ℓ ∈ x₁.park.2.1.dom then none else σ.th.val ℓ) :
    BackTbl ρ Pc σ x₁ σ'' := by
  have key : ∀ n, n ≠ ℓ → ρ⁻¹ n ≠ ℓ := fun n hn e => hn (by
    have : ρ (ρ⁻¹ n) = ρ ℓ := by rw [e]
    rwa [FinPerm.apply_inv_self, hℓ] at this)
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_cases hn : n = ℓ
    · subst hn; exact hatl
    have e1 : (ρ • x₁.pool).lk.val n = (ρ • x.pool).lk.val n := by
      show (ρ • x₁.pool.lk).val n = (ρ • x.pool.lk).val n
      rw [FMap.smul_val, FMap.smul_val, hlk _ (key n hn)]
    rw [hlk' n hn, h.lk n, e1]
    cases (ρ • x.pool).lk.val n with
    | some e => simp only [hpr n hn]
    | none => simp only [hpl n hn]
  · by_cases hn : n = ℓ
    · subst hn; exact hatt
    have e1 : (ρ • x₁.pool).th.val n = (ρ • x.pool).th.val n := by
      show (ρ • x₁.pool.th).val n = (ρ • x.pool.th).val n
      rw [FMap.smul_val, FMap.smul_val, hth _ (key n hn)]
    have e2 : n ∈ (ρ • x₁.pool).th.dom ↔ n ∈ (ρ • x.pool).th.dom := by
      rw [FMap.hdom, FMap.hdom, e1]
    rw [hth' n hn, h.th n]
    simp only [e1, e2, hpr n hn, hph n hn]

omit [DecidableEq 𝔸] in
omit [Infinite 𝔸] in
private theorem Lbl.isLk_smul (π : FinPerm 𝔸) (l : SSA.Pool.Lbl 𝔸 W Fml) : (Lbl.isLk (π • l)) = (Lbl.isLk l) := by
  cases l <;> rfl

omit [DecidableEq 𝔸] in
omit [Infinite 𝔸] in
private theorem Lbl.ent_smul (π : FinPerm 𝔸) (l : SSA.Pool.Lbl 𝔸 W Fml) : (Lbl.ent (π • l)) = π (Lbl.ent l) := by
  cases l <;> rfl

omit [Nominal 𝔸 Z] in
private theorem own_node {gh : BkGh 𝔸} {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {T₁ T' : Tbl 𝔸 W Fml} {k₀ k' r' g₁' g₀ : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R Y} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hy : y.pool.pool.val s = some (c, p)) (hn : NodeOf c l B N c')
    (hact : TAct sem T₁ p l T' p')
    (hj : Join y.pool.rest k₀ r') (hjk : Join y.park k₀ k')
    (hfix : bdPerm pre (Lbl.ent l) = (Lbl.ent l)) (hBl : B ⊆ {(Lbl.ent l)})
    (hT₁ : ∀ n, n ≠ (Lbl.ent l) → T₁.lk.val n = y.pool.lk.val n ∧ T₁.th.val n = y.pool.th.val n)
    (hT₁l : (Lbl.isLk l) = true → T₁.th = y.pool.th) (hT₁t : (Lbl.isLk l) = false → T₁.lk = y.pool.lk)
    (hk₀ : ((Lbl.isLk l) = true → k₀.2.1.dom = ∅) ∧ ((Lbl.isLk l) = false → k₀.2.2.1.dom = ∅) ∧
      k₀.2.1.dom ⊆ {(Lbl.ent l)} ∧ k₀.2.2.1.dom ⊆ {(Lbl.ent l)})
    (hA : (Lbl.isLk l) = true → σ'.lk.val (Lbl.ent l) = (T₁.lk.val (Lbl.ent l)).map (bdPerm pre • ·))
    (hA' : (Lbl.isLk l) = false → σ'.th.val (Lbl.ent l) = (T₁.th.val (Lbl.ent l)).map (bdPerm pre • ·))
    (hatL : (Lbl.isLk l) = true → (T'.lk.val (Lbl.ent l)).map (bdPerm pre • ·) =
      match (T'.lk.val (Lbl.ent l)).map (bdPerm pre • ·) with
      | some e => if (Lbl.ent l) ∈ y.priv ∪ B ∨ e.2.isHeld = false then some e else σ.lk.val (Lbl.ent l)
      | none => if (Lbl.ent l) ∈ gh.Pc ∨ (Lbl.ent l) ∈ k'.2.2.1.dom then none else σ.lk.val (Lbl.ent l))
    (hatT : (Lbl.isLk l) = false → (T'.th.val (Lbl.ent l)).map (bdPerm pre • ·) =
      if (Lbl.ent l) ∈ T'.th.dom then
        (if (Lbl.ent l) ∈ y.priv ∪ B ∨ (Lbl.ent l) ∈ σ.th.dom then (T'.th.val (Lbl.ent l)).map (bdPerm pre • ·)
          else none)
      else if (Lbl.ent l) ∈ gh.Pc ∨ (Lbl.ent l) ∈ k'.2.1.dom then none else σ.th.val (Lbl.ent l))
    (hBth : ∀ n ∈ B, n ∉ y.pool.th.dom)
    (hph : (Lbl.isLk l) = false → ((Lbl.ent l) ∈ y.priv ∨ (Lbl.ent l) ∈ σ.th.dom ∨ (Lbl.ent l) ∉ y.pool.th.dom) ∧
      ((Lbl.ent l) ∈ y.priv ∨ (Lbl.ent l) ∈ σ.th.dom ∨ (Lbl.ent l) ∉ T'.th.dom))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ') :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' g₀ (bdPerm pre s) B (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨((y.pool.withTbl T').setThr s c' p').setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound,
          y.seen ∪ B, k'⟩ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨((y.pool.withTbl T').setThr s c' p').setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound,
          y.seen ∪ B, k'⟩ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  set ρ := bdPerm pre with hρ
  have hBe : (Lbl.isLk l) = false → B = ∅ := by
    intro h; cases hn <;> simp_all [Lbl.isLk]
  have hBρ : B.map ρ.toEmbedding = B := by
    refine FinPerm.map_eq_of_fixes fun a ha => ?_
    rw [Finset.mem_singleton.1 (hBl ha)]
    exact hfix
  -- the node in the target
  have hact₁ := TAct.smul hsem ρ hact
  obtain ⟨T₂', hact₂, hT₂l, hT₂t⟩ := TAct.transfer (T₂ := σ'.toTbl) hact₁
    (fun h => by
      rw [Lbl.isLk_smul] at h
      rw [Lbl.ent_smul, hfix, hA h]
      show _ = (ρ • T₁.lk).val (Lbl.ent l)
      rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfix])
    (fun h => by
      rw [Lbl.isLk_smul] at h
      rw [Lbl.ent_smul, hfix, hA' h]
      show _ = (ρ • T₁.th).val (Lbl.ent l)
      rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfix])
  simp only [Lbl.isLk_smul, Lbl.ent_smul, hfix] at hT₂l hT₂t
  obtain ⟨hU₂, hU₂l, hU₂t⟩ := TAct.upd hact₂
  simp only [Lbl.isLk_smul, Lbl.ent_smul, hfix] at hU₂ hU₂l hU₂t
  obtain ⟨hU', hU'l, hU't⟩ := TAct.upd hact
  have hy' : σ'.pool.val (ρ s) = some (ρ • c, ρ • p) := by
    rw [hPool.pool]
    exact FMap.smul_val_of_some ρ hy
  have hstep := Step.of_nodeOf (M := M) (g := g₀) hy' ((NodeOf.smul ρ hn).cast rfl hBρ rfl rfl) hact₂
  have hval : ∀ {β : Type u} [MulAction (FinPerm 𝔸) β] (m : FMap 𝔸 β),
      (ρ • m).val (Lbl.ent l) = (m.val (Lbl.ent l)).map (ρ • ·) := fun m => by
    rw [FMap.smul_val, FinPerm.inv_apply_of_fixes hfix]
  have hdk := FMap.join_dom (part_join_iff.1 hjk).2.1
  have hdc := FMap.join_dom (part_join_iff.1 hjk).2.2.1
  -- the threads of the table of the rest, after, but at the name of the entry
  have hTth : ∀ n, n ≠ (Lbl.ent l) → T'.th.val n = y.pool.th.val n := fun n hn =>
    ((hU' n hn).2).trans (hT₁ n hn).2
  have hTlk : ∀ n, n ≠ (Lbl.ent l) → T'.lk.val n = y.pool.lk.val n := fun n hn =>
    ((hU' n hn).1).trans (hT₁ n hn).1
  have hBn : ∀ n, n ≠ (Lbl.ent l) → n ∉ B := fun n hn h => hn (Finset.mem_singleton.1 (hBl h))
  refine ⟨_, hstep, ⟨?_, hPool.tok, hPool.out, ?_⟩, ?_⟩
  · show σ'.pool.insert (ρ s) (ρ • c', ρ • p') = ρ • (y.pool.pool.insert s (c', p'))
    rw [FMap.smul_insert, hPool.pool]
    rfl
  · obtain ⟨r₀, ph, hr₀, hph', hrest⟩ := hPool.rest
    obtain ⟨x, hx, hx'⟩ := join_assoc hr₀ hj
    obtain rfl := join_func hx hjk
    refine ⟨r₀, ph, hx', ?_, hrest⟩
    have hset : T'.th.dom.filter (fun a => a ∉ y.priv ∪ B ∧ a ∉ σ.th.dom) =
        y.pool.th.dom.filter (fun a => a ∉ y.priv ∧ a ∉ σ.th.dom) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union, not_or]
      by_cases ha : a = (Lbl.ent l)
      · subst ha
        cases hlk : (Lbl.isLk l)
        · obtain ⟨h1, h2⟩ := hph hlk
          rw [hBe hlk]
          constructor
          · rintro ⟨h3, ⟨h4, -⟩, h5⟩; exfalso; rcases h2 with h2 | h2 | h2 <;> tauto
          · rintro ⟨h3, h4, h5⟩; exfalso; rcases h1 with h1 | h1 | h1 <;> tauto
        · have e : T'.th = y.pool.th := (hU'l hlk).trans (hT₁l hlk)
          rw [e]
          constructor
          · rintro ⟨h3, ⟨h4, -⟩, h5⟩; exact ⟨h3, h4, h5⟩
          · rintro ⟨h3, h4, h5⟩; exact ⟨h3, ⟨h4, fun hb => hBth _ hb h3⟩, h5⟩
      · have e : a ∈ T'.th.dom ↔ a ∈ y.pool.th.dom := by rw [FMap.hdom, FMap.hdom, hTth a ha]
        rw [e]
        constructor
        · rintro ⟨h3, ⟨h4, -⟩, h5⟩; exact ⟨h3, h4, h5⟩
        · rintro ⟨h3, h4, h5⟩; exact ⟨h3, ⟨h4, hBn a ha⟩, h5⟩
    show BigJoin (fun a => ((T'.th.val a).map fun e => e.2.part).getD emp)
      (T'.th.dom.filter fun a => a ∉ y.priv ∪ B ∧ a ∉ σ.th.dom) ph
    rw [hset]
    refine hph'.congr fun a ha => ?_
    obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.1 ha
    by_cases hae : a = (Lbl.ent l)
    · subst hae
      cases hlk : (Lbl.isLk l)
      · exfalso; rcases (hph hlk).1 with h | h | h <;> tauto
      · rw [(hU'l hlk).trans (hT₁l hlk)]
    · rw [hTth a hae]
  · refine BackTbl.update hTbl hfix (fun n hn => hTlk n hn) (fun n hn => hTth n hn)
      (fun n hn => by
        show n ∈ y.priv ∪ B ↔ n ∈ y.priv
        simp [hBn n hn])
      (fun n hn => by
        show n ∈ k'.2.2.1.dom ↔ n ∈ y.park.2.2.1.dom
        rw [hdc]
        exact ⟨fun h => (Finset.mem_union.1 h).resolve_right fun h' =>
          hn (Finset.mem_singleton.1 (hk₀.2.2.2 h')), fun h => Finset.mem_union_left _ h⟩)
      (fun n hn => by
        show n ∈ k'.2.1.dom ↔ n ∈ y.park.2.1.dom
        rw [hdk]
        exact ⟨fun h => (Finset.mem_union.1 h).resolve_right fun h' =>
          hn (Finset.mem_singleton.1 (hk₀.2.2.1 h')), fun h => Finset.mem_union_left _ h⟩)
      (fun n hn => (hU₂ n hn).1) (fun n hn => (hU₂ n hn).2) ?_ ?_
    · show T₂'.lk.val (Lbl.ent l) = match (ρ • T'.lk).val (Lbl.ent l) with
        | some e => if (Lbl.ent l) ∈ y.priv ∪ B ∨ e.2.isHeld = false then some e else σ.lk.val (Lbl.ent l)
        | none => if (Lbl.ent l) ∈ gh.Pc ∨ (Lbl.ent l) ∈ k'.2.2.1.dom then none else σ.lk.val (Lbl.ent l)
      rw [hval]
      cases hlk : (Lbl.isLk l)
      · rw [show T₂'.lk.val (Lbl.ent l) = σ'.lk.val (Lbl.ent l) by rw [hU₂t hlk], hTbl.lk,
          (hU't hlk).trans (hT₁t hlk), hBe hlk, Finset.union_empty]
        show _ = match (y.pool.lk.val (Lbl.ent l)).map (ρ • ·) with
          | some e => _ | none => _
        rw [← hval]
        have e : (Lbl.ent l) ∈ k'.2.2.1.dom ↔ (Lbl.ent l) ∈ y.park.2.2.1.dom := by
          rw [hdc, hk₀.2.1 hlk, Finset.union_empty]
        cases (ρ • y.pool.toTbl).lk.val (Lbl.ent l) with
        | some e' => rfl
        | none => simp only [e]
      · rw [hT₂l hlk]
        show (ρ • T'.lk).val (Lbl.ent l) = _
        rw [hval]
        exact hatL hlk
    · show T₂'.th.val (Lbl.ent l) = if (Lbl.ent l) ∈ (ρ • T'.th).dom then
          (if (Lbl.ent l) ∈ y.priv ∪ B ∨ (Lbl.ent l) ∈ σ.th.dom then (ρ • T'.th).val (Lbl.ent l) else none)
        else if (Lbl.ent l) ∈ gh.Pc ∨ (Lbl.ent l) ∈ k'.2.1.dom then none else σ.th.val (Lbl.ent l)
      have hdm : ∀ m : FMap 𝔸 (Fml × ThrE (Part 𝔸 W Fml)), (Lbl.ent l) ∈ (ρ • m).dom ↔ (Lbl.ent l) ∈ m.dom :=
        fun m => by rw [FMap.hdom, FMap.hdom, hval]; simp
      simp only [hval, hdm]
      cases hlk : (Lbl.isLk l)
      · rw [hT₂t hlk]
        show (ρ • T'.th).val (Lbl.ent l) = _
        rw [hval]
        exact hatT hlk
      · rw [show T₂'.th.val (Lbl.ent l) = σ'.th.val (Lbl.ent l) by rw [hU₂l hlk], hTbl.th,
          (hU'l hlk).trans (hT₁l hlk)]
        show (if (Lbl.ent l) ∈ (ρ • y.pool.th).dom then _ else _) = _
        have hv2 : (ρ • y.pool).th.val (Lbl.ent l) = (y.pool.th.val (Lbl.ent l)).map (ρ • ·) := hval _
        simp only [hdm, hv2]
        have e : (Lbl.ent l) ∈ k'.2.1.dom ↔ (Lbl.ent l) ∈ y.park.2.1.dom := by
          rw [hdk, hk₀.1 hlk, Finset.union_empty]
        by_cases hd : (Lbl.ent l) ∈ y.pool.th.dom
        · have hnB : (Lbl.ent l) ∉ B := fun h => hBth _ h hd
          simp only [hd, ite_true, Finset.mem_union, hnB, or_false]
        · simp only [hd, ite_false, e]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem sub_whole_of_thr {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {q : Part 𝔸 W Fml} (hF : FitsAt sem σ g z)
    (ht : σ.pool.val t = some (c, q)) : Sub q z := by
  obtain ⟨e, -, hj⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  exact Sub.of_join_left hj

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem lk_of_held_cell {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t ℓ : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {q q₀ : Part 𝔸 W Fml} {cl : LCell Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, q)) (hq : Join q₀ (cell W ℓ cl) q)
    (hh : cl.held = true) : σ.lk.val ℓ = some (cl.fml, .held) := by
  have hs : Sub (cell W ℓ cl) z := (Sub.of_join_right hq).trans (sub_whole_of_thr hF ht)
  obtain ⟨cz, hcz, -⟩ := cell_sub hs
  have hc := hF.agree.cells ℓ
  cases he : σ.lk.val ℓ with
  | none => rw [he, hcz] at hc; cases hc
  | some e =>
    obtain ⟨R, e2⟩ := e
    rw [he] at hc
    obtain ⟨h1, h2⟩ := cell_sub_full (s := e2.isHeld) (R := R) hs hc
    have : e2.isHeld = true := h2 hh
    cases e2 with
    | free r => cases this
    | held => rw [h1]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem th_of_hdl {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t a : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {q q₀ : Part 𝔸 W Fml} {Q : Fml}
    (hF : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, q)) (hq : Join q₀ (hdl W a Q) q) :
    ∃ e, σ.th.val a = some (Q, e) := by
  have hs : Sub (hdl W a Q) z := (Sub.of_join_right hq).trans (sub_whole_of_thr hF ht)
  have h1 := hdl_sub hs
  have hc := hF.agree.hdls a
  rw [h1] at hc
  cases he : σ.th.val a with
  | none => rw [he] at hc; cases hc
  | some e =>
    rw [he] at hc
    obtain ⟨Q', e'⟩ := e
    have : Q = Q' := congrArg Excl.val (Option.some.inj hc)
    exact ⟨e', by rw [this]⟩

private theorem own_finish (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {D' : Finset 𝔸} {σ' σ'' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml} {s' : 𝔸} {N' : Finset 𝔸}
    (hbs : bs = pre ++ y.bound) (hb₁ : x₁.bound = y.bound) (henv : x₁.env = y.env)
    (hP : Proph pre y) (hP₁ : Proph pre x₁)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hD' : D' ⊆ D ∪ (bs.map Prod.snd).toFinset)
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ x₁
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x₁.env) (E.part x₁.env.env))
    (hyD : Supports (↑D : Set 𝔸) y) (hfit : FitsAt sem σ g z) (hzD : supp z.1 ⊆ D)
    (hout : σ.out = FMap.empty)
    (hst : Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') s' B N' σ'')
    (hBD : Disjoint B D) (hBU : Disjoint B (pre.map Prod.snd).toFinset)
    (hNs : N ⊆ x₁.seen) (hN' : N' ⊆ D ∪ N ∪ supp z.1 ∪ (pre.map Prod.snd).toFinset)
    (hPool₁ : BackPool (bdPerm pre) σ x₁ σ'') (hTbl₁ : BackTbl (bdPerm pre) gh.Pc σ x₁ σ'') :
    ∃ (D'' : Finset 𝔸) (σ₃ : Cfg 𝔸 S W Fml Y) (x'' : LibSt 𝔸 S W Fml Y E.Q),
      LzBackT M sem E fz bs gh (D ∪ N ∪ supp z.1) σ x₁.shown x₁ D'' σ₃ x'' ∧
      (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Reach (D', σ', x') (D'', σ₃, x'') := by
  set U := (pre.map Prod.snd).toFinset with hU
  obtain ⟨-, -, -, hDwait, -, hDbound, -, -⟩ := LzSt.supports_iff.1 hyD
  -- the names of the whole of the target
  obtain ⟨cc, hcc, hgcc⟩ := Cfg.take_env hfit.prod
  have hhe := back_heap_eq hP hPool hTbl hLib hInv hout hcc hF'.prod
  have hz'U : supp z'.1 ⊆ D ∪ U := by
    rw [H.w1 _ _ _ hhe]
    refine Finset.union_subset ?_ ?_
    · have h1 := H.w1 _ _ _ hgcc.1
      exact ((Finset.subset_union_right.trans h1.symm.subset).trans hzD).trans
        Finset.subset_union_left
    · intro n hn
      have hc := supp_fst_subset_part hInv.seenProd (mem_supp_smul.1 hn)
      have e1 : n = bdPerm pre ((bdPerm pre)⁻¹ n) := by simp
      rw [e1]
      exact bdPerm_seen hP hDwait (hInv.seenD hc)
  have hbsU : (bs.map Prod.snd).toFinset ⊆ D ∪ U := by
    intro n hn
    rw [hbs] at hn
    simp only [List.map_append, List.toFinset_append, Finset.mem_union] at hn
    rcases hn with hn | hn
    · exact Finset.mem_union_right _ hn
    · simp only [List.mem_toFinset, List.mem_map] at hn
      obtain ⟨c, hc, rfl⟩ := hn
      exact Finset.mem_union_left _ (hDbound c hc).2
  have hUbs : U ⊆ (bs.map Prod.snd).toFinset := by
    rw [hbs, List.map_append, List.toFinset_append]
    exact Finset.subset_union_left
  have hdisj : Disjoint B (D' ∪ supp z'.1) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    have hnD : n ∉ D := Finset.disjoint_left.1 hBD hn
    have hnU : n ∉ U := Finset.disjoint_left.1 hBU hn
    have : n ∈ D ∪ U := by
      rcases Finset.mem_union.1 hn' with h | h
      · rcases Finset.mem_union.1 (hD' h) with h | h
        · exact Finset.mem_union_left _ h
        · exact hbsU h
      · exact hz'U h
    rcases Finset.mem_union.1 this with h | h
    · exact hnD h
    · exact hnU h
  have hstep : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).step (D', σ', x')
      (D' ∪ N' ∪ supp z'.1, σ'', x') := EStep.mk hF' hst hdisj
  have hDD₁ : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
  refine ⟨_, _, _, ⟨pre, by rw [hb₁]; exact hbs, hP₁, hPool₁, hTbl₁, ?_,
    fun h w hj => LzBack.heap_inl H.valSwap H.ownSupp hInv₁ hP₁ h w hj, ?_, hst.fits ⟨z', hF'⟩⟩,
    Sys.Reach.step hstep⟩
  · -- the liberal environment: the same, with more names known
    rw [henv]
    refine ⟨hLib.pool, hLib.tok, hLib.out, hLib.rest, hLib.lk, hLib.th, hLib.prod, hLib.env,
      ⟨hLib.free.1, ?_, ?_⟩, hLib.priv⟩
    · intro n hn
      rcases Finset.mem_union.1 (hLib.free.2.1 hn) with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨hnU, hnD⟩ := Finset.mem_sdiff.1 h
        refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hnU, fun h₁ => ?_⟩)
        rcases Finset.mem_union.1 h₁ with h₁ | h₁
        · rcases Finset.mem_union.1 h₁ with h₂ | h₂
          · exact hnD h₂
          · rw [hU, List.mem_toFinset, List.mem_map] at hnU
            obtain ⟨c, hc, rfl⟩ := hnU
            exact hP₁.seen c hc (hNs h₂)
        · exact hnD (hzD h₁)
    · intro n hn
      obtain ⟨hnU, hnD₁⟩ := Finset.mem_sdiff.1 hn
      exact hLib.free.2.2 (Finset.mem_sdiff.2 ⟨hnU, fun h => hnD₁ (hDD₁ h)⟩)
  · -- the names known in the target
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact hD'.trans (Finset.union_subset_union hDD₁ subset_rfl)
    · exact hN'.trans (Finset.union_subset_union subset_rfl hUbs)
    · exact hz'U.trans (Finset.union_subset_union hDD₁ hUbs)

private theorem bj_drop {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f f₁ : ι → L}
    {s : Finset ι} {i j : ι} {z z₁ p₀ k : L} (hij : i ≠ j) (hi : i ∈ s) (hjs : j ∈ s)
    (hx : BigJoin f s z) (hx₁ : BigJoin f₁ (s.erase j) z₁)
    (hf : ∀ m ∈ s, m ≠ i → m ≠ j → f₁ m = f m) (hp : Join p₀ k (f i))
    (hp' : Join p₀ (f j) (f₁ i)) : Join z₁ k z := by
  obtain ⟨E, hE, hiE⟩ := hx.take hi
  obtain ⟨e', he', hje'⟩ := hE.take (Finset.mem_erase.2 ⟨hij.symm, hjs⟩)
  have he1 : BigJoin f₁ ((s.erase j).erase i) e' := by
    rw [Finset.erase_right_comm]
    refine he'.congr fun m hm => ?_
    obtain ⟨hmj, hm'⟩ := Finset.mem_erase.1 hm
    obtain ⟨hmi, hm''⟩ := Finset.mem_erase.1 hm'
    exact (hf m hm'' hmi hmj).symm
  obtain ⟨E1, hE1, hiE1⟩ := hx₁.take (Finset.mem_erase.2 ⟨hij, hi⟩)
  obtain rfl := hE1.func he1
  obtain ⟨u, hu, hpu⟩ := join_assoc hp' hiE1
  obtain rfl := join_func hu hje'
  obtain ⟨v, hv, hpv⟩ := join_assoc hp hiE
  obtain ⟨w, hw, hwz⟩ := join_assoc' hpv (join_comm hv)
  obtain rfl := join_func hw hpu
  exact hwz

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem shown_hdl_false {Q₀ : Type u} {y y₁ : LzSt 𝔸 S W Fml Y Q₀} {a : 𝔸} {Q : Fml}
    (h : y₁.shown.2 = y.shown.2) (hz : Join y₁.prod (hdl W a Q) y.prod) (ha : a ∉ y.priv)
    (ha₁ : a ∉ y₁.priv) : False := by
  have e := congrArg (fun q : Part 𝔸 W Fml => q.2.1.val a) (congrArg (fun t => ((emp : W), t)) h)
  simp only [LzSt.shown, markHeld, stripTok, FMap.without, ite_eq_right ha, ite_eq_right ha₁] at e
  have h2 := (part_join_iff.1 hz).2.1
  cases e₁ : y₁.prod.2.1.val a with
  | none =>
    rw [FMap.join_val_left_none h2 e₁] at e
    rw [e₁] at e
    simp [hdl] at e
  | some x =>
    obtain ⟨_, hc, -⟩ := FMap.join_val_some h2 e₁ (FMap.val_single_self a _)
    exact Excl.not_cjoin hc

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem shown_cell_false {Q₀ : Type u} {y y₁ : LzSt 𝔸 S W Fml Y Q₀} {ℓ : 𝔸} {b : Bool}
    {R : Fml} (h : y₁.shown.2 = y.shown.2) (hz : Join y₁.prod (cell W ℓ (LCell.full b R)) y.prod)
    (hℓ : ℓ ∉ y.priv) (hℓ₁ : ℓ ∉ y₁.priv) : False := by
  have e := congrArg (fun q : Part 𝔸 W Fml => q.2.2.1.val ℓ)
    (congrArg (fun t => ((emp : W), t)) h)
  simp only [LzSt.shown, markHeld, stripTok, FMap.mapOn, FMap.without, ite_eq_right hℓ, ite_eq_right hℓ₁] at e
  have h2 := (part_join_iff.1 hz).2.2.1
  cases e₁ : y₁.prod.2.2.1.val ℓ with
  | none =>
    have e₂ : y.prod.2.2.1.val ℓ = some (LCell.full b R) := by
      rw [FMap.join_val_left_none h2 e₁]; simp [cell]
    rw [e₁, e₂] at e
    split_ifs at e <;> simp at e
  | some x =>
    obtain ⟨_, hc, -⟩ := FMap.join_val_some h2 e₁ (FMap.val_single_self ℓ _)
    exact LCell.not_cjoin_full hc

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem own_prod_stopRest {X : Type u} {σ₂ : Cfg 𝔸 S W Fml X} {g P : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Q : Fml}
    (hP : BigJoin (σ₂.part g) σ₂.slots P) (ht : σ₂.pool.val t = some (c, p))
    (htok : σ₂.tok.val t = some Q) :
    ∃ r', Join p σ₂.rest r' ∧ BigJoin ((((σ₂.dropThr t).setRest r').dropTok t).part g)
      (((σ₂.dropThr t).setRest r').dropTok t).slots
      ((P.1, P.2.1, P.2.2.1, P.2.2.2.erase t) : Part 𝔸 W Fml) := by
  have hts : Slot.thr t ∈ σ₂.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨e, E, he, hje, -, hiE⟩ :=
    BigJoin.take2 (i := Slot.rest) (j := Slot.thr t) Cfg.rest_mem_slots hts (by simp) hP
  rw [Cfg.part_thr_of ht] at hje
  obtain ⟨u, hu, hpu⟩ := join_assoc hje (join_comm hiE)
  obtain ⟨x, hx, hxe⟩ := join_assoc' hpu (join_comm hu)
  refine ⟨x, hx, ?_⟩
  have hz₁ : BigJoin (((σ₂.dropThr t).setRest x).part g) ((σ₂.dropThr t).setRest x).slots P := by
    rw [Cfg.part_setRest, Cfg.slots_setRest, Cfg.part_dropThr, Cfg.slots_dropThr]
    exact BigJoin.del2 emp Cfg.rest_mem_slots (by simp) he hxe
  obtain ⟨r, hr', hjr⟩ := Cfg.bigJoin_dropTok t hz₁
  rw [Cfg.tokPart_of (σ := (σ₂.dropThr t).setRest x) htok] at hjr
  obtain rfl := join_runTok_eq hjr
  exact hr'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
private theorem thr_rest_join {X : Type u} {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hP : BigJoin (σ.part g) σ.slots z) (ht : σ.pool.val t = some (c, p)) :
    ∃ r', Join p σ.rest r' := by
  have hts : Slot.thr t ∈ σ.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
  obtain ⟨e, E, -, hje, -, hiE⟩ :=
    BigJoin.take2 (i := Slot.rest) (j := Slot.thr t) Cfg.rest_mem_slots hts (by simp) hP
  rw [Cfg.part_thr_of ht] at hje
  obtain ⟨u, hu, hpu⟩ := join_assoc hje (join_comm hiE)
  obtain ⟨x, hx, -⟩ := join_assoc' hpu (join_comm hu)
  exact ⟨x, hx⟩

omit [DecidableEq 𝔸] in
omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem FMap.supports_of_vals {β : Type*} [MulAction (FinPerm 𝔸) β] {m : FMap 𝔸 β}
    {X : Set 𝔸} (h : ∀ a b, m.val a = some b → a ∈ X ∧ Supports X b) : Supports X m := by
  intro π hπ
  refine FMap.ext_val (funext fun a => ?_)
  rw [FMap.smul_val]
  cases ha : m.val a with
  | none =>
    cases hb : m.val (π⁻¹ a) with
    | none => rfl
    | some b =>
      exfalso
      have e : π (π⁻¹ a) = π⁻¹ a := hπ _ (h _ _ hb).1
      rw [FinPerm.apply_inv_self] at e
      rw [← e, ha] at hb
      cases hb
  | some b =>
    have hX := h a b ha
    rw [FinPerm.inv_apply_of_fixes (hπ a hX.1), ha]
    simp only [Option.map_some, hX.2 π hπ]

private theorem target_supports (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hP : Proph pre y)
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y) :
    Supports (↑(D ∪ (pre.map Prod.snd).toFinset) : Set 𝔸) σ' ∧
      Supports (↑D : Set 𝔸) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') := by
  set U := (pre.map Prod.snd).toFinset with hU
  set ρ := bdPerm pre with hρ
  set X := D ∪ U with hX
  obtain ⟨-, -, hDenv, hDwait, -, -, -, -⟩ := LzSt.supports_iff.1 hyD
  obtain ⟨hDopool, -, hDoenv, -, hDopriv⟩ := LibSt.supports_iff.1 hDenv
  have hDX : (↑D : Set 𝔸) ⊆ ↑X := Finset.coe_subset.2 Finset.subset_union_left
  have hρseen : ∀ n ∈ y.seen, ρ n ∈ X := fun n hn => bdPerm_seen hP hDwait (hInv.seenD hn)
  -- the rest of the source, renamed
  have hρy : Supports (↑X : Set 𝔸) (ρ • y.pool) := by
    refine (hInv.seenPool.smul ρ).mono ?_
    rintro _ ⟨n, hn, rfl⟩
    exact hρseen n hn
  obtain ⟨hρT, hρp, hρo, -, hρt⟩ := Cfg.supports_iff.1 hρy
  obtain ⟨hρl, hρh⟩ := Tbl.supports_iff.1 hρT
  obtain ⟨hσT, -, -, -, -⟩ := Cfg.supports_iff.1 hσD
  obtain ⟨hσl, hσh⟩ := Tbl.supports_iff.1 hσT
  have hval : ∀ {β : Type u} [MulAction (FinPerm 𝔸) β] {m₁ : FMap 𝔸 β} {m₂ : FMap 𝔸 β} {a : 𝔸}
      {b : β}, Supports (↑X : Set 𝔸) m₁ → Supports (↑D : Set 𝔸) m₂ →
      (m₁.val a = some b ∨ m₂.val a = some b) →
      a ∈ (↑X : Set 𝔸) ∧ Supports (↑X : Set 𝔸) b := by
    intro β _ m₁ m₂ a b h₁ h₂ h
    rcases h with h | h
    · exact ⟨FMap.dom_subset_of_supports h₁ (FMap.mem_dom_of_eq_some h), FMap.supports_val h₁ h⟩
    · have h₂' : Supports (↑X : Set 𝔸) m₂ := h₂.mono hDX
      exact ⟨FMap.dom_subset_of_supports h₂' (FMap.mem_dom_of_eq_some h), FMap.supports_val h₂' h⟩
  have hlk : Supports (↑X : Set 𝔸) σ'.lk := FMap.supports_of_vals fun ℓ e he => by
    refine hval hρl hσl ?_
    rw [hTbl.lk ℓ] at he
    revert he
    cases (ρ • y.pool).lk.val ℓ with
    | some e' => dsimp only; split_ifs <;> intro he <;> simp_all
    | none => dsimp only; split_ifs <;> intro he <;> simp_all
  have hth : Supports (↑X : Set 𝔸) σ'.th := FMap.supports_of_vals fun a e he => by
    refine hval hρh hσh ?_
    rw [hTbl.th a] at he
    revert he
    split_ifs <;> intro he <;> simp_all
  -- the rest slot
  have hW := part_W1 (Fml := Fml) H.w1
  obtain ⟨r₀, ph, hr₀, hph, hrest⟩ := hPool.rest
  have hrs : supp y.pool.rest ⊆ y.seen :=
    supports_iff_supp.1 (Cfg.supports_iff.1 hInv.seenPool).2.2.2.1
  have hr₀s : supp r₀ ⊆ y.seen := by
    rw [hW _ _ _ hr₀] at hrs; exact Finset.union_subset_left hrs
  have hTs := Cfg.supports_tbl hInv.seenPool
  have hphs : supp ph ⊆ y.seen := BigJoin.supp_subset hW hph fun a _ => by
    cases hv : y.pool.th.val a with
    | none => simp only [Option.map_none, Option.getD_none, supp_emp]; exact Finset.empty_subset _
    | some e =>
      obtain ⟨Q, e⟩ := e
      have he := (Tbl.supports_th hTs hv).2.2
      cases e with
      | running => simp only [Option.map_some, Option.getD_some, ThrE.part, supp_emp]
                   exact Finset.empty_subset _
      | stopped q => simpa [ThrE.part] using ThrE.supp_of_stopped he
  have hsm : ∀ q : Part 𝔸 W Fml, supp q ⊆ y.seen → supp (ρ • q) ⊆ X := fun q hq n hn => by
    have h := hq (mem_supp_smul.1 hn)
    have e1 : n = ρ (ρ⁻¹ n) := by simp
    rw [e1]; exact hρseen _ h
  have hrest' : Supports (↑X : Set 𝔸) σ'.rest := by
    refine supports_iff_supp.2 ?_
    rw [hW _ _ _ hrest]
    exact Finset.union_subset (hsm _ hr₀s) (hsm _ hphs)
  refine ⟨Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨hlk, hth⟩, ?_, ?_, hrest', ?_⟩, ?_⟩
  · rw [hPool.pool]; exact hρp
  · rw [hPool.out]; exact hρo
  · rw [hPool.tok]; exact hρt
  · -- the part of the liberal environment
    have hsX : Supports (↑D : Set 𝔸) x'.pool := BackLib.supports_pool H.fzEq hLib hDopool hσD hInv.pcD
    have hgE : E.part x'.env = E.part y.env.env := congrArg E.part hLib.env
    have hsgE : Supports (↑D : Set 𝔸) (E.part x'.env) := by
      rw [hgE]
      exact supports_iff_supp.2 (H.named.supp_part (hInv.seenG.trans hInv.seenD) hDoenv)
    have hprod : BigJoin (x'.pool.part (E.part x'.env)) x'.pool.slots x'.prod := by
      rw [hgE]; exact hLib.prod
    have hpr := Cfg.supports_prod hsX hsgE hprod
    have hpv : x'.priv ⊆ D := by
      rw [hLib.priv]; exact Finset.union_subset hDopriv hInv.pcD
    intro π hπ
    show π • stripTok x'.priv x'.prod = stripTok x'.priv x'.prod
    rw [stripTok_smul, FinPerm.map_eq_of_fixes fun a ha => hπ a (Finset.mem_coe.2 (hpv ha)), hpr π hπ]

private theorem own_plain_fork (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml}
    (hT : T₁ = y.pool.toTbl) (hk : k₀ = emp)
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y)
    (_hfit : FitsAt sem σ g z) (_hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B)
    (hfk : ∃ (P Q : Fml) (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p : Part 𝔸 W Fml), y.pool.pool.val s = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  subst hT hk
  obtain rfl : σ₂'.rest = r' := join_func (join_emp _) hj
  obtain rfl : y.park = k' := join_func (join_emp _) hjk
  set ρ := bdPerm pre with hρ
  obtain ⟨P₀, Q₀, κ₀, p₀, h3⟩ := hfk
  have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act}
      {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, y.pool.pool.val s = some (Tree.node a' κ', p') →
      a'.kind = Sum.inr ThrKind.fork := fun h =>
    congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans h3))).1)
  obtain ⟨hσ's, hgx⟩ := target_supports H hP hPool hTbl hLib hInv hσD hyD
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | ret ht =>
    exact absurd (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).1 (Tree.ret_ne_node _ _ _)
  | stop ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stopRest ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | join ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | detach ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | newlock ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | acquire ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | release ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | destroy ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | @fork P Q κ p pc pp pp' z₀ a T' ht hPr hpc hjp hap hao hact hz₀ hza =>
  cases hact with
  | fork _ _ hn hjh =>
  -- the new id: not known, not bound later, fixed by the permutation
  have haD : a ∉ D := fun h => Finset.disjoint_left.1 hBd (Finset.mem_singleton_self a)
    (Finset.mem_union_left _ h)
  have haU : a ∉ (pre.map Prod.snd).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    rintro ⟨c, hc, rfl⟩
    exact hP₁.seen c hc (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have haX : a ∉ D ∪ (pre.map Prod.snd).toFinset := by
    rw [Finset.mem_union, not_or]; exact ⟨haD, haU⟩
  have ha : ρ a = a := hP₁.fix (Finset.mem_union_right _ (Finset.mem_singleton_self a))
    (Finset.disjoint_left.1 hInv₁.privWait (Finset.mem_union_right _ (Finset.mem_singleton_self a)))
  obtain ⟨hσ'T, hσ'p, hσ'o, -, -⟩ := Cfg.supports_iff.1 hσ's
  obtain ⟨hσ'l, hσ'h⟩ := Tbl.supports_iff.1 hσ'T
  have hz's := Cfg.supports_prod hσ's (hgx.mono (Finset.coe_subset.2 Finset.subset_union_left)) hF'.prod
  have hza' : a ∉ z'.2.2.2.dom := fun h => haX (FMap.dom_subset_of_supports
    (fun π hπ => congrArg (fun q : Part 𝔸 W Fml => q.2.2.2) (hz's π hπ)) h)
  have hpa' : a ∉ σ'.pool.dom := fun h => haX (FMap.dom_subset_of_supports hσ'p h)
  have hoa' : a ∉ σ'.out.dom := fun h => haX (FMap.dom_subset_of_supports hσ'o h)
  have hna' : σ'.toTbl.th.val a = none := FMap.val_eq_none fun h => haX (FMap.dom_subset_of_supports hσ'h h)
  have hla' : σ'.lk.val a = none := FMap.val_eq_none fun h => haX (FMap.dom_subset_of_supports hσ'l h)
  -- the step of the target
  have ht₁ : y.pool.pool.val s = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p) := ht
  have ht' := Cfg.pool_smul_node ρ (σ := y.pool) ht₁
  rw [← hPool.pool] at ht'
  have hjh' : Join (ρ • pp) (hdl W a (ρ • Q)) (ρ • pp') := by
    have := NomSepAlg.join_smul ρ hjh
    rwa [smul_hdl, ha] at this
  have hst' := Step.fork (M := M) (g := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') ht'
    (hPr.smul H.semEq ρ) (H.semEq ρ P pc hpc) (NomSepAlg.join_smul ρ hjp) hpa' hoa'
    (TAct.fork (sem := sem) a (ρ • Q) hna' hjh') hF'.prod hza'
  have hsa : s ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some ht₁)
  obtain ⟨r₀, ph, hr₀, hph, hrest⟩ := hPool.rest
  have hsd : a ∉ y.pool.th.dom := fun h => (y.pool.th.hdom a).1 h hn
  refine ⟨_, hst'.cast rfl (by rw [Finset.map_singleton]; show {a} = {ρ a}; rw [ha]) rfl,
    ⟨?_, ?_, hPool.out, r₀, ph, hr₀, ?_, hrest⟩, ?_⟩
  · show (σ'.pool.insert a _).insert (ρ s) _ =
      ρ • ((y.pool.pool.insert a (κ (Sum.inr PUnit.unit), pc)).insert s (κ (Sum.inl a), pp'))
    rw [FMap.smul_insert, FMap.smul_insert, ha, hPool.pool]
    congr 3
    show κ (ρ⁻¹ • Sum.inl a) = κ (Sum.inl a)
    congr 1
    show Sum.inl (ρ⁻¹ a) = Sum.inl a
    rw [FinPerm.inv_apply_of_fixes ha]
  · show σ'.tok.insert a (ρ • Q) = ρ • (y.pool.tok.insert a Q)
    rw [FMap.smul_insert, ha, hPool.tok]
    rfl
  · show BigJoin (fun b => (((y.pool.th.insert a (Q, .running)).val b).map fun e => e.2.part).getD emp)
      ((y.pool.th.insert a (Q, .running)).dom.filter fun b => b ∉ y.priv ∪ {a} ∧ b ∉ σ.th.dom) ph
    rw [FMap.dom_insert, Finset.filter_insert, ite_eq_right (by simp)]
    have hfe : y.pool.th.dom.filter (fun b => b ∉ y.priv ∪ {a} ∧ b ∉ σ.th.dom) =
        y.pool.th.dom.filter (fun b => b ∉ y.priv ∧ b ∉ σ.th.dom) := by
      refine Finset.filter_congr fun b hb => ?_
      have hba : b ≠ a := fun e => hsd (e ▸ hb)
      simp [hba]
    rw [hfe]
    refine hph.congr fun b hb => ?_
    have hba : b ≠ a := fun e => hsd (e ▸ (Finset.mem_filter.1 hb).1)
    rw [FMap.val_insert_of_ne _ hba]
  · have hρx : (ρ • (y.pool.th.insert a (Q, ThrE.running))).val a = some (ρ • Q, .running) := by
      have := FMap.smul_val_of_some ρ (FMap.val_insert_self y.pool.th a (Q, ThrE.running))
      rw [ha] at this
      rw [this]; rfl
    refine BackTbl.update hTbl ha (fun n _ => rfl) (fun n hn => FMap.val_insert_of_ne _ hn _)
      (fun n hn => by simp [hn]) (fun n _ => Iff.rfl) (fun n _ => Iff.rfl) (fun n _ => rfl)
      (fun n hn => FMap.val_insert_of_ne _ hn _) ?_ ?_
    · show σ'.lk.val a = _
      have hl : (ρ • y.pool.lk).val a = none := by
        rw [FMap.smul_val, FinPerm.inv_apply_of_fixes ha]
        have : y.pool.lk.val a = none := FMap.val_eq_none fun h => haD (hInv.seenD
          (FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hInv.seenPool)).1 h))
        rw [this]; rfl
      have hσl : σ.lk.val a = none := FMap.val_eq_none fun h =>
        haD (FMap.dom_subset_of_supports (Tbl.supports_iff.1 (Cfg.supports_tbl hσD)).1 h)
      rw [hla']
      show _ = match (ρ • y.pool.lk).val a with
        | some e => _ | none => _
      rw [hl]
      dsimp only
      rw [hσl]
      exact (ite_self _).symm
    · show (σ'.th.insert a (ρ • Q, .running)).val a = _
      rw [FMap.val_insert_self]
      show _ = if a ∈ (ρ • (y.pool.th.insert a (Q, ThrE.running))).dom then _ else _
      rw [ite_eq_left (by rw [FMap.hdom, hρx]; simp), ite_eq_left (Or.inl (by simp))]
      exact hρx.symm

private theorem own_plain_stopRest (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml}
    (hT : T₁ = y.pool.toTbl) (hk : k₀ = emp)
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (_hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (_hσD : Supports (↑D : Set 𝔸) σ) (_hyD : Supports (↑D : Set 𝔸) y)
    (_hfit : FitsAt sem σ g z) (_hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B)
    (hsr : (∃ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p : Part 𝔸 W Fml), y.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) ∧
      y.pool.th.val s = none) :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  subst hT hk
  obtain rfl : σ₂'.rest = r' := join_func (join_emp _) hj
  obtain rfl : y.park = k' := join_func (join_emp _) hjk
  set ρ := bdPerm pre with hρ
  obtain ⟨⟨κ₀, p₀, h3⟩, hth₀⟩ := hsr
  have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act}
      {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, y.pool.pool.val s = some (Tree.node a' κ', p') →
      a'.kind = Sum.inr ThrKind.stop := fun h =>
    congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans h3))).1)
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | ret ht =>
    exact absurd (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).1 (Tree.ret_ne_node _ _ _)
  | fork ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | join ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | detach ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | newlock ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | acquire ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | release ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | destroy ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stop ht htok hth =>
    have : y.pool.th.val s = none := hth₀
    rw [show (y.pool.withTbl y.pool.toTbl).th.val s = y.pool.th.val s from rfl, this] at hth
    cases hth
  | @stopRest κ p₁ r'' Q ht htok hpQ hth hjr =>
  have ht₁ : y.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p₁) := ht
  have htok₁ : y.pool.tok.val s = some Q := htok
  have hjr₁ : Join p₁ y.pool.rest r'' := hjr
  -- the product after has lost the run token of `s`
  obtain ⟨x₀, hx₀, hbj⟩ := own_prod_stopRest hInv.prodOk ht₁ htok₁
  obtain rfl := join_func hx₀ hjr₁
  have hg₁ : g₁' = ((y.prod.1, y.prod.2.1, y.prod.2.2.1, y.prod.2.2.2.erase s) : Part 𝔸 W Fml) :=
    hprod.func hbj
  -- so `s` is an entry that the rest made: else the part shown would lose the run token
  have hsp : s ∈ y.priv := by
    by_contra hsp
    have e := congrArg (fun q : Part 𝔸 W Fml => q.2.2.2.val s) (congrArg (fun t => ((emp : W), t)) hshown)
    have hsp' : s ∉ y.priv ∪ ∅ := by simpa using hsp
    simp only [LzSt.shown, markHeld, stripTok, FMap.without, ite_eq_right hsp, ite_eq_right hsp'] at e
    rw [hg₁, FMap.val_erase_self, Cfg.tok_whole hInv.prodOk htok₁] at e
    cases e
  have hs : ρ s = s := hP.fix (hInv.seenPriv hsp) (Finset.disjoint_left.1 hInv.privWait hsp)
  have hσs : σ.th.val s = none := FMap.val_eq_none fun h =>
    Finset.disjoint_left.1 hInv.privApart hsp (Finset.mem_union_right _ h)
  -- the step of the target
  have ht' := Cfg.pool_smul_node ρ (σ := y.pool) ht₁
  rw [← hPool.pool] at ht'
  have htok' : σ'.tok.val (ρ s) = some (ρ • Q) := by
    rw [hPool.tok]; exact FMap.smul_val_of_some ρ htok₁
  have hnd : s ∉ (ρ • y.pool).th.dom := by
    intro h
    rw [FMap.hdom] at h
    exact h (by
      show (ρ • y.pool.th).val s = none
      rw [← hs]; exact FMap.smul_val_of_none ρ hth₀)
  have hth' : σ'.th.val (ρ s) = none := by
    rw [hs, hTbl.th s, ite_eq_right hnd]
    split_ifs
    · rfl
    · exact hσs
  obtain ⟨rt, hrt⟩ := thr_rest_join hF'.prod ht'
  have hst' := Step.stopRest (M := M) (g := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') ht' htok'
    (H.semEq ρ Q p₁ hpQ) hth' hrt
  obtain ⟨r₀, ph, hr₀, hph, hrest⟩ := hPool.rest
  obtain ⟨u, hu, hur⟩ := join_assoc' hjr₁ hr₀
  obtain ⟨v, hv, hvr⟩ := join_assoc' hrt hrest
  obtain rfl : v = ρ • u := join_func hv (NomSepAlg.join_smul ρ hu)
  refine ⟨_, hst'.cast rfl (Finset.map_empty _).symm rfl, ⟨?_, ?_, hPool.out, u, ph, hur, ?_, hvr⟩,
    ?_, ?_⟩
  · show σ'.pool.erase (ρ s) = ρ • (y.pool.pool.erase s)
    rw [FMap.smul_erase, hPool.pool]; rfl
  · show σ'.tok.erase (ρ s) = ρ • (y.pool.tok.erase s)
    rw [FMap.smul_erase, hPool.tok]; rfl
  · rw [Finset.union_empty]; exact hph
  · intro n; rw [Finset.union_empty]; exact hTbl.lk n
  · intro n; rw [Finset.union_empty]; exact hTbl.th n

private theorem own_plain (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml}
    (hT : T₁ = y.pool.toTbl) (hk : k₀ = emp)
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y)
    (hfit : FitsAt sem σ g z) (hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B) :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  by_cases hfk : ∃ (P Q : Fml) (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p : Part 𝔸 W Fml), y.pool.pool.val s = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)
  · exact own_plain_fork H hT hk hst hna hj hjk hprod hshown hsup hP hP₁ hPool hTbl hLib hF' hInv hInv₁
      hσD hyD hfit hg hBd hNs hfk
  by_cases hsr : (∃ (κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y)
      (p : Part 𝔸 W Fml), y.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) ∧
      y.pool.th.val s = none
  · exact own_plain_stopRest H hT hk hst hna hj hjk hprod hshown hsup hP hP₁ hPool hTbl hLib hF' hInv hInv₁
      hσD hyD hfit hg hBd hNs hsr
  subst hT hk
  obtain rfl : σ₂'.rest = r' := join_func (join_emp _) hj
  obtain rfl : y.park = k' := join_func (join_emp _) hjk
  set ρ := bdPerm pre with hρ
  have hTs := Tbl.supports_iff.1 (Cfg.supports_iff.1 hInv.seenPool).1
  have hfixL : ∀ ℓ ∈ y.pool.lk.dom, ρ ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTs.1 hℓ)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ y.pool.th.dom, ρ a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTs.2 ha)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_right _ ha))
  have hlkv : ∀ ℓ, (ρ • y.pool).lk.val ℓ = (y.pool.lk.val ℓ).map (ρ • ·) := FMap.smul_val_fix hfixL
  have hthv : ∀ a, (ρ • y.pool).th.val a = (y.pool.th.val a).map (ρ • ·) := FMap.smul_val_fix hfixT
  have hσT := Tbl.supports_iff.1 (Cfg.supports_iff.1 hσD).1
  have hσlk : ∀ n, n ∉ D → σ.lk.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.1 h)
  have hσth : ∀ n, n ∉ D → σ.th.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.2 h)
  have hprσ : ∀ n ∈ y.priv, σ.lk.val n = none ∧ σ.th.val n = none := fun n hn =>
    ⟨FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_left _ h),
      FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_right _ h)⟩
  have hemp : ((emp : Part 𝔸 W Fml).2.1.dom = ∅) ∧ ((emp : Part 𝔸 W Fml).2.2.1.dom = ∅) := ⟨rfl, rfl⟩
  have hk₀ : ∀ l : SSA.Pool.Lbl 𝔸 W Fml, ((Lbl.isLk l) = true → (emp : Part 𝔸 W Fml).2.1.dom = ∅) ∧
      ((Lbl.isLk l) = false → (emp : Part 𝔸 W Fml).2.2.1.dom = ∅) ∧
      (emp : Part 𝔸 W Fml).2.1.dom ⊆ {(Lbl.ent l)} ∧ (emp : Part 𝔸 W Fml).2.2.1.dom ⊆ {(Lbl.ent l)} :=
    fun l => ⟨fun _ => hemp.1, fun _ => hemp.2, hemp.1 ▸ Finset.empty_subset _,
      hemp.2 ▸ Finset.empty_subset _⟩
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | @join a κ p₁ pq p' T' ht hact =>
    cases hact with
    | join _ Q _ h1 h2 h3 =>
    have hadom : a ∈ y.pool.th.dom := FMap.mem_dom_of_eq_some h2
    by_cases hap : a ∈ y.priv
    swap
    · refine (shown_hdl_false (Q := Q) hshown ?_ hap (by simpa using hap)).elim
      have hts : Slot.thr s ∈ y.pool.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
      refine bj_drop (f₁ := (((y.pool.withTbl (y.pool.toTbl.thDel a)).setThr s (κ PUnit.unit) p').setRest
          ((y.pool.withTbl (y.pool.toTbl.thDel a)).setThr s (κ PUnit.unit) p').rest).part
          ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
        (i := .thr s) (j := .ent a) (by simp) hts (Cfg.ent_mem_slots.2 hadom)
        hInv.prodOk ?_ (fun m _ hmi hmj => ?_) (by rw [Cfg.part_thr_of (σ := y.pool) ht]; exact h1) ?_
      · have e : (((y.pool.withTbl (y.pool.toTbl.thDel a)).setThr s (κ PUnit.unit) p').setRest
            ((y.pool.withTbl (y.pool.toTbl.thDel a)).setThr s (κ PUnit.unit) p').rest).slots =
            y.pool.slots.erase (.ent a) := by
          rw [Cfg.slots_setRest, Cfg.slots_setThr, Cfg.slots_thDel, Finset.insert_eq_of_mem]
          exact Finset.mem_erase.2 ⟨by simp, hts⟩
        rw [← e]; exact hprod
      · rw [Cfg.part_setRest, Cfg.part_setThr, Cfg.part_thDel]
        by_cases hr : m = .rest
        · subst hr; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne hr, Function.update_of_ne hmi, Function.update_of_ne hmj]
      · rw [Cfg.part_setRest, Function.update_of_ne (by simp), Cfg.part_setThr, Function.update_self,
          Cfg.part_ent_of (σ := y.pool) (show y.pool.th.val a = _ from h2)]
        exact h3
    have hd : a ∈ (ρ • y.pool).th.dom := by
      rw [FMap.hdom, hthv a, show y.pool.th.val a = _ from h2]; simp
    exact own_node (l := .join a pq) (r' := y.pool.rest) H.semEq ht NodeOf.join
      (TAct.join a Q pq h1 h2 h3) (join_emp _) (join_emp _) (hfixT a hadom)
      (Finset.empty_subset _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) (hk₀ _)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun _ => by
        show σ'.th.val a = _
        rw [hTbl.th a, ite_eq_left hd, ite_eq_left (Or.inl hap), hthv a]; rfl)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun _ => by simp [Lbl.ent, Tbl.thDel, (hprσ a hap).2])
      (fun n hn => absurd hn (Finset.notMem_empty n)) (fun _ => ⟨Or.inl hap, Or.inl hap⟩)
      hPool hTbl
  | @detach a κ p₁ p' T' ht hact =>
    cases hact with
    | detach _ Q e h1 h2 h3 h4 =>
    have hadom : a ∈ y.pool.th.dom := FMap.mem_dom_of_eq_some h3
    by_cases hap : a ∈ y.priv
    swap
    · refine (shown_hdl_false (Q := Q) hshown ?_ hap (by simpa using hap)).elim
      have hts : Slot.thr s ∈ y.pool.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
      refine bj_drop (f₁ := (((y.pool.withTbl (y.pool.toTbl.thDel a)).setThr s (κ PUnit.unit) p').setRest
          ((y.pool.withTbl (y.pool.toTbl.thDel a)).setThr s (κ PUnit.unit) p').rest).part
          ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
        (i := .thr s) (j := (.ent a)) (by simp) hts (Cfg.ent_mem_slots.2 hadom)
        hInv.prodOk ?_ (fun m _ hmi hmj => ?_) (by rw [Cfg.part_thr_of (σ := y.pool) ht]; exact h1) ?_
      · have e : (((y.pool.withTbl (y.pool.toTbl.thDel a)).setThr s (κ PUnit.unit) p').setRest
            ((y.pool.withTbl (y.pool.toTbl.thDel a)).setThr s (κ PUnit.unit) p').rest).slots =
            y.pool.slots.erase ((.ent a)) := by
          rw [Cfg.slots_setRest, Cfg.slots_setThr, Cfg.slots_thDel, Finset.insert_eq_of_mem]
          exact Finset.mem_erase.2 ⟨by simp, hts⟩
        rw [← e]; exact hprod
      · rw [Cfg.part_setRest, Cfg.part_setThr, Cfg.part_thDel]
        by_cases hr : m = .rest
        · subst hr; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne hr, Function.update_of_ne hmi, Function.update_of_ne hmj]
      · rw [Cfg.part_setRest, Function.update_of_ne (by simp), Cfg.part_setThr, Function.update_self]
        rw [Cfg.part_ent_of (σ := y.pool) (show y.pool.th.val a = _ from h3)]
        rw [show ((Q, e) : Fml × ThrE (Part 𝔸 W Fml)).2.part = emp from h4]
        exact join_emp _
    have hd : a ∈ (ρ • y.pool).th.dom := by
      rw [FMap.hdom, hthv a, show y.pool.th.val a = _ from h3]; simp
    exact own_node (l := .detach a) (r' := y.pool.rest) H.semEq ht NodeOf.detach
      (TAct.detach a Q e h1 h2 h3 h4) (join_emp _) (join_emp _) (hfixT a hadom)
      (Finset.empty_subset _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) (hk₀ _)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun _ => by
        show σ'.th.val a = _
        rw [hTbl.th a, ite_eq_left hd, ite_eq_left (Or.inl hap), hthv a]; rfl)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun _ => by simp [Lbl.ent, Tbl.thDel, (hprσ a hap).2])
      (fun n hn => absurd hn (Finset.notMem_empty n)) (fun _ => ⟨Or.inl hap, Or.inl hap⟩)
      hPool hTbl
  | @acquire ℓ κ p₁ r p' T' ht hact =>
    cases hact with
    | acquire _ cl _ h1 h2 h3 h4 h5 =>
    have h3' : y.pool.lk.val ℓ = some (cl.fml, .free r) := h3
    have hℓ := hfixL ℓ (FMap.mem_dom_of_eq_some h3')
    have hlkS : (ρ • y.pool).lk.val ℓ = some (ρ • cl.fml, .free (ρ • r)) := by
      rw [hlkv, h3']; rfl
    exact own_node (l := .acquire ℓ r) (r' := y.pool.rest) H.semEq ht NodeOf.acquire
      (TAct.acquire ℓ cl r h1 h2 h3 h4 h5) (join_emp _) (join_emp _) hℓ
      (Finset.empty_subset _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) (hk₀ _)
      (fun _ => by
        show σ'.lk.val ℓ = _
        rw [hTbl.lk ℓ, hlkS]
        show (if ℓ ∈ y.priv ∨ false = false then _ else _) = _
        rw [ite_eq_left (Or.inr rfl)]
        simp only [Lbl.ent, ← hρ]
        rw [show (y.pool.withTbl y.pool.toTbl).lk.val ℓ = _ from h3']
        rfl)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun _ => by
        show ((y.pool.toTbl.lkIns ℓ (cl.fml, .held)).lk.val ℓ).map (ρ • ·) = _
        simp only [Tbl.lkIns, FMap.val_insert_self, Option.map_some, Lbl.ent, ← hρ]
        by_cases hp : ℓ ∈ y.priv
        · exact (ite_eq_left (Or.inl (Finset.mem_union_left _ hp))).symm
        · have hcp := hInv.cpLk ℓ cl.fml r h3' hp
          rw [hcp]
          obtain ⟨s₀, hs₀, hs₀d⟩ := hInv.conf
          have hf1 := (Tbl.supports_lk (Cfg.supports_tbl hs₀) hcp).2.1
          have hf2 := (Tbl.supports_lk (Cfg.supports_tbl hInv.seenPool) h3').2.1
          have hfix : ρ • cl.fml = cl.fml := hP.fix_smul (supports_iff_supp.2 subset_rfl) hf2
            (Finset.disjoint_of_subset_left hf1 (hs₀d.mono_right Finset.subset_union_left))
          rw [Prod.smul_mk, hfix, LockE.smul_held]
          exact (ite_self _).symm)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun n hn => absurd hn (Finset.notMem_empty n)) (fun h => absurd h (by simp [Lbl.isLk]))
      hPool hTbl
  | @release ℓ κ p₁ r p' T' ht hact =>
    cases hact with
    | release _ cl _ h1 h2 h3 h4 h5 h6 =>
    have h3' : y.pool.lk.val ℓ = some (cl.fml, .held) := h3
    have hℓ := hfixL ℓ (FMap.mem_dom_of_eq_some h3')
    have ht' : σ'.pool.val (ρ s) =
        some (ρ • Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr .release, ℓ⟩ κ, ρ • p₁) := by
      rw [hPool.pool]; exact FMap.smul_val_of_some ρ ht
    have hcl := NomSepAlg.join_smul ρ h2
    rw [smul_cell, hℓ] at hcl
    have htl := lk_of_held_cell hF' ht' hcl h1
    exact own_node (l := .release ℓ r) (r' := y.pool.rest) H.semEq ht NodeOf.release
      (TAct.release ℓ cl r h1 h2 h3 h4 h5 h6) (join_emp _) (join_emp _) hℓ
      (Finset.empty_subset _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) (hk₀ _)
      (fun _ => by
        show σ'.lk.val ℓ = _
        simp only [Lbl.ent, ← hρ]
        rw [htl, show (y.pool.withTbl y.pool.toTbl).lk.val ℓ = _ from h3']
        rfl)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun _ => by
        show ((y.pool.toTbl.lkIns ℓ (cl.fml, .free r)).lk.val ℓ).map (ρ • ·) = _
        simp only [Tbl.lkIns, FMap.val_insert_self, Option.map_some, Lbl.ent, ← hρ]
        exact (ite_eq_left (Or.inr rfl)).symm)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun n hn => absurd hn (Finset.notMem_empty n)) (fun h => absurd h (by simp [Lbl.isLk]))
      hPool hTbl
  | @newlock R κ p₁ r p' ℓ T' ht hact =>
    cases hact with
    | newlock _ _ _ h1 h2 h3 h4 h5 =>
    have h2' : y.pool.lk.val ℓ = none := h2
    have hℓD : ℓ ∉ D := fun h => Finset.disjoint_left.1 hBd (Finset.mem_singleton_self ℓ)
      (Finset.mem_union_left _ h)
    have hℓ : ρ ℓ = ℓ := hP₁.fix (Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))
      (Finset.disjoint_left.1 hInv₁.privWait (Finset.mem_union_right _ (Finset.mem_singleton_self ℓ)))
    exact own_node (l := .newlock ℓ R r) (r' := y.pool.rest) H.semEq ht NodeOf.newlock
      (TAct.newlock ℓ R r h1 h2 h3 h4 h5) (join_emp _) (join_emp _) hℓ
      subset_rfl (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) (hk₀ _)
      (fun _ => by
        show σ'.lk.val ℓ = _
        rw [hTbl.lk ℓ, hlkv, h2']
        simp only [Lbl.ent, ← hρ, Option.map_none]
        rw [show (y.pool.withTbl y.pool.toTbl).lk.val ℓ = none from h2', hσlk ℓ hℓD]
        exact ite_self _)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun _ => by
        show ((y.pool.toTbl.lkIns ℓ (R, .free r)).lk.val ℓ).map (ρ • ·) = _
        simp only [Tbl.lkIns, FMap.val_insert_self, Option.map_some, Lbl.ent, ← hρ]
        exact (ite_eq_left (Or.inr rfl)).symm)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun n hn hd => by
        rw [Finset.mem_singleton.1 hn] at hd
        exact hℓD (hInv.seenD (FMap.dom_subset_of_supports hTs.2 hd)))
      (fun h => absurd h (by simp [Lbl.isLk]))
      hPool hTbl
  | @destroy ℓ κ p₁ r p' T' ht hact =>
    cases hact with
    | destroy _ R _ h1 h2 h3 =>
    have h2' : y.pool.lk.val ℓ = some (R, .free r) := h2
    have hℓ := hfixL ℓ (FMap.mem_dom_of_eq_some h2')
    by_cases hp : ℓ ∈ y.priv
    swap
    · refine (shown_cell_false (b := false) (R := R) hshown ?_ hp (by simpa using hp)).elim
      have hts : Slot.thr s ∈ y.pool.slots := Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)
      refine bj_drop (f₁ := (((y.pool.withTbl (y.pool.toTbl.lkDel ℓ)).setThr s (κ PUnit.unit) p').setRest
          ((y.pool.withTbl (y.pool.toTbl.lkDel ℓ)).setThr s (κ PUnit.unit) p').rest).part
          ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
        (i := .thr s) (j := (.lock ℓ)) (by simp) hts (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some h2'))
        hInv.prodOk ?_ (fun m _ hmi hmj => ?_) (by rw [Cfg.part_thr_of (σ := y.pool) ht]; exact h1) ?_
      · have e : (((y.pool.withTbl (y.pool.toTbl.lkDel ℓ)).setThr s (κ PUnit.unit) p').setRest
            ((y.pool.withTbl (y.pool.toTbl.lkDel ℓ)).setThr s (κ PUnit.unit) p').rest).slots =
            y.pool.slots.erase ((.lock ℓ)) := by
          rw [Cfg.slots_setRest, Cfg.slots_setThr, Cfg.slots_lkDel, Finset.insert_eq_of_mem]
          exact Finset.mem_erase.2 ⟨by simp, hts⟩
        rw [← e]; exact hprod
      · rw [Cfg.part_setRest, Cfg.part_setThr, Cfg.part_lkDel]
        by_cases hr : m = .rest
        · subst hr; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne hr, Function.update_of_ne hmi, Function.update_of_ne hmj]
      · rw [Cfg.part_setRest, Function.update_of_ne (by simp), Cfg.part_setThr, Function.update_self]
        rw [Cfg.part_lock_of (σ := y.pool) h2']
        exact h3
    have hlkS : (ρ • y.pool).lk.val ℓ = some (ρ • R, .free (ρ • r)) := by
      rw [hlkv, h2']; rfl
    exact own_node (l := .destroy ℓ r) (r' := y.pool.rest) H.semEq ht NodeOf.destroy
      (TAct.destroy ℓ R r h1 h2 h3) (join_emp _) (join_emp _) hℓ
      (Finset.empty_subset _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) (hk₀ _)
      (fun _ => by
        show σ'.lk.val ℓ = _
        rw [hTbl.lk ℓ, hlkS]
        show (if ℓ ∈ y.priv ∨ false = false then _ else _) = _
        rw [ite_eq_left (Or.inr rfl)]
        simp only [Lbl.ent, ← hρ]
        rw [show (y.pool.withTbl y.pool.toTbl).lk.val ℓ = _ from h2']
        rfl)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun _ => by
        show ((y.pool.toTbl.lkDel ℓ).lk.val ℓ).map (ρ • ·) = _
        simp only [Tbl.lkDel, FMap.val_erase_self, Option.map_none, Lbl.ent, ← hρ]
        rw [(hprσ ℓ hp).1]
        exact (ite_self _).symm)
      (fun h => absurd h (by simp [Lbl.isLk]))
      (fun n hn => absurd hn (Finset.notMem_empty n)) (fun h => absurd h (by simp [Lbl.isLk]))
      hPool hTbl
  | @ret x p₁ ht =>
    have ht' : σ'.pool.val (ρ s) = some (Tree.ret (ρ • x), ρ • p₁) := by
      rw [hPool.pool, Cfg.smul_pool, FMap.smul_val_of_some ρ (show y.pool.pool.val s = _ from ht)]
      show some (ρ • Tree.ret x, ρ • p₁) = _
      rw [Tree.smul_ret]
    obtain ⟨r₀, ph, hr₀, hph, hrest⟩ := hPool.rest
    refine ⟨_, (Step.ret (M := M) (g := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') ht').cast rfl
      (Finset.map_empty _).symm rfl, ⟨?_, hPool.tok, ?_, r₀, ph, hr₀, ?_, hrest⟩, ?_, ?_⟩
    · show σ'.pool.erase (ρ s) = ρ • (y.pool.pool.erase s)
      rw [FMap.smul_erase, hPool.pool]; rfl
    · show σ'.out.insert (ρ s) (ρ • x, ρ • p₁) = ρ • (y.pool.out.insert s (x, p₁))
      rw [FMap.smul_insert, hPool.out]; rfl
    · rw [Finset.union_empty]; exact hph
    · intro n; rw [Finset.union_empty]; exact hTbl.lk n
    · intro n; rw [Finset.union_empty]; exact hTbl.th n
  | @stop κ p₁ Q ht htok hth hpQ =>
    have hth₀ : y.pool.th.val s = some (Q, .running) := hth
    have hsd : s ∈ y.pool.th.dom := FMap.mem_dom_of_eq_some hth₀
    have hsp : s ∈ y.priv := by
      by_contra hp
      obtain ⟨-, -, Q', p₂, h1, -⟩ := hInv.cpTh s hsd hp
      rw [hth₀] at h1
      cases h1
    have hs : ρ s = s := hfixT s hsd
    have ht' := Cfg.pool_smul_node ρ (σ := y.pool) ht
    rw [← hPool.pool] at ht'
    have htok' : σ'.tok.val (ρ s) = some (ρ • Q) := by
      rw [hPool.tok]; exact FMap.smul_val_of_some ρ htok
    have hd : s ∈ (ρ • y.pool).th.dom := by
      rw [FMap.hdom, hthv s, hth₀]; simp
    have hth' : σ'.th.val (ρ s) = some (ρ • Q, .running) := by
      rw [hs, hTbl.th s, ite_eq_left hd, ite_eq_left (Or.inl hsp), hthv s, hth₀]; rfl
    have hst' := Step.stop (M := M) (g := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') ht' htok' hth'
      (H.semEq ρ Q p₁ hpQ)
    obtain ⟨r₀, ph, hr₀, hph, hrest⟩ := hPool.rest
    refine ⟨_, hst'.cast rfl (Finset.map_empty _).symm rfl, ⟨?_, ?_, hPool.out, r₀, ph, hr₀, ?_,
      hrest⟩, ?_⟩
    · show σ'.pool.erase (ρ s) = ρ • (y.pool.pool.erase s)
      rw [FMap.smul_erase, hPool.pool]; rfl
    · show σ'.tok.erase (ρ s) = ρ • (y.pool.tok.erase s)
      rw [FMap.smul_erase, hPool.tok]; rfl
    · show BigJoin (fun a => (((y.pool.th.insert s (Q, .stopped p₁)).val a).map
          fun e => e.2.part).getD emp)
        ((y.pool.th.insert s (Q, .stopped p₁)).dom.filter fun a => a ∉ y.priv ∪ ∅ ∧ a ∉ σ.th.dom) ph
      rw [FMap.dom_insert, Finset.insert_eq_of_mem hsd, Finset.union_empty]
      refine hph.congr fun a ha => ?_
      have has : a ≠ s := fun e => (Finset.mem_filter.1 ha).2.1 (e ▸ hsp)
      rw [FMap.val_insert_of_ne _ has]
    · rw [hs] at hst' ⊢
      refine BackTbl.update hTbl hs (fun n _ => rfl)
        (fun n hn => FMap.val_insert_of_ne _ hn _)
        (fun n _ => by simp) (fun n _ => Iff.rfl) (fun n _ => Iff.rfl) (fun n _ => rfl)
        (fun n hn => FMap.val_insert_of_ne _ hn _) ?_ ?_
      · rw [Finset.union_empty]; exact hTbl.lk s
      · show (σ'.th.insert s (ρ • Q, .stopped (ρ • p₁))).val s = _
        have hd' : s ∈ (ρ • (y.pool.th.insert s (Q, ThrE.stopped p₁))).dom := by
          rw [FMap.smul_insert, hs]; simp
        have hv : (ρ • (y.pool.th.insert s (Q, ThrE.stopped p₁))).val s =
            some (ρ • Q, .stopped (ρ • p₁)) := by
          rw [FMap.smul_insert, hs, FMap.val_insert_self]; rfl
        show _ = if s ∈ (ρ • (y.pool.th.insert s (Q, ThrE.stopped p₁))).dom then _ else _
        rw [FMap.val_insert_self, ite_eq_left hd', ite_eq_left (Or.inl (Finset.mem_union_left _ hsp))]
        exact hv.symm
  | fork ht => exact absurd ⟨_, _, _, _, ht⟩ hfk
  | stopRest ht _ _ hth => exact absurd ⟨⟨_, _, ht⟩, hth⟩ hsr

private theorem own_deferRel (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml} {ℓ : 𝔸} {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hT : T₁ = y.pool.toTbl.lkIns ℓ (R, .held)) (hk : k₀ = emp)
    (_h1 : y.pool.lk.val ℓ = none) (_h2 : ℓ ∉ y.priv)
    (h3 : y.pool.pool.val s = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p))
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (_hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (_hyD : Supports (↑D : Set 𝔸) y)
    (_hfit : FitsAt sem σ g z) (_hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B) :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  subst hT hk
  obtain rfl : σ₂'.rest = r' := join_func (join_emp _) hj
  obtain rfl : y.park = k' := join_func (join_emp _) hjk
  set ρ := bdPerm pre with hρ
  have hTs := Tbl.supports_iff.1 (Cfg.supports_iff.1 hInv.seenPool).1
  have hfixL : ∀ ℓ ∈ y.pool.lk.dom, ρ ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTs.1 hℓ)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ y.pool.th.dom, ρ a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTs.2 ha)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_right _ ha))
  have hlkv : ∀ ℓ, (ρ • y.pool).lk.val ℓ = (y.pool.lk.val ℓ).map (ρ • ·) := FMap.smul_val_fix hfixL
  have hthv : ∀ a, (ρ • y.pool).th.val a = (y.pool.th.val a).map (ρ • ·) := FMap.smul_val_fix hfixT
  have hσT := Tbl.supports_iff.1 (Cfg.supports_iff.1 hσD).1
  have hσlk : ∀ n, n ∉ D → σ.lk.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.1 h)
  have hσth : ∀ n, n ∉ D → σ.th.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.2 h)
  have hprσ : ∀ n ∈ y.priv, σ.lk.val n = none ∧ σ.th.val n = none := fun n hn =>
    ⟨FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_left _ h),
      FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_right _ h)⟩
  have hemp : ((emp : Part 𝔸 W Fml).2.1.dom = ∅) ∧ ((emp : Part 𝔸 W Fml).2.2.1.dom = ∅) := ⟨rfl, rfl⟩
  have hk₀ : ∀ l : SSA.Pool.Lbl 𝔸 W Fml, ((Lbl.isLk l) = true → (emp : Part 𝔸 W Fml).2.1.dom = ∅) ∧
      ((Lbl.isLk l) = false → (emp : Part 𝔸 W Fml).2.2.1.dom = ∅) ∧
      (emp : Part 𝔸 W Fml).2.1.dom ⊆ {(Lbl.ent l)} ∧ (emp : Part 𝔸 W Fml).2.2.1.dom ⊆ {(Lbl.ent l)} :=
    fun l => ⟨fun _ => hemp.1, fun _ => hemp.2, hemp.1 ▸ Finset.empty_subset _,
      hemp.2 ▸ Finset.empty_subset _⟩
  have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act} {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, y.pool.pool.val s = some (Tree.node a' κ', p') →
      a'.kind = Sum.inr ThrKind.release := fun h =>
    congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans h3))).1)
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | fork ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stop ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stopRest ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | ret ht =>
    exact absurd (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).1 (Tree.ret_ne_node _ _ _)
  | join ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | detach ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | newlock ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | acquire ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | destroy ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | @release ℓ' κ' p₁ r₁ p' T' ht hact =>
  obtain ⟨hte, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans h3))
  cases Tree.node_act_inj hte
  obtain rfl := Tree.node_inj hte
  cases hact with
  | release _ cl r h1' h2' h3' h4' h5' h6' =>
  have hR : R = cl.fml := by
    have := h3'
    simp only [Cfg.withTbl, Tbl.lkIns, FMap.val_insert_self] at this
    exact (Prod.mk.inj (Option.some.inj this)).1
  subst hR
  have hℓs : ℓ ∈ y.seen ∪ ∅ := by
    have h := (Tbl.supports_lk (Cfg.supports_tbl hInv₁.seenPool) (ℓ := ℓ) (R := cl.fml) (e := .free r₁)
      (by show ((y.pool.toTbl.lkIns ℓ (cl.fml, .held)).lkIns ℓ (cl.fml, .free r₁)).lk.val ℓ = _
          simp [Tbl.lkIns])).1
    exact h
  have hℓ : ρ ℓ = ℓ := hP₁.fix hℓs (Finset.disjoint_left.1 hInv₁.ownWait (Finset.mem_union_left _
    (FMap.mem_dom_of_eq_some (b := (cl.fml, LockE.free r₁))
      (by show ((y.pool.toTbl.lkIns ℓ (cl.fml, .held)).lkIns ℓ (cl.fml, .free r₁)).lk.val ℓ = _
          simp [Tbl.lkIns]))))
  have ht' : σ'.pool.val (ρ s) =
      some (ρ • Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr .release, ℓ⟩ κ', ρ • p₁) := by
    rw [hPool.pool]; exact FMap.smul_val_of_some ρ h3
  have hcl := NomSepAlg.join_smul ρ h2'
  rw [smul_cell, hℓ] at hcl
  have htl := lk_of_held_cell hF' ht' hcl h1'
  exact own_node (l := .release ℓ r₁) (r' := y.pool.rest) H.semEq h3 NodeOf.release
    (TAct.release ℓ cl r₁ h1' h2' h3' h4' h5' h6') (join_emp _) (join_emp _) hℓ
    (Finset.empty_subset _)
    (fun n hn => ⟨by simp [Tbl.lkIns, Lbl.ent] at hn ⊢; exact FMap.val_insert_of_ne _ hn _, rfl⟩)
    (fun _ => rfl) (fun h => absurd h (by simp [Lbl.isLk])) (hk₀ _)
    (fun _ => by
      show σ'.lk.val ℓ = _
      simp only [Lbl.ent, ← hρ]
      rw [htl]
      simp only [Cfg.withTbl, Tbl.lkIns, FMap.val_insert_self, Option.map_some]
      rfl)
    (fun h => absurd h (by simp [Lbl.isLk]))
    (fun _ => by
      show (((y.pool.toTbl.lkIns ℓ (cl.fml, .held)).lkIns ℓ (cl.fml, .free r₁)).lk.val ℓ).map
        (ρ • ·) = _
      simp only [Tbl.lkIns, FMap.val_insert_self, Option.map_some, Lbl.ent, ← hρ]
      exact (ite_eq_left (Or.inr rfl)).symm)
    (fun h => absurd h (by simp [Lbl.isLk]))
    (fun n hn => absurd hn (Finset.notMem_empty n)) (fun h => absurd h (by simp [Lbl.isLk]))
    hPool hTbl

private theorem own_deferStop (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml} {Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml}
    (hT : T₁ = y.pool.toTbl.thIns s (Q, .running)) (hk : k₀ = runTok W s Q)
    (h1 : y.pool.th.val s = none) (h2 : s ∉ y.priv)
    (h3 : y.pool.pool.val s = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p))
    (h4 : y.pool.tok.val s = some Q)
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (_hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (_hσD : Supports (↑D : Set 𝔸) σ) (_hyD : Supports (↑D : Set 𝔸) y)
    (_hfit : FitsAt sem σ g z) (_hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B) :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  subst hT hk
  set ρ := bdPerm pre with hρ
  have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act}
      {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, y.pool.pool.val s = some (Tree.node a' κ', p') →
      a'.kind = Sum.inr ThrKind.stop := fun h =>
    congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans h3))).1)
  -- the thread `s`: seen, no stand-in, no name of `Pc`, no handle of it parked
  have hsP : s ∈ y.pool.pool.dom := FMap.mem_dom_of_eq_some h3
  have hss : s ∈ y.seen :=
    FMap.dom_subset_of_supports (Cfg.supports_iff.1 hInv.seenPool).2.1 hsP
  have hsw : s ∉ y.wait := Finset.disjoint_left.1 hInv.restThr hsP ∘ Finset.mem_union_right _
  have hs : ρ s = s := hP.fix hss hsw
  have hrun : y.prod.2.2.2.val s = some ⟨Q⟩ := Cfg.tok_whole hInv.prodOk h4
  have htk : s ∈ tkn y.prod := by
    unfold tkn; exact Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hrun)
  have hsPc : s ∉ gh.Pc := fun h => Finset.disjoint_left.1 hInv.tsEnv htk (Finset.mem_union_left _ h)
  have hspk : s ∉ y.park.2.1.dom := fun h => (hInv.deadThr s h).2 hsP
  have hnd : s ∉ (ρ • y.pool).th.dom := by
    intro h
    rw [FMap.hdom] at h
    exact h (by
      show (ρ • y.pool.th).val s = none
      rw [← hs]; exact FMap.smul_val_of_none ρ h1)
  have hσ's : σ'.th.val s = σ.th.val s := by
    rw [hTbl.th s, ite_eq_right hnd, ite_eq_right (by tauto)]
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | ret ht =>
    exact absurd (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).1 (Tree.ret_ne_node _ _ _)
  | fork ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | join ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | detach ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | newlock ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | acquire ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | release ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | destroy ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stopRest ht htok hpQ hth =>
    have : (y.pool.toTbl.thIns s (Q, .running)).th.val s = none := hth
    simp [Tbl.thIns] at this
  | @stop κ' p₁ Q' ht htok hth hpQ =>
  obtain rfl : p = p₁ := (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).2.symm
  obtain rfl : Q = Q' := Option.some.inj (h4.symm.trans htok)
  -- the step of the target, at `s`
  have ht' := Cfg.pool_smul_node ρ (σ := y.pool) h3
  rw [← hPool.pool, hs] at ht'
  have htok' : σ'.tok.val s = some (ρ • Q) := by
    rw [hPool.tok, ← hs]; exact FMap.smul_val_of_some ρ h4
  have hpQ' : ρ • p ∈ sem (ρ • Q) := H.semEq ρ Q p hpQ
  -- the rest slot and the tokens parked after
  obtain ⟨r₀, ph, hr₀, hph, hrest⟩ := hPool.rest
  obtain ⟨k₁, hk₁, hr₀'⟩ := join_assoc hr₀ hj
  obtain rfl := join_func hk₁ hjk
  have hk'h : k₁.2.1.dom = y.park.2.1.dom := by
    rw [FMap.join_dom (part_join_iff.1 hjk).2.1]; simp [runTok]
  have hk'c : k₁.2.2.1.dom = y.park.2.2.1.dom := by
    rw [FMap.join_dom (part_join_iff.1 hjk).2.2.1]; simp [runTok]
  have hthx : ∀ n, n ≠ s → (((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th.val n) =
      y.pool.th.val n := fun n hn => by
    simp only [Tbl.thIns]
    rw [FMap.val_insert_of_ne _ hn, FMap.val_insert_of_ne _ hn]
  have hthxs : ((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th.val s =
      some (Q, .stopped p) := by
    simp only [Tbl.thIns, FMap.val_insert_self]
  have hdomx : ((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th.dom =
      insert s y.pool.th.dom := by
    simp only [Tbl.thIns, FMap.dom_insert, Finset.insert_idem]
  have hsd : s ∉ y.pool.th.dom := fun h => (y.pool.th.hdom s).1 h h1
  have hvs : ∀ a, a ≠ s → (((((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th.val a).map
        fun e => e.2.part).getD emp) = ((y.pool.th.val a).map fun e => e.2.part).getD emp :=
    fun a has => by rw [hthx a has]
  have hρx : (ρ • ((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th).val s =
      some (ρ • Q, .stopped (ρ • p)) := by
    have := FMap.smul_val_of_some ρ hthxs
    rw [hs] at this
    rw [this]; rfl
  have hρxd : s ∈ (ρ • ((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th).dom := by
    rw [FMap.hdom, hρx]; simp
  have hatl : ∀ σ'' : Cfg 𝔸 S W Fml Y, σ''.lk = σ'.lk → σ''.lk.val s =
      match (ρ • y.pool).lk.val s with
      | some e => if s ∈ y.priv ∪ ∅ ∨ e.2.isHeld = false then some e else σ.lk.val s
      | none => if s ∈ gh.Pc ∨ s ∈ k₁.2.2.1.dom then none else σ.lk.val s := fun σ'' e => by
    rw [e, hTbl.lk s, Finset.union_empty, hk'c]
    rfl
  rw [hs]
  cases hσt : σ.th.val s with
  | some e₀ =>
    obtain ⟨Q₀, e₀⟩ := e₀
    -- the target has the thread running, with the formula of the run token
    have hz := Cfg.tok_whole hF'.prod htok'
    have hth₀ : σ'.th.val s = some (Q₀, e₀) := hσ's.trans hσt
    obtain rfl : e₀ = .running := by
      cases e₀ with
      | running => rfl
      | stopped q => rw [hF'.agree.stopped s Q₀ q hth₀] at hz; cases hz
    obtain rfl : Q₀ = ρ • Q := by
      have := hF'.agree.runs s Q₀ hth₀
      rw [hz] at this
      exact (congrArg Excl.val (Option.some.inj this)).symm
    have hst' := Step.stop (M := M) (g := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') ht' htok' hth₀ hpQ'
    refine ⟨_, hst'.cast rfl (Finset.map_empty _).symm rfl, ⟨?_, ?_, hPool.out, r₀, ph, hr₀', ?_, hrest⟩,
      ?_⟩
    · show σ'.pool.erase s = ρ • (y.pool.pool.erase s)
      rw [FMap.smul_erase, hPool.pool, hs]; rfl
    · show σ'.tok.erase s = ρ • (y.pool.tok.erase s)
      rw [FMap.smul_erase, hPool.tok, hs]; rfl
    · show BigJoin (fun a => (((((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th.val a).map
          fun e => e.2.part).getD emp))
        ((((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th.dom).filter
          fun a => a ∉ y.priv ∪ ∅ ∧ a ∉ σ.th.dom) ph
      have hsσ : s ∈ σ.th.dom := FMap.mem_dom_of_eq_some hσt
      rw [hdomx, Finset.filter_insert, ite_eq_right (by simp [hsσ]), Finset.union_empty]
      refine hph.congr fun a ha => (hvs a fun e => hsd (e ▸ (Finset.mem_filter.1 ha).1)).symm
    · refine BackTbl.update hTbl hs (fun n _ => rfl) (fun n hn => hthx n hn)
        (fun n _ => by simp) (fun n _ => by rw [hk'c]) (fun n _ => by rw [hk'h]) (fun n _ => rfl)
        (fun n hn => FMap.val_insert_of_ne _ hn _) (hatl _ rfl) ?_
      show (σ'.th.insert s (ρ • Q, .stopped (ρ • p))).val s = _
      rw [FMap.val_insert_self]
      show _ = if s ∈ (ρ • ((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th).dom then _
        else _
      rw [ite_eq_left hρxd, ite_eq_left (Or.inr (FMap.mem_dom_of_eq_some hσt))]
      exact hρx.symm
  | none =>
    -- the target has no entry: the part goes to the rest slot
    have hth₀ : σ'.th.val s = none := hσ's.trans hσt
    obtain ⟨rt, hrt⟩ := thr_rest_join hF'.prod ht'
    have hst' := Step.stopRest (M := M) (g := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') ht' htok' hpQ'
      hth₀ hrt
    obtain ⟨w, hw, hwr⟩ := join_assoc' hrt (join_comm hrest)
    have hw' : Join p ph (ρ⁻¹ • w) := by
      have := NomSepAlg.join_smul ρ⁻¹ hw
      rwa [inv_smul_smul, inv_smul_smul] at this
    refine ⟨_, hst'.cast rfl (Finset.map_empty _).symm rfl, ⟨?_, ?_, hPool.out, r₀, ρ⁻¹ • w, hr₀', ?_,
      ?_⟩, ?_⟩
    · show σ'.pool.erase s = ρ • (y.pool.pool.erase s)
      rw [FMap.smul_erase, hPool.pool, hs]; rfl
    · show σ'.tok.erase s = ρ • (y.pool.tok.erase s)
      rw [FMap.smul_erase, hPool.tok, hs]; rfl
    · show BigJoin (fun a => (((((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th.val a).map
          fun e => e.2.part).getD emp))
        ((((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th.dom).filter
          fun a => a ∉ y.priv ∪ ∅ ∧ a ∉ σ.th.dom) (ρ⁻¹ • w)
      have hsσ : s ∉ σ.th.dom := fun h => (σ.th.hdom s).1 h hσt
      rw [hdomx, Finset.filter_insert, ite_eq_left (by simp [h2, hsσ]), Finset.union_empty]
      refine BigJoin.insert (fun h => hsd (Finset.mem_filter.1 h).1)
        (hph.congr fun a ha => (hvs a fun e => hsd (e ▸ (Finset.mem_filter.1 ha).1)).symm) ?_
      rw [hthxs]
      exact hw'
    · rw [smul_inv_smul]; exact join_comm hwr
    · refine BackTbl.update hTbl hs (fun n _ => rfl) (fun n hn => hthx n hn)
        (fun n _ => by simp) (fun n _ => by rw [hk'c]) (fun n _ => by rw [hk'h]) (fun n _ => rfl)
        (fun n _ => rfl) (hatl _ rfl) ?_
      show σ'.th.val s = _
      rw [hth₀]
      show _ = if s ∈ (ρ • ((y.pool.toTbl.thIns s (Q, .running)).thIns s (Q, .stopped p)).th).dom then _
        else _
      have hsσ : s ∉ σ.th.dom := fun h => (σ.th.hdom s).1 h hσt
      rw [ite_eq_left hρxd, ite_eq_right (by simp [h2, hsσ])]

private theorem own_destroy (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml} {ℓ : 𝔸} {R : Fml} {r : Part 𝔸 W Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hT : T₁ = y.pool.toTbl) (hk : k₀ = cell W ℓ (LCell.full true R))
    (h1 : y.pool.lk.val ℓ = some (R, .free r)) (_h2 : ℓ ∉ y.priv)
    (h3 : y.pool.pool.val s = some (Tree.node ⟨.inr .destroy, ℓ⟩ κ, p))
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (_hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (_hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (_hyD : Supports (↑D : Set 𝔸) y)
    (_hfit : FitsAt sem σ g z) (_hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B) :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  subst hT hk
  set ρ := bdPerm pre with hρ
  have hTs := Tbl.supports_iff.1 (Cfg.supports_iff.1 hInv.seenPool).1
  have hfixL : ∀ ℓ ∈ y.pool.lk.dom, ρ ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTs.1 hℓ)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ y.pool.th.dom, ρ a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTs.2 ha)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_right _ ha))
  have hlkv : ∀ ℓ, (ρ • y.pool).lk.val ℓ = (y.pool.lk.val ℓ).map (ρ • ·) := FMap.smul_val_fix hfixL
  have hthv : ∀ a, (ρ • y.pool).th.val a = (y.pool.th.val a).map (ρ • ·) := FMap.smul_val_fix hfixT
  have hσT := Tbl.supports_iff.1 (Cfg.supports_iff.1 hσD).1
  have hσlk : ∀ n, n ∉ D → σ.lk.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.1 h)
  have hσth : ∀ n, n ∉ D → σ.th.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.2 h)
  have hprσ : ∀ n ∈ y.priv, σ.lk.val n = none ∧ σ.th.val n = none := fun n hn =>
    ⟨FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_left _ h),
      FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_right _ h)⟩
  have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act} {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, y.pool.pool.val s = some (Tree.node a' κ', p') →
      a'.kind = Sum.inr ThrKind.destroy := fun h =>
    congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans h3))).1)
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | ret ht =>
    exact absurd (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).1 (Tree.ret_ne_node _ _ _)
  | fork ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stop ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stopRest ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | join ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | detach ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | newlock ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | acquire ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | release ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | @destroy ℓ' κ' p₁ r₁ p' T' ht hact =>
  obtain ⟨hte, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans h3))
  cases Tree.node_act_inj hte
  obtain rfl := Tree.node_inj hte
  cases hact with
  | destroy _ R' _ h1' h2' h3' =>
  have h2'' : y.pool.lk.val ℓ = some (R', .free r₁) := h2'
  rw [h1] at h2''
  obtain ⟨rfl, rfl⟩ : R = R' ∧ r = r₁ := by
    have := Option.some.inj h2''
    exact ⟨(Prod.mk.inj this).1, LockE.free.inj (Prod.mk.inj this).2⟩
  have hℓ := hfixL ℓ (FMap.mem_dom_of_eq_some h1)
  have hlkS : (ρ • y.pool).lk.val ℓ = some (ρ • R, .free (ρ • r)) := by
    rw [hlkv, h1]; rfl
  have hk'ℓ : ℓ ∈ k'.2.2.1.dom := by
    rw [FMap.join_dom (part_join_iff.1 hjk).2.2.1]
    exact Finset.mem_union_right _ (by simp [cell])
  exact own_node (l := .destroy ℓ r) (r' := r') (k₀ := cell W ℓ (LCell.full true R)) H.semEq h3
    NodeOf.destroy (TAct.destroy ℓ R r h1' h2' h3') hj hjk hℓ
    (Finset.empty_subset _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl)
    ⟨fun _ => rfl, fun h => absurd h (by simp [Lbl.isLk]), by simp [cell],
      by simp [cell, Lbl.ent]⟩
    (fun _ => by
      show σ'.lk.val ℓ = _
      rw [hTbl.lk ℓ, hlkS]
      show (if ℓ ∈ y.priv ∨ false = false then _ else _) = _
      rw [ite_eq_left (Or.inr rfl)]
      simp only [Lbl.ent, ← hρ]
      rw [show (y.pool.withTbl y.pool.toTbl).lk.val ℓ = _ from h1]
      rfl)
    (fun h => absurd h (by simp [Lbl.isLk]))
    (fun _ => by
      show ((y.pool.toTbl.lkDel ℓ).lk.val ℓ).map (ρ • ·) = _
      simp only [Tbl.lkDel, FMap.val_erase_self, Option.map_none, Lbl.ent, ← hρ]
      exact (ite_eq_left (Or.inr hk'ℓ)).symm)
    (fun h => absurd h (by simp [Lbl.isLk]))
    (fun n hn => absurd hn (Finset.notMem_empty n)) (fun h => absurd h (by simp [Lbl.isLk]))
    hPool hTbl

private theorem own_join (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hT : T₁ = y.pool.toTbl) (hk : k₀ = hdl W a Q)
    (h1 : y.pool.th.val a = some (Q, .stopped pq)) (_h2 : a ∉ y.priv)
    (h3 : y.pool.pool.val s = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (_hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (_hyD : Supports (↑D : Set 𝔸) y)
    (_hfit : FitsAt sem σ g z) (_hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B) :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  subst hT hk
  set ρ := bdPerm pre with hρ
  have hTs := Tbl.supports_iff.1 (Cfg.supports_iff.1 hInv.seenPool).1
  have hfixL : ∀ ℓ ∈ y.pool.lk.dom, ρ ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTs.1 hℓ)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ y.pool.th.dom, ρ a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTs.2 ha)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_right _ ha))
  have hlkv : ∀ ℓ, (ρ • y.pool).lk.val ℓ = (y.pool.lk.val ℓ).map (ρ • ·) := FMap.smul_val_fix hfixL
  have hthv : ∀ a, (ρ • y.pool).th.val a = (y.pool.th.val a).map (ρ • ·) := FMap.smul_val_fix hfixT
  have hσT := Tbl.supports_iff.1 (Cfg.supports_iff.1 hσD).1
  have hσlk : ∀ n, n ∉ D → σ.lk.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.1 h)
  have hσth : ∀ n, n ∉ D → σ.th.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.2 h)
  have hprσ : ∀ n ∈ y.priv, σ.lk.val n = none ∧ σ.th.val n = none := fun n hn =>
    ⟨FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_left _ h),
      FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_right _ h)⟩
  have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act} {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, y.pool.pool.val s = some (Tree.node a' κ', p') →
      a'.kind = Sum.inr ThrKind.join := fun h =>
    congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans h3))).1)
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | ret ht =>
    exact absurd (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).1 (Tree.ret_ne_node _ _ _)
  | fork ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stop ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stopRest ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | detach ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | newlock ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | acquire ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | release ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | destroy ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | @join a' κ' p₁ pq₁ p' T' ht hact =>
  obtain ⟨hte, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans h3))
  cases Tree.node_act_inj hte
  obtain rfl := Tree.node_inj hte
  cases hact with
  | join _ Q' pq' h1' h2' h3' =>
  have h2'' : y.pool.th.val a = some (Q', .stopped pq₁) := h2'
  rw [h1] at h2''
  obtain ⟨rfl, hpq⟩ : Q = Q' ∧ pq = pq₁ := by
    have := Option.some.inj h2''
    exact ⟨(Prod.mk.inj this).1, ThrE.stopped.inj (Prod.mk.inj this).2⟩
  subst hpq
  have had : a ∈ y.pool.th.dom := FMap.mem_dom_of_eq_some h1
  have ha := hfixT a had
  have hd : a ∈ (ρ • y.pool).th.dom := by rw [FMap.hdom, hthv a, h1]; simp
  have ht' := Cfg.pool_smul_node ρ (σ := y.pool) h3
  rw [← hPool.pool] at ht'
  have hh := NomSepAlg.join_smul ρ h1'
  rw [smul_hdl, ha] at hh
  obtain ⟨e₀, he₀⟩ := th_of_hdl hF' ht' hh
  have hc : a ∈ y.priv ∨ a ∈ σ.th.dom := by
    by_contra hc
    rw [hTbl.th a, ite_eq_left hd, ite_eq_right hc] at he₀
    cases he₀
  have hk'a : a ∈ k'.2.1.dom := by
    rw [FMap.join_dom (part_join_iff.1 hjk).2.1]
    exact Finset.mem_union_right _ (by simp [hdl])
  exact own_node (l := .join a pq) (r' := r') (k₀ := hdl W a Q) H.semEq h3
    NodeOf.join (TAct.join a Q pq h1' h2' h3') hj hjk ha
    (Finset.empty_subset _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl)
    ⟨fun h => absurd h (by simp [Lbl.isLk]), fun _ => rfl, by simp [hdl, Lbl.ent], by simp [hdl]⟩
    (fun h => absurd h (by simp [Lbl.isLk]))
    (fun _ => by
      show σ'.th.val a = _
      rw [hTbl.th a, ite_eq_left hd, ite_eq_left hc, hthv a]; rfl)
    (fun h => absurd h (by simp [Lbl.isLk]))
    (fun _ => by
      simp only [Lbl.ent, Tbl.thDel, FMap.val_erase_self, Option.map_none, ← hρ]
      rw [ite_eq_right (by simp)]; exact (ite_eq_left (Or.inr hk'a)).symm)
    (fun n hn => absurd hn (Finset.notMem_empty n))
    (fun _ => ⟨by rcases hc with h | h <;> simp [Lbl.ent, h], Or.inr (Or.inr (by simp [Lbl.ent, Tbl.thDel]))⟩)
    hPool hTbl

private theorem own_detach (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml} {a : 𝔸} {Q : Fml} {e : ThrE (Part 𝔸 W Fml)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hT : T₁ = y.pool.toTbl) (hk : k₀ = hdl W a Q)
    (h1 : y.pool.th.val a = some (Q, e)) (_h2 : a ∉ y.priv)
    (h3 : y.pool.pool.val s = some (Tree.node ⟨.inr .detach, a⟩ κ, p))
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (_hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (_hyD : Supports (↑D : Set 𝔸) y)
    (_hfit : FitsAt sem σ g z) (_hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B) :
    ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  subst hT hk
  set ρ := bdPerm pre with hρ
  have hTs := Tbl.supports_iff.1 (Cfg.supports_iff.1 hInv.seenPool).1
  have hfixL : ∀ ℓ ∈ y.pool.lk.dom, ρ ℓ = ℓ := fun ℓ hℓ =>
    hP.fix (FMap.dom_subset_of_supports hTs.1 hℓ)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_left _ hℓ))
  have hfixT : ∀ a ∈ y.pool.th.dom, ρ a = a := fun a ha =>
    hP.fix (FMap.dom_subset_of_supports hTs.2 ha)
      (Finset.disjoint_left.1 hInv.ownWait (Finset.mem_union_right _ ha))
  have hlkv : ∀ ℓ, (ρ • y.pool).lk.val ℓ = (y.pool.lk.val ℓ).map (ρ • ·) := FMap.smul_val_fix hfixL
  have hthv : ∀ a, (ρ • y.pool).th.val a = (y.pool.th.val a).map (ρ • ·) := FMap.smul_val_fix hfixT
  have hσT := Tbl.supports_iff.1 (Cfg.supports_iff.1 hσD).1
  have hσlk : ∀ n, n ∉ D → σ.lk.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.1 h)
  have hσth : ∀ n, n ∉ D → σ.th.val n = none := fun n hn =>
    FMap.val_eq_none fun h => hn (FMap.dom_subset_of_supports hσT.2 h)
  have hprσ : ∀ n ∈ y.priv, σ.lk.val n = none ∧ σ.th.val n = none := fun n hn =>
    ⟨FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_left _ h),
      FMap.val_eq_none fun h => Finset.disjoint_left.1 hInv.privApart hn (Finset.mem_union_right _ h)⟩
  have hk : ∀ {a' : (thrSigF 𝔸 Fml S).Act} {κ' : (thrSigF 𝔸 Fml S).R a' → Tree (thrSigF 𝔸 Fml S).R Y}
      {p' : Part 𝔸 W Fml}, y.pool.pool.val s = some (Tree.node a' κ', p') →
      a'.kind = Sum.inr ThrKind.detach := fun h =>
    congrArg (fun a => a.kind) (Tree.node_act_inj (Prod.mk.inj (Option.some.inj (h.symm.trans h3))).1)
  cases hst with
  | base ht => exact absurd ht (hna _ _ _ _)
  | ret ht =>
    exact absurd (Prod.mk.inj (Option.some.inj (ht.symm.trans h3))).1 (Tree.ret_ne_node _ _ _)
  | fork ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stop ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | stopRest ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | join ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | newlock ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | acquire ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | release ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | destroy ht => exact absurd (hk ht) (by intro h; injection h with h; cases h)
  | @detach a' κ' p₁ p' T' ht hact =>
  obtain ⟨hte, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans h3))
  cases Tree.node_act_inj hte
  obtain rfl := Tree.node_inj hte
  cases hact with
  | detach _ Q' e' h1' h2' h3' h4' =>
  have h2'' : y.pool.th.val a = some (Q', e') := h3'
  rw [h1] at h2''
  obtain ⟨rfl, hee⟩ : Q = Q' ∧ e = e' := by
    have := Option.some.inj h2''
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  subst hee
  have had : a ∈ y.pool.th.dom := FMap.mem_dom_of_eq_some h1
  have ha := hfixT a had
  have hd : a ∈ (ρ • y.pool).th.dom := by rw [FMap.hdom, hthv a, h1]; simp
  have ht' := Cfg.pool_smul_node ρ (σ := y.pool) h3
  rw [← hPool.pool] at ht'
  have hh := NomSepAlg.join_smul ρ h1'
  rw [smul_hdl, ha] at hh
  obtain ⟨e₀, he₀⟩ := th_of_hdl hF' ht' hh
  have hc : a ∈ y.priv ∨ a ∈ σ.th.dom := by
    by_contra hc
    rw [hTbl.th a, ite_eq_left hd, ite_eq_right hc] at he₀
    cases he₀
  have hk'a : a ∈ k'.2.1.dom := by
    rw [FMap.join_dom (part_join_iff.1 hjk).2.1]
    exact Finset.mem_union_right _ (by simp [hdl])
  exact own_node (l := .detach a) (r' := r') (k₀ := hdl W a Q) H.semEq h3
    NodeOf.detach (TAct.detach a Q e h1' h2' h3' h4') hj hjk ha
    (Finset.empty_subset _) (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl)
    ⟨fun h => absurd h (by simp [Lbl.isLk]), fun _ => rfl, by simp [hdl, Lbl.ent], by simp [hdl]⟩
    (fun h => absurd h (by simp [Lbl.isLk]))
    (fun _ => by
      show σ'.th.val a = _
      rw [hTbl.th a, ite_eq_left hd, ite_eq_left hc, hthv a]; rfl)
    (fun h => absurd h (by simp [Lbl.isLk]))
    (fun _ => by
      simp only [Lbl.ent, Tbl.thDel, FMap.val_erase_self, Option.map_none, ← hρ]
      rw [ite_eq_right (by simp)]; exact (ite_eq_left (Or.inr hk'a)).symm)
    (fun n hn => absurd hn (Finset.notMem_empty n))
    (fun _ => ⟨by rcases hc with h | h <;> simp [Lbl.ent, h], Or.inr (Or.inr (by simp [Lbl.ent, Tbl.thDel]))⟩)
    hPool hTbl

private theorem own_target (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {g z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {pre : List (𝔸 × 𝔸)} {σ' : Cfg 𝔸 S W Fml Y}
    {x' : LibSt 𝔸 S W Fml Y E.Q} {z' : Part 𝔸 W Fml}
    (hkind : OwnKind y.pool y.priv s T₁ k₀)
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env))
      (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hP : Proph pre y)
    (hP₁ : Proph pre (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)))
    (hPool : BackPool (bdPerm pre) σ y σ') (hTbl : BackTbl (bdPerm pre) gh.Pc σ y σ')
    (hLib : BackLib fz (pre.map Prod.snd).toFinset gh.Pc D σ y.env (E.part y.env.env) x')
    (hF' : FitsAt sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') z')
    (hInv : BackInv sem own G gh D σ y ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)
      (E.part y.env.env))
    (hInv₁ : BackInv sem own G gh (D ∪ N ∪ supp z.1) σ
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
      ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) (E.part y.env.env))
    (hσD : Supports (↑D : Set 𝔸) σ) (hyD : Supports (↑D : Set 𝔸) y)
    (hfit : FitsAt sem σ g z) (hg : g.2 = y.shown.2) (hBd : Disjoint B (D ∪ supp z.1))
    (hNs : N ⊆ y.seen ∪ B) :
    ∃ (s' : 𝔸) (N' : Finset 𝔸) (σ'' : Cfg 𝔸 S W Fml Y),
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') s' B N' σ'' ∧
      N' ⊆ D ∪ N ∪ supp z.1 ∪ (pre.map Prod.snd).toFinset ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
  have hσ'' : ∃ σ'' : Cfg 𝔸 S W Fml Y,
      Step M sem σ' ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part x') (bdPerm pre s) B
        (N.map (bdPerm pre).toEmbedding) σ'' ∧
      BackPool (bdPerm pre) σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' ∧
      BackTbl (bdPerm pre) gh.Pc σ
        (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
          LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) σ'' := by
    cases hkind with
    | plain =>
      exact own_plain H rfl rfl hst hna hj hjk hprod hshown hsup hP hP₁ hPool hTbl hLib hF'
          hInv hInv₁ hσD hyD hfit hg hBd hNs
    | deferRel h1 h2 h3 =>
      exact own_deferRel H rfl rfl h1 h2 h3 hst hna hj hjk hprod hshown hsup hP
          hP₁ hPool hTbl hLib hF' hInv hInv₁ hσD hyD hfit hg hBd hNs
    | deferStop h1 h2 h3 h4 =>
      exact own_deferStop H rfl rfl h1 h2 h3 h4 hst hna hj hjk hprod hshown
          hsup hP hP₁ hPool hTbl hLib hF' hInv hInv₁ hσD hyD hfit hg hBd hNs
    | destroy h1 h2 h3 =>
      exact own_destroy H rfl rfl h1 h2 h3 hst hna hj hjk hprod hshown hsup hP
          hP₁ hPool hTbl hLib hF' hInv hInv₁ hσD hyD hfit hg hBd hNs
    | join h1 h2 h3 =>
      exact own_join H rfl rfl h1 h2 h3 hst hna hj hjk hprod hshown hsup hP
          hP₁ hPool hTbl hLib hF' hInv hInv₁ hσD hyD hfit hg hBd hNs
    | detach h1 h2 h3 =>
      exact own_detach H rfl rfl h1 h2 h3 hst hna hj hjk hprod hshown hsup hP
          hP₁ hPool hTbl hLib hF' hInv hInv₁ hσD hyD hfit hg hBd hNs
  obtain ⟨σ'', h1, h2, h3⟩ := hσ''
  refine ⟨_, _, σ'', h1, ?_, h2, h3⟩
  obtain ⟨-, -, -, hDwait, -, -, -, -⟩ := LzSt.supports_iff.1 hyD
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hn
  rcases Finset.mem_union.1 (hNs hm) with h | h
  · rcases Finset.mem_union.1 (bdPerm_seen hP hDwait (hInv.seenD h)) with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h'))
    · exact Finset.mem_union_right _ h'
  · have hw : m ∉ y.wait := Finset.disjoint_left.1 hInv₁.privWait (Finset.mem_union_right _ h)
    have e : bdPerm pre m = m := hP₁.fix (Finset.mem_union_right _ h) hw
    show bdPerm pre m ∈ _
    rw [e]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))

theorem proof_back_thr_own (H : BackHyp M sem E fz own G) {gh : BkGh 𝔸} {D : Finset 𝔸}
    {σ σ₁ : Cfg 𝔸 S W Fml Z} {g g₁ z : Part 𝔸 W Fml} {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {σ₂' : Cfg 𝔸 S W Fml Y} {T₁ : Tbl 𝔸 W Fml} {k₀ k' r' g₁' : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸}
    (hkind : OwnKind y.pool y.priv s T₁ k₀)
    (hst : Step M sem (y.pool.withTbl T₁) ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env) s B N σ₂')
    (hna : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y) (p : Part 𝔸 W Fml),
      y.pool.pool.val s ≠ some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hj : Join σ₂'.rest k₀ r') (hjk : Join y.park k₀ k')
    (hprod : BigJoin ((σ₂'.setRest r').part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part y.env)) (σ₂'.setRest r').slots g₁')
    (hshown : (LzSt.shown (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))).2 = y.shown.2)
    (hsup : ∀ s₁ : Finset 𝔸, Supports (↑s₁ : Set 𝔸) y.pool →
      Supports (↑s₁ : Set 𝔸) T₁ ∧ supp k₀ ⊆ s₁)
    (hzD : supp z.1 ⊆ D) :
    BackRestAt M sem E fz own G bs gh D σ g z y B N (.quiet : MvLbl 𝔸 W Fml Z) false σ₁ g₁
      (⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩ :
        LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)) := by
  intro D' σ' x' hB hI hσD hyD hfit _ _ hmv _ hBd hout _ hpr hg _ hNs _ hI₁
  cases hmv
  obtain ⟨pre, hbs, hP, hPool, hTbl, hLib, -, hD', z', hF'⟩ := hB
  obtain ⟨pre₁, hbs₁, hP₁⟩ := hpr
  obtain rfl : pre₁ = pre := List.append_cancel_right (hbs₁.symm.trans hbs)
  obtain ⟨s', N', σ'', hst', hN', hPool₁, hTbl₁⟩ := own_target H hkind hst hna hj hjk hprod hshown
    hsup hP hP₁ hPool hTbl hLib hF' hI hI₁ hσD hyD hfit hg hBd hNs
  obtain ⟨D'', σ₃, x'', hrel, hreach⟩ := own_finish H
    (x₁ := ⟨σ₂'.setRest r', g₁', y.env, y.wait, y.priv ∪ B, y.bound, y.seen ∪ B, k'⟩)
    hbs rfl rfl hP hP₁ hPool hTbl hLib hD' hF' hI
    hI₁ hyD hfit hzD hout hst' (hBd.mono_right Finset.subset_union_left)
    (Finset.disjoint_left.2 fun n hn hnU => by
      rw [List.mem_toFinset, List.mem_map] at hnU
      obtain ⟨c, hc, rfl⟩ := hnU
      exact hP₁.seen c hc (Finset.mem_union_right _ hn))
    hNs hN' hPool₁ hTbl₁
  exact ⟨D'', σ₃, x'', hrel, fun _ => hreach, fun h => absurd h (by simp)⟩

end

end SSA.V292a0645.SC.Pool
