module

public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolResumeMerge.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

omit [Infinite A] [DecidableEq A] in
private theorem empty_back {β : Type u} [SMul (FinPerm A) β] (m : FMap A β) (π : FinPerm A)
    (h : (π • m).dom = ∅) : m.dom = ∅ := by
  simpa only [FMap.smul_dom, Finset.map_eq_empty] using h

omit [Infinite A] in
private theorem rename_empty {σ : Cfg A S W F Z} {ρ : Cfg A S W F Y}
    (h : PRel (Cont d) NoRes σ ρ) (he : σ.pool.dom = ∅) (π : FinPerm A) :
    PRel (Cont d) NoRes (π • σ) (π • ρ) := by
  have he' : ρ.pool.dom = ∅ := h.pool.dom_eq.trans he
  refine ⟨by simp [h.tbl], by simp [h.rest], ?_, ?_, by simp [h.tok]⟩
  · intro a
    exact Or.inl ⟨FMap.val_eq_none (by simp [FMap.smul_dom, he]),
      FMap.val_eq_none (by simp [FMap.smul_dom, he'])⟩
  · intro a
    exact Or.inl ⟨by simp [cont_out_none_left h], by simp [cont_out_none h]⟩

-- Only empty observations need the whole configuration to commute with renaming.
theorem end_merge {I : Finset A × Cfg A S W F Y × E.Q → Prop}
    {u u' : Finset A × Cfg A S W F Y × E.Q}
    {v v' : Finset A × Cfg A S W F Z × (Cfg A S W F Y × Part A W F × E.Q)}
    (fr : FRelOf sem E I d u v) (br : BRel sem E d v' u') (he : u.2.1.pool.dom = ∅)
    (π : FinPerm A) (eq : π • v'.2 = v.2) : π • u'.2 = u.2 := by
  obtain ⟨D₁, σ, q⟩ := u
  obtain ⟨D₂, σ', q'⟩ := u'
  obtain ⟨L₁, α, β, g, x⟩ := v
  obtain ⟨L₂, α', β', g', x'⟩ := v'
  have ex := br.q_eq
  have ey := fr.q_eq
  obtain ⟨eα, restEq⟩ := Prod.mk.inj eq
  obtain ⟨eβ, eg⟩ := Prod.mk.inj restEq
  change π • β' = β at eβ
  change q' = x' at ex
  change x = q at ey
  have exy : π • q' = q := by
    rw [ex, ← ey]
    exact (Prod.mk.inj eg).2
  have heα := (fr.end_inv he).1
  obtain ⟨ρ, hP, hJ, -⟩ := fr
  obtain ⟨τ, ρ', hU, hP', hJ', -⟩ := br
  have hep : α'.pool.dom = ∅ := empty_back α'.pool π (by rw [← Cfg.smul_pool, eα, heα])
  have heo : α'.out.dom = ∅ := empty_back α'.out π (by
    rw [← Cfg.smul_out, eα]
    exact Finset.eq_empty_of_forall_notMem fun a ha => by
      obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 ha
      rw [cont_out_none_left hP a] at hy
      cases hy)
  have eqτ : τ = α' := (show Unret ∅ α' τ from heo ▸ hU).eq_of_empty
  subst τ
  have hpπ := rename_empty hP' hep π
  rw [eα] at hpπ
  have er : π • ρ' = ρ := PRel.cont_func hP hpπ
  cases hJ with
  | mk hsp _ _ _ _ =>
    cases hJ' with
    | mk hsp' _ _ _ _ =>
      have hπ := Split.smul π hsp'
      rw [er, eβ] at hπ
      exact Prod.ext (hπ.func hsp) exy

variable {u w : Finset A × Cfg A S W F Y × E.Q}
  {v v' : Finset A × Cfg A S W F Z × (Cfg A S W F Y × Part A W F × E.Q)}

-- Transport every finite, nondivergent test through resumption. The source
-- and target states can have different reservations and observer states.
theorem finite_resume (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a)
    (fr : FRelOf sem E (Sound M sem E) d u v)
    (br : BRel sem E d v' w)
    (h : ShLeB387 M sem (E.resume M sem d fun _ => False) G v v')
    {Φ : Cfg A S W F Y × E.Q → Prop} (hΦ : Shown Φ false)
    (hf : (sys M sem E).Fin (fun x => Φ x.2) false u) :
    (sys M sem E).Fin (fun x => UpTo G Φ x.2) false w := by
  obtain ⟨⟨D₁, σ, q⟩, hx, hφ, -⟩ := hf
  obtain ⟨⟨L, τ, s⟩, hr, fr'⟩ := (resume_split_sound hW).reach fr hx
  rcases hΦ.1 σ q hφ with he | hall
  · have he' := (fr'.end_inv he).1
    obtain ⟨y, hy, ⟨π, hπ, heq⟩, -⟩ := h.fin (fun x => x = (τ, s)) false
      ⟨fun _ _ eq => Or.inl (by rw [(Prod.mk.inj eq).1]; exact he'), fun e => nomatch e⟩
      ⟨(L, τ, s), reach_resume_iff.2 hr, rfl, fun e => nomatch e⟩
    obtain ⟨z, hz, hb⟩ := (resume_merge hW hP).reach br (reach_resume_iff.1 hy)
    exact ⟨z, hz, ⟨π, hπ, by rw [end_merge fr' hb he π heq]; exact hφ⟩,
      fun e => nomatch e⟩
  · obtain ⟨y, hy, ⟨π, hπ, heq⟩, -⟩ := h.fin (fun x => x.2.2.2 = q) false
      ⟨fun _ _ eq => Or.inr (fun _ => eq), fun e => nomatch e⟩
      ⟨(L, τ, s), reach_resume_iff.2 hr, fr'.q_eq, fun e => nomatch e⟩
    obtain ⟨z, hz, hb⟩ := (resume_merge hW hP).reach br (reach_resume_iff.1 hy)
    have hpq : π • z.2.2 = q := (congrArg (π • ·) hb.q_eq).trans heq
    exact ⟨z, hz, ⟨π, hπ, by change Φ (π • z.2.1, π • z.2.2); rw [hpq]; exact hall _⟩,
      fun e => nomatch e⟩

theorem infinite_resume (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a)
    (fr : FRelOf sem E (Sound M sem E) d u v)
    (br : BRel sem E d v' w)
    (h : ShLeB387 M sem (E.resume M sem d fun _ => False) G v v')
    (hi : (sys M sem E).Inf u) : (sys M sem E).Inf w :=
  (resume_merge hW hP).inf br (Sys3.inf_apart_false_iff.1 (inf_resume_iff.1
    (h.inf (inf_resume_iff.2 (Sys3.inf_apart_false_iff.2 ((resume_split_sound hW).inf fr hi))))))

omit [Infinite A] in
private theorem bot_back {σ : Cfg A S W F Y} {π : FinPerm A} (h : (π • σ).AtBot) :
    σ.AtBot := by
  obtain ⟨t, p, hp⟩ := h
  rw [Cfg.smul_pool] at hp
  have ht := FMap.smul_val_of_some π⁻¹ hp
  rw [inv_smul_smul, Prod.smul_mk, Tree.smul_bot] at ht
  exact ⟨_, _, ht⟩

-- Adapt Krishnaswami's seq_div_via_sound to an orbit-closed stopping test.
theorem divergent_resume (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a)
    (B : E.Q → Prop) (hinv : ∀ π : FinPerm A, (∀ a ∈ G, π a = a) → ∀ q, B (π • q) → B q)
    (fr : FRelOf sem E (Sound M sem E) d u v) (br : BRel sem E d v' w)
    (h : ShLeB387 M sem (E.resume M sem d B) G v v')
    (hmk : ∀ q b n l q', ¬ E.move q b n l true q')
    (halt : ∀ q, B q → ∀ b n l acc q', ¬ E.move q b n l acc q')
    {u' : Finset A × Cfg A S W F Y × E.Q} (hr : (sys M sem E).Reach u u')
    (hb : B u'.2.2) (hd : (sys M sem E).Div u') :
    ∃ w', (sys M sem E).Reach w w' ∧ B w'.2.2 ∧ (sys M sem E).Div w' := by
  obtain ⟨x, hx, fx⟩ := (resume_split_sound hW).reach fr hr
  have hd' := (resume_split_sound hW).div fx hd
  have bx : B x.2.2.2.2 := by rw [fx.q_eq]; exact hb
  have keep := w3r_keep (M := M) (sem := sem) (d := d) B
  have keep' : ∀ s s', (W3r M sem E d).joined.SReach s s' → B s.2.2.2.2 → B s'.2.2.2.2 := by
    intro s s' hs hsB
    induction hs with
    | refl => exact hsB
    | tail _ ht ih => exact keep _ _ ih ht
  rcases Sys3.div_cases (fun v => B v.2.2.2.2) hd' with ⟨s, hs, hdiv⟩ | ⟨s, hs, hbot⟩ | hi
  · obtain ⟨y, hy, ⟨π, hπ, by'⟩, dy⟩ := h.fin (fun a => B a.2.2.2) true
      ⟨fun _ _ hy => Or.inr fun _ => hy, fun _ _ _ _ hy => hy⟩
      ⟨s, reach_resume_iff.2 (hx.trans hs.reach), keep' _ _ hs bx, fun _ => div_resume_iff.2 hdiv⟩
    obtain ⟨z, hz, bz⟩ := (resume_merge hW hP).reach br (reach_resume_iff.1 hy)
    exact ⟨z, hz, by rw [bz.q_eq]; exact hinv π hπ _ by',
      (resume_merge hW hP).div bz (Sys3.div_joined_of_apart (div_resume_iff.1 (dy rfl)))⟩
  · obtain ⟨y, hy, ⟨π, hπ, by', bot⟩, -⟩ :=
      h.fin (fun a => B a.2.2.2 ∧ a.2.1.AtBot) false
        ⟨fun _ _ hy => Or.inr fun _ => hy, fun e => nomatch e⟩
        ⟨s, reach_resume_iff.2 (hx.trans hs.reach), ⟨keep' _ _ hs bx, hbot⟩, fun e => nomatch e⟩
    obtain ⟨z, hz, bz⟩ := (resume_merge hW hP).reach br (reach_resume_iff.1 hy)
    exact ⟨z, hz, by rw [bz.q_eq]; exact hinv π hπ _ by',
      (resume_merge hW hP).div bz
        (Sys.Div.of_bot (S := (W3r M sem E d).joined) (Or.inr (bot_back bot)))⟩
  · have hn : ∀ s s', ¬ (W3r M sem E d).m s true s' := fun _ _ hm => by
      obtain ⟨_, _, _, step⟩ := w3r_move hm
      exact hmk _ _ _ _ _ step
    have hh : ∀ s acc s', B s.2.2.2.2 → ¬ (W3r M sem E d).m s acc s' := fun _ _ _ hb hm => by
      obtain ⟨_, _, _, step⟩ := w3r_move hm
      exact halt _ hb _ _ _ _ _ step
    have inf := Sys.Inf.of_reach (Sys3.reach_apart_iff.2 hx) (Sys3.inf_apart_of_infB keep bx hi)
    obtain ⟨y, hy, by', hi'⟩ := Sys3.inf_apart_reach hn (inf_resume_iff.1 (h.inf (inf_resume_iff.2 inf)))
    obtain ⟨z, hz, bz⟩ := (resume_merge hW hP).reach br hy
    exact ⟨z, hz, by rw [bz.q_eq]; exact by',
      (resume_merge hW hP).div bz (Sys3.div_of_inf_apart keep hh by' hi')⟩

end SSA.Pool.DoneBind.Proofs
