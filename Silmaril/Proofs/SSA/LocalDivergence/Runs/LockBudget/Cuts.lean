module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms

/-!
# Endpoint divergence and divergent continuations after finite cuts

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W F X Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : F → Set (Part 𝔸 W F)} {E : Pool.Env 𝔸 W F Y}
  {c : X → Tree (thrSigF 𝔸 F S).R (Y ⊕ X)} {d : X → Tree (thrSigF 𝔸 F S).R Y}

namespace CutProofs

private def Both (c : X → Tree (thrSigF 𝔸 F S).R (Y ⊕ X)) (d : X → Tree (thrSigF 𝔸 F S).R Y)
    (a b : Tree (thrSigF 𝔸 F S).R Y) : Prop :=
  a = b ∨ ∃ v, Bnd (Tree.dagger c) v a ∧ CutGE c d 0 v b

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 F] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem inspect {a b} (h : Both c d a b) :
    (a = ⊥ ∧ b = ⊥) ∨ Head (Both c d) Eq a b ∨ ∃ x, d x ≠ Tree.dagger c x ∧ b = d x := by
  have same : ∀ a, (a = ⊥ ∧ a = ⊥) ∨ Head (Both c d) Eq a a := by
    intro a
    rcases Tree.cases a with rfl | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.ret rfl)
    · exact .inr (.node (fun _ => .inl rfl))
  rcases h with rfl | ⟨v, rfl, m, _, rfl⟩
  · exact (same a).imp_right Or.inl
  induction m using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    rcases Tree.cases v with rfl | ⟨y | x, rfl⟩ | ⟨act, k, rfl⟩
    · rw [Tree.bot_bind, Tree.bot_bind]; exact .inl ⟨rfl, rfl⟩
    · rw [Tree.ret_bind, Tree.ret_bind]; exact .inr (.inl (.ret rfl))
    · rw [Tree.ret_bind, Tree.ret_bind, Sum.elim_inr, Sum.elim_inr]
      cases m with
      | zero =>
        rw [Tree.cutOff, Tree.rounds, Tree.ret_bind, Sum.elim_inr]
        by_cases e : d x = Tree.dagger c x
        · rw [e]; exact (same _).imp_right Or.inl
        · exact .inr (.inr ⟨x, e, rfl⟩)
      | succ m =>
        rw [Tree.cutOff_succ, Tree.dagger_fix]
        exact ih m (Nat.lt_succ_self _) (c x) (Nat.zero_le _)
    · rw [Tree.bind_node, Tree.bind_node]
      exact .inr (.inl (.node (fun r => .inr ⟨k r, rfl, m, Nat.zero_le _, rfl⟩)))

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 F] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem pair {σ ρ : Cfg 𝔸 S W F Y} {μ : Cfg 𝔸 S W F (Y ⊕ X)}
    (a : PRel (Bnd (Tree.dagger c)) InlRel μ σ) (b : PRel (CutGE c d 0) InlRel μ ρ) :
    PRel (Both c d) Eq σ ρ := by
  refine ⟨b.tbl.trans a.tbl.symm, b.rest.trans a.rest.symm, ?_, ?_, b.tok.trans a.tok.symm⟩
  · intro i
    rcases a.pool i with ⟨empty, h⟩ | ⟨u, v, hm, hv, p, e⟩
    · exact .inl ⟨h, b.pool.none_left empty⟩
    obtain ⟨w, hw, q, f⟩ := b.pool.left hm
    exact .inr ⟨v, w, hv, hw, .inr ⟨u.1, p, q⟩, f.trans e.symm⟩
  · intro i
    rcases a.out i with ⟨empty, h⟩ | ⟨u, v, hm, hv, p, e⟩
    · exact .inl ⟨h, b.out.none_left empty⟩
    obtain ⟨w, hw, q, f⟩ := b.out.left hm
    exact .inr ⟨v, w, hv, hw, Sum.inl.inj (p.symm.trans q), f.trans e.symm⟩

variable (idle : ∀ x, d x ≠ Tree.dagger c x → ∀ D (σ : Cfg 𝔸 S W F Y) q t p,
  σ.pool.val t = some (d x, p) → Fits sem σ (E.part q) → (sys M sem E).Div (D, σ, q))

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
include idle in
private theorem suffix {σ ρ : Cfg 𝔸 S W F Y} {D : Finset 𝔸} {q : E.Q}
    (rel : PRel (Both c d) Eq σ ρ) (ok : Fits sem σ (E.part q)) (a : (sys M sem E).Div (D, σ, q)) :
    (sys M sem E).Div (D, ρ, q) := by
  let U := sys M sem E
  let P := fun v => U.Div v ∨ ∃ σ, PRel (Both c d) Eq σ v.2.1 ∧ Fits sem σ (E.part v.2.2) ∧
    U.Div (v.1, σ, v.2.2)
  refine ⟨P, .inr ⟨_, rel, ok, a⟩, ?_⟩
  rintro ⟨V, τ, z⟩ h
  have done : U.Div (V, τ, z) → U.bot (V, τ, z) ∨ ∃ w, U.step (V, τ, z) w ∧ P w := by
    intro e
    rcases e.unfold with stop | ⟨_, step, yes⟩
    · exact .inl stop
    · exact .inr ⟨_, step, .inl yes⟩
  rcases h with yes | ⟨μ, r, fit, div⟩
  · exact done yes
  by_cases alt : ∃ x, d x ≠ Tree.dagger c x ∧ ∃ t p, τ.pool.val t = some (d x, p)
  · obtain ⟨x, ne, t, p, ht⟩ := alt
    exact done (idle x ne V τ z t p ht (r.fits_iff.mpr fit))
  have actual : ∀ t u v p, μ.pool.val t = some (u, p) → τ.pool.val t = some (v, p) →
      (u = ⊥ ∧ v = ⊥) ∨ Head (Both c d) Eq u v := by
    intro t u v p ht hv
    obtain ⟨w, hw, both⟩ := r.thr ht
    have e := (Prod.mk.inj (Option.some.inj (hw.symm.trans hv))).1
    rw [e] at both
    rcases inspect both with bot | head | ⟨x, ne, rfl⟩
    · exact .inl bot
    · exact .inr head
    · exact (alt ⟨x, ne, t, p, hv⟩).elim
  rcases div.unfold with ⟨t, p, ht⟩ | ⟨_, e, yes⟩
  · obtain ⟨v, hv, _⟩ := r.thr ht
    rcases actual _ _ _ _ ht hv with ⟨_, rfl⟩ | head
    · exact .inl ⟨t, p, hv⟩
    · have ne : ∀ u v, Head (Both c d) Eq u v → u ≠ ⊥ := by
        intro _ _ h e
        cases h with
        | ret _ => exact Tree.bot_ne_ret _ e.symm
        | node _ => exact Tree.bot_ne_node _ _ e.symm
      exact (ne _ _ head rfl).elim
  cases e with
  | mk prod st dis =>
    obtain ⟨_, step, h⟩ := Step.rel r st (fun u v p hu hv ne =>
      (actual _ u v p hu hv).resolve_left fun bot => ne bot.1)
    exact .inr ⟨_, .mk (r.fitsAt prod) step dis, .inr ⟨_, h, st.fits fit, yes⟩⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
include idle in
theorem divAt_cut {T : Tbl 𝔸 W F} {t : 𝔸} {x : X} {p : Part 𝔸 W F} {o : Option F} {D : Finset 𝔸}
    {q z : E.Q} (fit : Fits sem (Cfg.one T t (Tree.dagger c x) p o) (E.part q))
    (h : DivAt M sem E D (Cfg.one T t (Tree.dagger c x) p o) q z) :
    ∃ n, ∀ m ≥ n, DivAt M sem E D (Cfg.one T t (Tree.cutOff c d m x) p o) q z := by
  obtain ⟨V, ρ, walk, div⟩ := h
  have ok : ∀ u, (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c x) p o, q) u →
      Fits sem u.2.1 (E.part u.2.2) := by
    intro _ r
    induction r with
    | refl => exact fit
    | tail _ a ih =>
      rcases a with ⟨_, step, _⟩ | ⟨_, _, _, _, yes, _⟩
      · exact step.fits ih
      · exact yes
  let μ : Cfg 𝔸 S W F (Y ⊕ X) := Cfg.one T t (Tree.ret (.inr x)) p o
  have a : PRel (Bnd (Tree.dagger c)) InlRel μ (Cfg.one T t (Tree.dagger c x) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨by simp [Bnd, Tree.ret_bind], rfl⟩, MRel.empty, rfl⟩
  obtain ⟨n, replay⟩ := cut_reach d walk μ a
  refine ⟨n, fun m ge => ?_⟩
  have b : PRel (CutGE c d n) InlRel μ (Cfg.one T t (Tree.cutOff c d m x) p o) :=
    ⟨rfl, rfl, MRel.single t ⟨⟨m, ge, by simp [Tree.ret_bind]⟩, rfl⟩, MRel.empty, rfl⟩
  obtain ⟨τ, _, path, r, r'⟩ := replay _ b
  exact ⟨V, τ, path, suffix idle (pair r r') (ok _ walk) div⟩

end CutProofs
end SSA.Pool.RunLimit
