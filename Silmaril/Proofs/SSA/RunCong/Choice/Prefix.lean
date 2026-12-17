module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms

/-!
Run validity of a lifted base prefix before a continuation.

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15, row 8,
at 212a869c4e9041f8e76f2ae708ad5dfabe25f039. Silmaril extension, 17 December 2026.
-/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

namespace Pool

variable {Y : Type u} [Nominal 𝔸 Y]

namespace RunChoice

variable {E : Pool.Env 𝔸 W Fml X} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
  {d : X → Tree (thrSigF 𝔸 Fml S).R Y}

/-- Before a result is available the environment can make the same moves
independently of the result type. Suppress exactly the moves that take a result. -/
private def before (E : Pool.Env 𝔸 W Fml X) (Y : Type u) : Pool.Env 𝔸 W Fml Y where
  Q := E.Q
  part := E.part
  move q B N l acc q' := ∃ l₀, E.move q B N l₀ acc q' ∧ LRel NoRes l₀ l

private instance [MulAction (FinPerm 𝔸) E.Q] : MulAction (FinPerm 𝔸) (before E Y).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) E.Q)

private theorem before_named [MulAction (FinPerm 𝔸) E.Q] (h : E.Named D) :
    (before E Y).Named D where
  part := h.part
  move π hp q B N l acc q' hm := by
    obtain ⟨l₀, hm, hr⟩ := hm
    exact ⟨π • l₀, h.move π hp _ _ _ _ _ _ hm, hr.smul_noRes π⟩
  known _ _ _ _ _ _ hm := by
    obtain ⟨_, hm, _⟩ := hm
    exact h.known _ _ _ _ _ _ hm
  made s q B N l acc q' hs hq hm := by
    obtain ⟨l₀, hm, hr⟩ := hm
    obtain ⟨h1, h2⟩ := h.made s _ _ _ _ _ _ hs hq hm
    obtain ⟨hg, hn⟩ := hr.names_noRes
    rw [← hg]
    exact ⟨h1, MvLbl.supports_iff.2 (hn ▸ MvLbl.supports_iff.1 h2)⟩
  fresh _ _ _ _ _ _ hm := by
    obtain ⟨_, hm, hr⟩ := hm
    rw [← hr.made_noRes]
    exact h.fresh _ _ _ _ _ _ hm

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
private theorem one_cont : PRel (Cont d) NoRes (Cfg.one T t c p o)
    (Cfg.one T t (Tree.bind c d) p o) := by
  refine ⟨rfl, rfl, ?_, MRel.empty, rfl⟩
  intro s
  by_cases hs : s = t
  · subst s
    exact .inr ⟨_, _, FMap.val_single_self .., FMap.val_single_self .., rfl, rfl⟩
  · exact .inl ⟨FMap.val_single_of_ne hs _, FMap.val_single_of_ne hs _⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- Until the sole thread returns, each open transition can be replayed
with the continuation attached. After return only its outbox can be populated. -/
private theorem track {b : Tree S.R X} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hf : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.thrF b) p o, q) v) :
    (v.2.1.pool.dom = ∅ ∧ v.2.1.out.dom ⊆ {t}) ∨
    ∃ τ, (sys M sem (before E Y)).Reach (D, Cfg.one T t (Tree.bind (Tree.thrF b) d) p o, q)
      (v.1, τ, v.2.2) ∧ PRel (Cont d) NoRes v.2.1 τ := by
  induction hr with
  | refl => exact .inr ⟨_, .refl _, one_cont⟩
  | @tail u v hr htr ih =>
    rcases htr with hst | ⟨acc, hm⟩
    · cases hst with
      | @mk D₁ σ σ' q₁ s B N z hF st hd =>
        rcases ih with ⟨he, _⟩ | ⟨τ, reached, rel⟩
        · exact (Finset.notMem_empty _ (he ▸ st.mem_pool)).elim
        by_cases ret : ∃ x r, σ.pool.val s = some (Tree.ret x, r)
        · obtain ⟨x, r, hx⟩ := ret
          have sh := (Refinement.DeterministicPools.reached_base hf hr).2
          have ids : σ.pool.dom = {t} := by
            rcases sh with he | ⟨U, a, w, e⟩
            · exact (Finset.notMem_empty _ (he ▸ st.mem_pool)).elim
            · change σ = _ at e
              rw [e]
              rfl
          have es : s = t := Finset.mem_singleton.1 (ids ▸ st.mem_pool)
          obtain ⟨_, en, er⟩ := st.ret_inv hx
          have out := st.ids
          rw [ids, rel.out_empty, en, Finset.union_empty, Finset.union_empty] at out
          refine .inl ⟨?_, Finset.subset_union_right.trans out⟩
          change σ'.pool.dom = ∅
          rw [er]
          change σ.pool.dom.erase s = ∅
          rw [ids, es, Finset.erase_singleton]
        · obtain ⟨τ', st', rel'⟩ := st.rel rel (by
            intro a a' r ha ha' hbot
            obtain ⟨d₁, he, hc⟩ := rel.thr ha
            have e : a' = Tree.bind a d := (Prod.mk.inj (Option.some.inj (ha'.symm.trans he))).1.trans hc
            rw [e]
            exact head_cont d hbot fun x ex => ret ⟨x, r, ex ▸ ha⟩)
          exact .inr ⟨τ', reached.tail (.inl (.mk (rel.fitsAt hF) st' hd)), rel'⟩
    · cases hm with
      | @mk D₁ σ σ' q₁ q₂ B N l z hF env mv fit hd =>
        rcases ih with ⟨he, ho⟩ | ⟨τ, reached, rel⟩
        · exact .inl ⟨(congrArg FMap.dom mv.pool_eq).trans he, mv.ids.2.trans ho⟩
        obtain ⟨l', τ', mv', rel', labels⟩ := mv.rel rel
        exact .inr ⟨τ', reached.tail (.inr ⟨acc, .mk (rel.fitsAt hF)
          ⟨l, env, labels⟩ mv' (rel'.fits_iff.2 fit) hd⟩), rel'⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
private theorem bind_fault (h : ThrFault M sem D c p o) :
    ThrFault M sem D (Tree.bind c d) p o := by
  rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨a, k, rfl⟩
  · exact (not_thrFault_bot h).elim
  · cases h <;> exact (Tree.ret_ne_node _ _ _ (by assumption)).elim
  · rw [Tree.bind_node]
    exact h.of_root _

end RunChoice

theorem RunChoice.thrF_of_bind
    {b : Tree S.R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} (hb : Supports (↑D : Set 𝔸) b)
    (h : ValidRuns M sem Post (fun _ => ∅) D (Tree.bind (Tree.thrF b) d) p) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF b) p := by
  refine ⟨Tree.thrF_supports hb, ?_⟩
  intro E _ D₁ q t T o hD hk ho hf D' σ' q' hr
  rcases track (d := d) hf hr with ⟨he, hout⟩ | ⟨τ, reached, rel⟩
  · refine ⟨?_, fun _ _ _ hx => ⟨Finset.mem_singleton.1 (hout (FMap.mem_dom_of_eq_some hx)), trivial⟩, ?_⟩
    · rintro ⟨s, _, _, hs, _⟩
      exact Finset.notMem_empty s (he ▸ FMap.mem_dom_of_eq_some hs)
    · intro _ _ hs
      exact (Finset.notMem_empty t (he ▸ FMap.mem_dom_of_eq_some hs)).elim
  · have start : Start (before E Y) D₁ T t p o q :=
      ⟨before_named hk.env, hk.id, hk.tbl, hk.part, hk.tok, hk.state⟩
    have ok := h.runs (before E Y) D₁ q t T o hD start ho (one_cont.fits_iff.2 hf) D' τ q' reached
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s, a, r, hs, bad⟩
      obtain ⟨_, ht, rfl⟩ := rel.thr hs
      exact ok.nofault ⟨s, _, r, ht, rel.tok.symm ▸ bind_fault bad⟩
    · intro s x r hs
      exact (Finset.notMem_empty s (rel.out_empty ▸ FMap.mem_dom_of_eq_some hs)).elim
    · intro κ r hs
      obtain ⟨_, ht, rfl⟩ := rel.thr hs
      rw [Tree.bind_node] at ht
      exact ok.stop _ _ ht

end Pool
end SSA
