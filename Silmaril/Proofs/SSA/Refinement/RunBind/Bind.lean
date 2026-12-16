module

public import Silmaril.Proofs.SSA.Refinement.RunBind.Handoff

/-! Sequencing for Neel Krishnaswami's run-valid SC triples.
Induct over finite prefixes, normalizing at every endpoint. -/

public section

namespace SSA.Refinement.RunBind.Proofs

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {d : X → Tree (thrSigF A F S).R Y}
  {D K : Finset A} {t : A} {p : Part A W F} {T : Tbl A W F} {o : Option F}
  {Mid : Finset A → Set (X × Part A W F)} {Post : Finset A → Set (Y × Part A W F)}
  {Sp : Finset A → Set (Part A W F)}

section Observer

variable {E : Pool.Env A W F Y} [MulAction (FinPerm A) E.Q] {q : E.Q}

private theorem initial
    (named : (E.resume M sem d (fun _ => True)).Named K)
    (first : ValidRuns M sem Mid Sp D c p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (tok : StopOk sem Sp o)
    (hn : Known E K (Cfg.one T t (Tree.bind c d) p o) q)
    (fit : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    Invariant M sem E d Mid Post Sp t K (Cfg.one T t (Tree.bind c d) p o) q
      (Cfg.one T t c p o) := by
  let σ := Cfg.one T t (Tree.bind c d) p o
  let n := ((σ.dropThr t).dropTok t).withTbl Tbl.nil
  have j : Split σ σ n := by
    have hc : σ.pool.val t = some (Tree.bind c d, p) := FMap.val_single_self _ _
    have h := Split.start hc (Finset.notMem_empty t)
    rw [show σ.tok.val t = o from tokOne_val_self t o] at h
    exact h
  have rel : PRel (Cont d) NoRes (Cfg.one T t c p o) σ :=
    ⟨rfl, rfl, MRel.single t ⟨rfl, rfl⟩, MRel.empty, rfl⟩
  obtain ⟨z, hz⟩ := fit
  obtain ⟨g, prod⟩ := j.side_exists hz.prod
  have start : Start (E.resume M sem d (fun _ => True)) K T t p o (n, g, q) :=
    ⟨named, st.id, st.tbl, st.part, st.tok, side_known hn st.id prod⟩
  refine ⟨σ, n, g, rel, j, prod, start.known (first.sup.mono sub), ?_, Or.inl ⟨?_, rfl⟩⟩
  · rintro ⟨B, τ, u⟩ hr
    exact first.runs _ K _ t _ _ sub start tok ⟨z, rel.fitsAt_iff.mp (j.fitsAt_left prod hz)⟩
      B τ u hr
  · exact Finset.erase_singleton t

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
private theorem fits_next {u v : Finset A × Cfg A S W F Y × E.Q}
    (h : (sys M sem E).tr u v) : u.1 ⊆ v.1 ∧ Fits sem v.2.1 (E.part v.2.2) := by
  rcases h with st | ⟨_, mv⟩
  · cases st with
    | mk fit st _ =>
      exact ⟨Finset.subset_union_left.trans Finset.subset_union_left, st.fits ⟨_, fit⟩⟩
  · cases mv with
    | mk _ _ _ fit _ =>
      exact ⟨Finset.subset_union_left.trans Finset.subset_union_left, fit⟩

theorem bind_in (hw : NomSepAlg.W1 A W)
    (resume : (E.resume M sem d (fun _ => True)).Named K)
    (beside : (E.beside M sem (fun _ => True)).Named K)
    (first : ValidRuns M sem Mid Sp D c p)
    (next : ∀ B x r, K ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
      ValidRuns M sem Post Sp B (d x) r)
    (sub : D ⊆ K) (st : Start E K T t p o q) (tok : StopOk sem Sp o)
    (sup : Supports (↑K : Set A) (Tree.bind c d))
    (fit : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    {v : Finset A × Cfg A S W F Y × E.Q}
    (hr : (sys M sem E).Reach (K, Cfg.one T t (Tree.bind c d) p o, q) v) :
    OkAt M sem Post Sp t v.1 v.2.1 := by
  have inv : K ⊆ v.1 ∧ Known E v.1 v.2.1 v.2.2 ∧
      (t ∈ v.2.1.pool.dom → StopOk sem Sp (v.2.1.tok.val t)) ∧
      ∃ τ, Invariant M sem E d Mid Post Sp t v.1 v.2.1 v.2.2 τ ∧ NoReturn τ := by
    induction hr with
    | refl =>
      have ht : t ∈ (Cfg.one T t (Tree.bind c d) p o).pool.dom →
          StopOk sem Sp ((Cfg.one T t (Tree.bind c d) p o).tok.val t) := by
        intro _
        simpa only [Cfg.one, tokOne_val_self] using tok
      have hn := st.known sup
      exact ⟨Finset.Subset.refl _, hn, ht, normalize hw hn beside fit ht
        (fun x r => next K x r (Finset.Subset.refl _)) (initial resume first sub st tok hn fit)⟩
    | @tail u v _ tr ih =>
      obtain ⟨hu, hn, ht, τ, h, nr⟩ := ih
      obtain ⟨more, fit'⟩ := fits_next tr
      have hv := hu.trans more
      have hn' := Known.reach hw (Relation.ReflTransGen.single tr) hn
      have ht' : t ∈ v.2.1.pool.dom → StopOk sem Sp (v.2.1.tok.val t) := by
        intro live
        obtain ⟨before, same⟩ := principal tr (hu st.id) live
        rw [same]
        exact ht before
      obtain ⟨τ', h'⟩ := advance hw hn (hu st.id) h nr tr
      exact ⟨hv, hn', ht', normalize hw hn' (beside.mono hv) fit' ht'
        (fun x r => next _ x r hv) h'⟩
  obtain ⟨_, _, _, τ, ⟨l, r, g, rel, sp, _, _, old, k⟩, nr⟩ := inv
  exact combined sp rel nr old.now k

end Observer

theorem bind (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) φ b, b ∈ sem φ → π • b ∈ sem (π • φ))
    (hd : FunSupports (↑D : Set A) d) (first : ValidRuns M sem Mid Sp D c p)
    (next : ∀ B x r, D ⊆ B → supp x ⊆ B → supp r ⊆ B → (x, r) ∈ Mid B →
      ValidRuns M sem Post Sp B (d x) r) :
    ValidRuns M sem Post Sp D (Tree.bind c d) p := by
  have sup : Supports (↑D : Set A) (Tree.bind c d) := by
    simpa only [Set.union_self] using Tree.supports_bind first.sup hd
  refine ⟨sup, ?_⟩
  intro E _ K q t T o sub st tok fit B σ q' hr
  exact bind_in hw (st.env.resume hw hm he hi hs hd sub fun _ _ _ _ => trivial)
    (st.env.beside hw hm he hi hs fun _ _ _ _ => trivial) first
    (fun L x r h => next L x r (sub.trans h)) sub st tok (sup.mono sub) fit hr

end SSA.Refinement.RunBind.Proofs
