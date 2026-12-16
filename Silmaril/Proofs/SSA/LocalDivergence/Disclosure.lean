module

public import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms
public import Silmaril.SSA.PoolTraces.History.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Support

/-! Testing for the first disclosure of a reserved name. -/

public section
namespace SSA.LocalDivergence.Proofs
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}

open PoolTraces.History

variable {E : Env A W F X} {R : Finset A}

/-- Remember just the last label. Stop at the first mention of a
reserved atom, whether it is an input or an output. -/
private def watch (E : Env A W F X) (R : Finset A) : Env A W F X where
  Q := E.Q × MvLbl A W F X
  part v := E.part v.1
  move v B N l b v' := E.move v.1 B N l b v'.1 ∧ Disjoint v.2.names R ∧ v'.2 = l

private instance [MulAction (FinPerm A) E.Q] : MulAction (FinPerm A) (watch E R).Q :=
  inferInstanceAs (MulAction (FinPerm A) (E.Q × MvLbl A W F X))

private theorem namedWatch [MulAction (FinPerm A) E.Q] (hn : E.Named D)
    (hr : R ⊆ D) : (watch E R).Named D where
  part π hπ v := hn.part π hπ v.1
  move π hπ v B N l b v' h := by
    refine ⟨hn.move π hπ _ _ _ _ _ _ h.1, ?_, congrArg (π • ·) h.2.2⟩
    have hz := (MvLbl.supports_iff.mpr (show v.2.names ⊆ v.2.names from subset_rfl)).smul π
    have hh : (π • v.2).names ⊆ v.2.names.map π.toEmbedding := MvLbl.supports_iff.mp
      (hz.mono (by rintro _ ⟨i, hi, rfl⟩; exact Finset.mem_map.mpr ⟨i, hi, rfl⟩))
    apply Disjoint.mono_left hh
    rw [← FinPerm.map_eq_of_fixes (fun i hi => hπ i (hr hi))]
    exact (Finset.disjoint_map π.toEmbedding).mpr h.2.1
  known _ _ _ _ _ _ h := hn.known _ _ _ _ _ _ h.1
  fresh _ _ _ _ _ _ h := hn.fresh _ _ _ _ _ _ h.1
  made s v B N l b v' hd hv h := by
    have hq : Supports (↑s : Set A) v.1 := fun π hp => congrArg Prod.fst (hv π hp)
    obtain ⟨hz, hl⟩ := hn.made _ _ _ _ _ _ _ hd hq h.1
    exact ⟨supports_pair hz (h.2.2.symm ▸ hl), hl⟩

private abbrev St (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

private def liftLabel (R : Finset A) (s : St S E) (l : MvLbl A W F X) : St S (watch E R) :=
  (s.1, s.2.1, s.2.2, l)

omit [∀ k, Nominal A (S.Arg k)] in
private theorem watching {s v : St S E} {w : List (Event E)} (h : Along M sem E w s v)
    (hc : ∀ e ∈ w, Disjoint e.label.names R) :
    ∃ l, Disjoint l.names R ∧ (sys M sem (watch E R)).Reach
      (liftLabel R s .quiet) (liftLabel R v l) := by
  induction h with
  | refl => exact ⟨.quiet, Finset.disjoint_empty_left _, .refl _⟩
  | step _ hs ih =>
    obtain ⟨l, hl, hh⟩ := ih hc
    cases hs with
    | mk hf hs hd => exact ⟨l, hl, hh.trans (.step (.mk hf hs hd))⟩
  | move e _ hm ih =>
    obtain ⟨l, hl, hh⟩ := ih fun i hi => hc i (List.mem_append_left _ hi)
    refine ⟨e.label, hc e (List.mem_append_right _ (.head _)), ?_⟩
    cases hm with
    | mk hf he hv hf' hd =>
      exact hh.trans (.move (b := e.mark) (.mk hf ⟨he.1, hl, congrArg Event.label he.2⟩ hv hf' hd))

private structure Clean (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Env A W F X) (R : Finset A) (s : St S (watch E R)) : Prop where
  reserved : R ⊆ s.1
  good : Good M sem s.1 s.2.1 ((watch E R).part s.2.2)
  output : Disjoint s.2.2.2.given R
  pool : Disjoint s.2.2.2.names R →
    ∃ K : Finset A, Disjoint K R ∧ Supports (↑K : Set A) s.2.1

private theorem cleanReach (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    {s v : St S (watch E R)} (h : (sys M sem (watch E R)).Reach s v)
    (hc : Clean M sem E R s) : Clean M sem E R v := by
  induction h with
  | refl => exact hc
  | tail _ h ih =>
    rcases h with h | ⟨acc, h⟩
    · have hg := EStep.good h ih.good
      cases h with
      | mk hf hs hd =>
        refine ⟨(ih.reserved.trans Finset.subset_union_left).trans Finset.subset_union_left,
          hg, ih.output, fun hl => ?_⟩
        obtain ⟨K, hk, hσ⟩ := ih.pool hl
        have hb := Disjoint.mono_right Finset.subset_union_left hd
        exact ⟨_, Finset.disjoint_union_left.mpr ⟨hk, Disjoint.mono_right ih.reserved hb⟩,
          step_support hw hm hi ih.good hσ hs hb⟩
    have hg := EMove.good h ih.good
    cases h with
    | @mk D u v q q' B N l z _ he hv _ _ =>
      obtain ⟨K, hk, hσ⟩ := ih.pool he.2.1
      have hh : q'.2 = l := he.2.2
      subst l
      refine ⟨(ih.reserved.trans Finset.subset_union_left).trans Finset.subset_union_left,
        hg, Disjoint.mono_left (hv.given_subset hσ) hk, fun hl => ?_⟩
      exact ⟨_, Finset.disjoint_union_left.mpr ⟨hk, hl⟩,
        hv.supports (hσ.mono (Finset.coe_subset.mpr Finset.subset_union_left))
          Finset.subset_union_right⟩

variable [MulAction (FinPerm A) E.Q] {q : E.Q} {T : Tbl A W F} {p : Part A W F}
  {o : Option F} {u v : Tree (thrSigF A F S).R X} {K : Finset A}

theorem first_output (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (hle : ShowsFinS M sem (fun _ => ∅) D u v p) (hv : SafeRet M sem D v p)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t u p o) (E.part q))
    (hr : R ⊆ D) (hk : Disjoint K R) (hsup : Supports (↑K : Set A) (Cfg.one T t v p o))
    {w : List (Event E)} {z z' : Finset A × Cfg A S W F X × E.Q}
    (hpath : Along M sem E w (D, Cfg.one T t u p o, q) z)
    (hclean : ∀ e ∈ w, Disjoint e.label.names R) {l : MvLbl A W F X} {b : Bool}
    (last : EMove sem E.part (fun a B N L a' => E.move a B N L b a' ∧ L = l) z z') :
    Disjoint l.given R := by
  obtain ⟨prev, hprev, hwit⟩ := watching hpath hclean
  have he : (sys M sem (watch E R)).move (liftLabel R z prev) b (liftLabel R z' l) := by
    cases last with
    | mk ha he hb hc hd => exact .mk ha ⟨he.1, hprev, he.2.symm⟩ hb hc hd
  have hstart : Start (watch E R) D T t p o (q, .quiet) :=
    ⟨namedWatch hs.env hr, hs.id, hs.tbl, hs.part, hs.tok, supports_pair hs.state (fun _ _ => rfl)⟩
  obtain ⟨_, _, ht⟩ := hle.covers (watch E R) D _ t T o subset_rfl hstart
    (stopOk_empty _) hf _ ⟨_, _, hwit.trans (.move he)⟩
  exact (cleanReach hw hm hi ht ⟨hr, hv.good_one (fits_one_iff.mp hf),
    Finset.disjoint_empty_left _, fun _ => ⟨K, hk, hsup⟩⟩).output

theorem only_inputs (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (hi : M.NoInvent)
    (hle : ShowsFinS M sem (fun _ => ∅) D u v p) (hv : SafeRet M sem D v p)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t u p o) (E.part q))
    (hr : R ⊆ D) (hk : Disjoint K R) (hsup : Supports (↑K : Set A) (Cfg.one T t v p o))
    {w : List (Event E)} {z : Finset A × Cfg A S W F X × E.Q}
    (hpath : Along M sem E w (D, Cfg.one T t u p o, q) z)
    (hin : ∀ e ∈ w, Disjoint (e.label.names \ e.label.given) R) :
    ∀ e ∈ w, Disjoint e.label.names R := by
  generalize heq : (D, Cfg.one T t u p o, q) = s at hpath
  induction hpath with
  | refl => simp
  | step _ _ ih => exact ih hin heq
  | @move _ _ _ dst e path h ih =>
    cases heq
    have clean := ih (fun i hi => hin i (List.mem_append_left _ hi)) rfl
    have he := hin e (List.mem_append_right _ (.head _))
    have hout : Disjoint e.label.given R := by
      refine first_output hw hm hi hle hv hs hf hr hk hsup (z' := dst) path clean (b := e.mark) ?_
      cases h with
      | mk hf hh hm hf' hd =>
        exact .mk hf ⟨hh.1, (congrArg Event.label hh.2).symm⟩ hm hf' hd
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact clean i hi
    rw [List.mem_singleton.mp hi]
    exact Finset.disjoint_left.mpr (fun _ ha hb => Finset.disjoint_left.mp he
      (Finset.mem_sdiff.mpr ⟨ha, Finset.disjoint_right.mp hout hb⟩) hb)

variable {Y Z : Type u} [Nominal A Y] [Nominal A Z]
  {J : Finset A → Set (Y × Part A W F)} {J' : Finset A → Set (Z × Part A W F)}
  {sd : Finset A} {c : Y → Tree (thrSigF A F S).R (X ⊕ Y)}
  {c' : Z → Tree (thrSigF A F S).R (X ⊕ Z)} {τ : Y → Z}

theorem loop_disclosure (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {a : Y} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set A) (Tree.ret a : Tree (thrSigF A F S).R Y)) (hj : (a, p) ∈ J D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (hr : R ⊆ D) (hk : Disjoint K R) (hT : Supports (↑K : Set A) T) (ht : t ∈ K)
    (ho : ∀ Q, o = some Q → supp Q ⊆ K) (hp : supp p ⊆ K) (hτ : sd ∪ supp (τ a) ⊆ K)
    {w : List (Event E)} {z : Finset A × Cfg A S W F X × E.Q}
    (hpath : Along M sem E w (D, Cfg.one T t (Tree.dagger c a) p o, q) z)
    (hin : ∀ e ∈ w, Disjoint (e.label.names \ e.label.given) R) :
    ∀ e ∈ w, Disjoint e.label.names R := by
  have hc := (H.hcs'.dagger.apply (τ a)).mono (Finset.coe_subset.mpr hτ)
  have hsup : Supports (↑K : Set A) (Cfg.one T t (Tree.dagger c' (τ a)) p o) :=
    Cfg.supports_iff.mpr ⟨hT, FMap.supports_single ht (supports_pair hc (supports_iff_supp.mpr hp)),
      FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π,
      supports_tokOne ht fun Q hQ => supports_iff_supp.mpr (ho Q hQ)⟩
  have hv := Machine.SafeD.dagger H.hcs' H.hc' hsd
    (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hj)
  exact only_inputs H.hW H.hM H.hI (showsFin_unif H hle hsd ha hj) hv hs hf hr hk hsup hpath hin

end SSA.LocalDivergence.Proofs
