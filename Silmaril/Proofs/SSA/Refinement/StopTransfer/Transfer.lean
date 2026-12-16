module

public import Silmaril.SSA.Refinement.StopTransfer.Defs
public import Silmaril.SSA.Refinement.NoFault.Posts.Thms
import Silmaril.Proofs.SSA.Refinement.StopTransfer.Replay
import Silmaril.Proofs.SSA.Refinement.StopTransfer.Origin

/-! Transport principal deposits using the coverage clause of
Neel Krishnaswami's finite order (*ssa-v2*, invariant-safety §§1, 4, 5). -/

public section

namespace SSA.Refinement.StopTransfer.Proofs

universe u

open Nom Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {s : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p r : Part A W F}

variable {E : Pool.Env A W F X} {D K : Finset A} {q q' : E.Q} {T : Tbl A W F}
  {t : A} {φ : F} {o : Option F} {σ τ : Cfg A S W F X} {x y : RunValidity.State S E}

omit [Nominal A X] [∀ k, Nominal A (S.Ret k)] in
private theorem singleton (a : A) :
    relay t a φ (Cfg.one T t c p (some φ)) = Cfg.one (T.thIns a (φ, .running)) a c p (some φ) := by
  have one {Y : Type u} (y : Y) : rekey (Equiv.swap t a) (FMap.single t y) = FMap.single a y :=
    FMap.ext_val (funext fun j => by simp [rekey, FMap.val_single, Equiv.swap_apply_eq_iff])
  simp only [relay, Cfg.one, tokOne, one]

theorem match_stop [MulAction (FinPerm A) E.Q]
    (covers : ∀ (H : Pool.Env A W F X) [MulAction (FinPerm A) H.Q] B b i U o',
      s ⊆ B → Start H B U i p o' b → StopOk sem Sp o' → Fits sem (Cfg.one U i c p o') (H.part b) →
        ∀ b', Covers M sem H B (Cfg.one U i c p o') b b' → Covers M sem H B (Cfg.one U i d p o') b b')
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) x)
    (st : RunValidity.StopStep M sem E t r x y) (avoid : Finset A) :
    ∃ (a : A) (φ : F) (H : Pool.Env A W F X) (act : MulAction (FinPerm A) H.Q) (b : H.Q),
      letI := act
      let U := T.thIns a (φ, .running)
      a ∉ D ∪ avoid ∧ o = some φ ∧ Start H (insert a D) U a p o b ∧
        Fits sem (Cfg.one U a d p o) (H.part b) ∧
        ∃ x' y', (sys M sem H).Reach (insert a D, Cfg.one U a d p o, b) x' ∧
          RunValidity.StopStep M sem H a r x' y' := by
  obtain ⟨K, σ, q'⟩ := x
  obtain ⟨_, _, _⟩ := y
  obtain ⟨_, φ, tok, hm, _⟩ := st.deposit
  cases st with
  | mk node fit _ _ =>
    have live := FMap.mem_dom_of_eq_some node
    have old := (NoFault.live_token hk.id hr live).symm.trans tok
    have eq := (tokOne_val_self t o).symm.trans old
    subst o
    obtain ⟨z, hfit⟩ := hf
    have ht := FMap.mem_dom_of_eq_some (FMap.val_single_self t (c, p))
    obtain ⟨a, fresh, init, run, g, L, τ, last⟩ := ((D ∪ avoid).eventually_cofinite_notMem.and
      ((relay_fit hfit ht old).and ((replay hr hk.id old live).and
        (finish (M := M) fit node tok hm K)))).exists
    let H := probe E t a φ
    let U := T.thIns a (φ, .running)
    have begin := start hk a
    have fits : Fits sem (Cfg.one U a c p (some φ)) (H.part (.inl q)) := by
      rw [← singleton a]
      exact ⟨_, init.1⟩
    have seen : Covers M sem H (insert a D) (Cfg.one U a c p (some φ)) (.inl q) (.inr (r, g)) := by
      rw [← singleton a]
      exact ⟨L, τ, run.trans last⟩
    obtain ⟨_, _, other⟩ := covers H (insert a D) (.inl q) a U _ (hd.trans (Finset.subset_insert ..))
      begin ho fits _ seen
    exact ⟨a, φ, H, inferInstance, .inl q, fresh, rfl, begin, fits_one_iff.mp fits,
      origin (FMap.val_insert_self ..) other (.inr ⟨g, rfl⟩)⟩

theorem deposits_mono (h : ShowsFinS M sem Sp s c d p) :
    deposits M sem Sp s c p ⊆ deposits M sem Sp s d p := by
  rintro r ⟨E, act, D, q, t, T, o, hd, hk, ho, hf, x, y, hr, st⟩
  let _ := act
  obtain ⟨a, φ, H, action, b, _, _, k, f, fired⟩ := match_stop h.covers hd hk ho hf hr st ∅
  exact ⟨H, action, insert a D, b, a, _, o, hd.trans (Finset.subset_insert ..), k, ho, f, fired⟩

omit [Nominal A X] in
private theorem fits (hr : (sys M sem E).Reach x y) (hf : Fits sem x.2.1 (E.part x.2.2)) :
    Fits sem y.2.1 (E.part y.2.2) := by
  cases hr with
  | refl => exact hf
  | tail _ tr =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with | mk h st _ => exact st.fits ⟨_, h⟩
    · cases mv with | mk _ _ _ h _ => exact h

variable [∀ k, Nominal A (S.Arg k)]

private theorem of_live [MulAction (FinPerm A) E.Q] (hc : NoFault.Domain M sem Sp s c p)
    (hd : s ⊆ D) (hk : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (hr : (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q')) {κ}
    (hn : σ.pool.val t = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, r)) :
    r ∈ deposits M sem Sp s c p := by
  have no := hc.free E D q t T o hd hk ho hf _ hr
  obtain ⟨y, st⟩ := RunValidity.can_stop (fits hr hf) no hn
  exact ⟨E, inferInstance, D, q, t, T, o, hd, hk, ho, hf, _, y, hr, st⟩

omit [∀ k, Nominal A (S.Arg k)] in
private theorem eventual (h : NoFault.Stops M sem Sp s c p) (hr : r ∈ deposits M sem Sp s c p) :
    ∃ L, ∀ Z, L ⊆ Z → r ∈ Sp Z := by
  obtain ⟨E, act, D, q, t, T, o, hd, hk, ho, hf, x, y, run, st⟩ := hr
  let _ := act
  cases st with
  | mk node _ _ _ => exact ⟨_, h E D q t T o hd hk ho hf _ _ _ run _ r node⟩

theorem fixed_iff {Q : Set (Part A W F)} (hc : NoFault.Domain M sem (fun _ => Q) s c p) :
    NoFault.Stops M sem (fun _ => Q) s c p ↔ deposits M sem (fun _ => Q) s c p ⊆ Q := by
  constructor
  · intro h r hr
    obtain ⟨L, good⟩ := eventual h hr
    exact good L (Finset.Subset.refl _)
  · intro h E _ D q t T o hd hk ho hf K σ q' hr κ r hn _ _
    exact h (of_live hc hd hk ho hf hr hn)

theorem stops_iff (hw : NomSepAlg.W1 A W) (hi : Reflects s Sp) (hc : NoFault.Domain M sem Sp s c p) :
    NoFault.Stops M sem Sp s c p ↔ ∀ r ∈ deposits M sem Sp s c p, ∃ L, ∀ Z, L ⊆ Z → r ∈ Sp Z := by
  refine ⟨fun h _ hr => eventual h hr, ?_⟩
  intro h E _ D q t T o hd hk ho hf K σ q' hr κ r hn K' more
  have known := Known.reach hw hr (hk.known (hc.supports.mono hd))
  have names := (Cfg.supports_thr known.pool hn).2.2
  have incl := (Finset.union_subset (hd.trans (reach_names hr)) names).trans more
  obtain ⟨L, good⟩ := h r (of_live hc hd hk ho hf hr hn)
  exact hi r K' L incl good

end SSA.Refinement.StopTransfer.Proofs
