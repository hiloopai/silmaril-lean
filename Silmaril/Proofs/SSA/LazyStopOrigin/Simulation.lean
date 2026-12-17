module

public import Silmaril.SSA.LazyStopOrigin.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBack.Defs
import Silmaril.Proofs.SSA.LazyStopOrigin.Run
import Silmaril.Proofs.SSA.LazyStopOrigin.Keys
import Silmaril.SSA.KrishnaswamiPoolSides.Thread.PoolSides.Thms

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg
universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W Fml X : Type u} {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' p p' : Part 𝔸 W Fml}

open SSA.V2a3fbcd1.SC.Pool (LzSt LzThr LzBd lzOf)
open SSA.V2a3fbcd1.SC.Pool.Env (rest lazy)
variable {Y : Type u} {E : Env 𝔸 W Fml Y}
  {G D₀ D D' B N : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {Rs : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {x y : LzSt 𝔸 S W Fml Y E.Q} {acc : Bool} {l : MvLbl 𝔸 W Fml X}
open SSA.SC.Pool (tk tk_subset_left tk_subset_supp stripTok markHeld)

namespace Proofs

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem without_eq {α : Type u} {m : FMap 𝔸 α} {P : Finset 𝔸}
    (h : Disjoint m.dom P) : m.without P = m := by
  apply FMap.ext_val
  funext i
  by_cases e : i ∈ P
  · simp [FMap.without, e, FMap.not_mem_dom_iff.mp (Finset.disjoint_right.mp h e)]
  · simp [FMap.without, e]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem strip_eq {P : Finset 𝔸} (h : Disjoint (tk p) P) : stripTok P p = p := by
  simp only [tk, Finset.disjoint_union_left] at h
  rw [stripTok, without_eq h.1.1, without_eq h.1.2, without_eq h.2]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem shown_disjoint : Disjoint (tk x.shown) x.priv := by
  simp only [LzSt.shown, tk, stripTok, markHeld, FMap.mapOn, FMap.without, Finset.disjoint_union_left]
  exact ⟨⟨Finset.sdiff_disjoint, Finset.sdiff_disjoint⟩, Finset.sdiff_disjoint⟩

variable [∀ i, Nominal 𝔸 (S.Arg i)] [∀ i, Nominal 𝔸 (S.Ret i)] [Nominal 𝔸 Y] [Nominal 𝔸 X]
  [MulAction (FinPerm 𝔸) E.Q] {M : Machine 𝔸 S W}

variable {q q' : (lazy M sem E G hid Rs F).Q}
  {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (lazy M sem E G hid Rs F).Q}

private theorem bd_no_stop (bd : LzBd x l y) (eq : l = .node (.stop a p)) : False := by
  cases bd with
  | one _ h _ _ | more _ _ h _ =>
    subst l
    exact Finset.notMem_empty _ h

private theorem add_check (hfit : FitsAt sem s.2.1 ((lazy M sem E G hid Rs F).part s.2.2) z)
    (init : (∀ a Q, ¬ NontrivialOrphan sem s.2.1.toTbl z a Q) ∨
      (TokNamed sem ∧ Supports (↑s.1 : Set 𝔸) z ∧ (lazy M sem E G hid Rs F).Named s.1 ∧
        (lzOf s.2.2).priv = ∅ ∧ (lzOf s.2.2).wait ⊆ s.1))
    (hr : (sys M sem (lazy M sem E G hid Rs F)).Reach s (D, σ, q))
    (hf : FitsAt sem σ ((lazy M sem E G hid Rs F).part q) z')
    (hm : Move sem σ ((lazy M sem E G hid Rs F).part q) l σ' ((lazy M sem E G hid Rs F).part q'))
    (per : (lazy M sem E G hid Rs F).move q B N l acc q') :
    (guarded M sem E G hid Rs F).move q B N l acc q' := by
  rcases q with x | v <;> rcases q' with y | u
  · refine ⟨per, ?_⟩
    rintro a p rfl
    rcases stop_cases hm hf with ⟨_, r, j⟩ | ⟨_, rfl | ⟨Q, ho, hp⟩⟩
    · exact strip_eq (shown_disjoint.mono_left (tk_subset_left (join_comm j)))
    · exact strip_eq (by change Disjoint (∅ ∪ ∅ ∪ ∅ : Finset 𝔸) _; simp)
    · have src := of_reach hr hfit hf ho
      rcases init with no | ⟨hF, hs, hn, hk, hw⟩
      · exact (no _ _ src).elim
      have suppQ := tok_support hs src.token
      have keys₀ : Keys s.1 s.1 (lzOf s.2.2) := by
        refine ⟨subset_rfl, ?_, hw, ?_, ?_⟩ <;> erw [hk] <;> simp
      have keys := keys₀.reach hn hr
      exact strip_eq (keys.fresh.symm.mono_left ((tk_subset_supp p).trans ((hF Q p hp).trans suppQ)))
  · obtain ⟨v, bd, mv, ok⟩ := per
    exact ⟨v, bd, ⟨mv, fun _ _ eq => (bd_no_stop bd eq).elim⟩, ok⟩
  · exact per
  · exact per

theorem permit (hF : TokNamed sem) (hfit : FitsAt sem s.2.1 ((lazy M sem E G hid Rs F).part s.2.2) z)
    (hs : Supports (↑s.1 : Set 𝔸) z) (hn : (lazy M sem E G hid Rs F).Named s.1)
    (hk : (lzOf s.2.2).priv = ∅) (hw : (lzOf s.2.2).wait ⊆ s.1)
    (hr : (sys M sem (lazy M sem E G hid Rs F)).Reach s (D, σ, q))
    (hf : FitsAt sem σ ((lazy M sem E G hid Rs F).part q) z')
    (hm : Move sem σ ((lazy M sem E G hid Rs F).part q) l σ' ((lazy M sem E G hid Rs F).part q'))
    (per : (lazy M sem E G hid Rs F).move q B N l acc q') :
    (guarded M sem E G hid Rs F).move q B N l acc q' := by
  exact add_check hfit (.inr ⟨hF, hs, hn, hk, hw⟩) hr hf hm per

theorem permission_iff :
    (guarded M sem E G hid Rs F).move q B N l acc q' ↔
      (lazy M sem E G hid Rs F).move q B N l acc q' ∧
        (∀ a p, l = .node (.stop a p) → SSA.SC.Pool.stripTok (lzOf q).priv p = p) := by
  rcases q with x | v <;> rcases q' with y | u
  · exact Iff.rfl
  · constructor
    · rintro ⟨w, bd, mv, ok⟩
      exact ⟨⟨w, bd, mv.1, ok⟩, fun _ _ eq => (bd_no_stop bd eq).elim⟩
    · rintro ⟨⟨w, bd, mv, ok⟩, _⟩
      exact ⟨w, bd, ⟨mv, fun _ _ eq => (bd_no_stop bd eq).elim⟩, ok⟩
  · refine ⟨fun per => ⟨per, ?_⟩, And.left⟩
    intro a p eq
    cases per.2.2.2.1.symm.trans eq
  · exact ⟨False.elim, And.left⟩

theorem named (h : (lazy M sem E G hid Rs F).Named D) :
    (guarded M sem E G hid Rs F).Named D := by
  refine ⟨h.part, ?_, ?_, ?_, ?_⟩
  · intro π hπ q B N l m q' per
    obtain ⟨old, check⟩ := permission_iff.mp per
    apply permission_iff.mpr
    refine ⟨h.move π hπ _ _ _ _ _ _ old, ?_⟩
    intro a p eq
    have e : l = .node (.stop (π⁻¹ a) (π⁻¹ • p)) := by
      have t := congrArg (π⁻¹ • ·) eq
      rw [inv_smul_smul] at t
      exact t
    have k := congrArg (π • ·) (check _ _ e)
    rw [SSA.SC.Pool.stripTok_smul, smul_inv_smul] at k
    cases q <;> exact k
  · intro _ _ _ _ _ _ per; exact h.known _ _ _ _ _ _ (permission_iff.mp per).1
  · intro _ _ _ _ _ _ _ gs hs per
    exact h.made _ _ _ _ _ _ _ gs hs (permission_iff.mp per).1
  · intro _ _ _ _ _ _ per; exact h.fresh _ _ _ _ _ _ (permission_iff.mp per).1

private theorem agreement (hfit : FitsAt sem s.2.1 ((lazy M sem E G hid Rs F).part s.2.2) z)
    (init : (∀ a Q, ¬ NontrivialOrphan sem s.2.1.toTbl z a Q) ∨
      (TokNamed sem ∧ Supports (↑s.1 : Set 𝔸) z ∧ (lazy M sem E G hid Rs F).Named s.1 ∧
        (lzOf s.2.2).priv = ∅ ∧ (lzOf s.2.2).wait ⊆ s.1)) :
    RunAgreement (sys M sem (lazy M sem E G hid Rs F)) (sys M sem (guarded M sem E G hid Rs F)) s := by
  let U := sys M sem (lazy M sem E G hid Rs F)
  let V : Sys (Finset 𝔸 × Cfg 𝔸 S W Fml X × (lazy M sem E G hid Rs F).Q) :=
    sys M sem (guarded M sem E G hid Rs F)
  have fwd : ∀ a, U.Reach s a → ∀ m b, U.move a m b → V.move a m b := by
    intro a r m b mv
    cases mv with
    | mk fit per hm next fresh =>
      exact EMove.mk fit (add_check hfit init r fit hm per) hm next fresh
  have rev : ∀ a m b, V.move a m b → U.move a m b := by
    intro a m b mv
    cases mv with
    | mk fit per hm next fresh => exact EMove.mk fit (permission_iff.mp per).1 hm next fresh
  have toV : U.Sim V (fun a b => a = b ∧ U.Reach s a) :=
    { step := by
        rintro a _ b ⟨rfl, r⟩ h
        exact ⟨b, h, rfl, r.trans (.step h)⟩
      move := by
        rintro a _ m b ⟨rfl, r⟩ h
        exact ⟨m, b, fwd a r m b h, id, rfl, r.trans (.move h)⟩
      bot := by rintro a _ ⟨rfl, _⟩ h; exact h }
  have toU : V.Sim U Eq :=
    { step := by rintro a _ b rfl h; exact ⟨b, h, rfl⟩
      move := by rintro a _ m b rfl h; exact ⟨m, b, rev a m b h, id, rfl⟩
      bot := by rintro a _ rfl h; exact h }
  refine ⟨fun _ _ => Iff.rfl, fun a r m b => ⟨fwd a r m b, rev a m b⟩, ?_, fun _ => Iff.rfl,
    toV.inf ⟨rfl, .refl _⟩, toU.inf rfl⟩
  intro b
  constructor
  · intro h
    obtain ⟨_, hv, rfl, _⟩ := toV.reach ⟨rfl, .refl _⟩ h
    exact hv
  · intro h
    obtain ⟨_, hu, rfl⟩ := toU.reach rfl h
    exact hu

theorem simulate (hF : TokNamed sem) (hf : FitsAt sem s.2.1 ((lazy M sem E G hid Rs F).part s.2.2) z)
    (hs : Supports (↑s.1 : Set 𝔸) z) (hn : (lazy M sem E G hid Rs F).Named s.1)
    (hk : (lzOf s.2.2).priv = ∅) (hw : (lzOf s.2.2).wait ⊆ s.1) :
    RunAgreement (sys M sem (lazy M sem E G hid Rs F)) (sys M sem (guarded M sem E G hid Rs F)) s := by
  exact agreement hf (.inr ⟨hF, hs, hn, hk, hw⟩)

theorem simulate_no_orphan (hf : FitsAt sem s.2.1 ((lazy M sem E G hid Rs F).part s.2.2) z)
    (no : ∀ a Q, ¬ NontrivialOrphan sem s.2.1.toTbl z a Q) :
    RunAgreement (sys M sem (lazy M sem E G hid Rs F)) (sys M sem (guarded M sem E G hid Rs F)) s := by
  exact agreement hf (.inl no)

private theorem wait_support (h : Supports (↑D : Set 𝔸) q) : (lzOf q).wait ⊆ D := by
  have hs : Supports (↑D : Set 𝔸) (lzOf q) := by
    intro π hπ
    have he := h π hπ
    cases q with
    | inl => exact Sum.inl.inj he
    | inr => exact congrArg Prod.fst (Sum.inr.inj he)
  exact (LzSt.supports_iff.mp hs).2.2.2.1

theorem at_start (hF : TokNamed sem) {t : 𝔸} {o : Option Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Start (lazy M sem E G hid Rs F) D T t p o q)
    (hf : Fits sem (Cfg.one T t c p o) ((lazy M sem E G hid Rs F).part q))
    (hk : (lzOf q).priv = ∅) :
    RunAgreement (sys M sem (lazy M sem E G hid Rs F)) (sys M sem (guarded M sem E G hid Rs F))
      (D, Cfg.one T t c p o, q) := by
  obtain ⟨z, fit⟩ := hf
  exact simulate hF fit (start_support hs fit) hs.env hk (wait_support hs.state)

theorem guarded_eq : guarded M sem E G hid Rs F =
    (guardedRest M sem E G hid Rs F).late sem (LzBd (S := S) (Y := Y) (Z := X)) := by
  let V := (guardedRest M sem E G hid Rs F).late sem (LzBd (S := S) (Y := Y) (Z := X))
  have parts : (lazy M sem E G hid Rs F).part = V.part := by
    funext q
    cases q <;> rfl
  exact congrArg (fun f => { V with part := f }) parts

end Proofs

end SSA.Pool.StopOrigin
