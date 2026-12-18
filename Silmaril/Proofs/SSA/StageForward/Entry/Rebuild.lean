module

public import Silmaril.SSA.StageForward.Defs
public import Silmaril.SSA.KrishnaswamiSplitTransitions.Thread.PoolLazyS4Inv.Defs
public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.SSA.StageLink.Entry.Thms
import Silmaril.SSA.StageLink.Forward.Thms
import Silmaril.SSA.StageValid.Entry.Thms
import Silmaril.Proofs.SSA.StageForward.Entry.Opaque

/-! Build one coloured round and all clauses of split S4.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-entry.md`. -/

public section

universe u

namespace SSA.Pool.StageForward.Entry.Proofs

open Nom SepAlg
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.Ve2a996fe.SC.Pool (LzSt)
open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Ve2a996fe.SC.Pool.Env (lazyOf)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τ : A → X} {own : W → Finset 𝔸}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (PreStart)
open SSA.SC.Pool.Env (liberal)
open SSA.Vf590ad4c.SC.Pool (S4Inv)

variable {o : LibSt 𝔸 S W Fml Y E.Q} {fz : Y ⊕ X → Y}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}

open SSA.Ve2a996fe.SC.Pool (supports_lzOf)
open SSA.Vf590ad4c.SC.Pool (OLOk)
open SSA.SC.Pool (Rd RoundAt Rounds Colours)
open SSA.Vcf4d4394.SC.Pool (OLRd)
open SSA.V79f482db.SC.Pool.Env (roundEnv)
open SSA.V96c4f21a.SC.Pool (NotGiven)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
private theorem split_empty (v : Cfg 𝔸 S W Fml Y) : Split v v (cfg0 S Y) := by
  refine ⟨rfl, rfl, Mix.empty_right _, Mix.empty_right _, ?_, fun _ _ => rfl,
    Mix.empty_right _, join_emp _⟩
  intro i hi
  change i ∈ (∅ : Finset 𝔸) ∪ ∅ at hi
  rw [Finset.union_empty] at hi
  exact (Finset.notMem_empty i hi).elim

theorem rebuild (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀) (named : E.Named G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D)
    (gd : G ⊆ D) (conf : ∃ U : Finset 𝔸, Supports (↑U : Set 𝔸) (Cfg.one T t (b (τ a)) p tk) ∧
      Disjoint U o.free)
    {r' : RealSt S E A} {l' : LazySt S E X} {x' : RestSt S E}
    {θ : FinPerm 𝔸} {bs : List (𝔸 × 𝔸)}
    (idle : x'.pool = cfg0 S Y) (hidden : ∀ i, θ i ∈ x'.env.free → i ∈ o.free) :
    let J := Machine.namesPost J₀
    let R := StageLink.Rs G J c τ
    let g := (liberal M sem E (fun _ => False)).part o
    let x := LzSt.start S Y g o D
    let orig := Cfg.one T t (c a) p tk
    let r : RealSt S E A := (D, orig, (x.pool, g, o))
    Start (goOn M sem E (fun _ => False) (Tree.go c)) D T t p tk (x.pool, g, o) →
    Fits sem orig g →
    (r' = r ∨ (r'.2.1.out ≠ FMap.empty ∧ (sys M sem (goOn M sem E (fun _ => False) (Tree.go c))).step r r')) →
    r'.2.1.toTbl = T →
    S4Inv M sem E own G R (fun _ => False) (StageLink.Jr G J) J c b τ sd θ bs x' r' l' := by
  intro J R g x orig r source fit next table
  let read := Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p tk
  let H := liberal M sem E (fun _ => False)
  let Aobs := roundEnv M sem E (fun _ => False)
  let rest : Aobs.Q := (x.pool, g, o)
  let old := LibSt.start S Y g rest
  let y := LzSt.start S Y g old D
  let Jr := StageLink.Jr (Y := Y) G J
  let σ := Cfg.one T t (Tree.dagger c a) p tk
  let u : Full S H := (D, σ, o)
  let e : Rd 𝔸 S W Fml Y A H.Q := (⟨D, T, a, p, tk, rest⟩, (D, orig, rest))
  let O : OLRd M sem E G (fun _ => False) c τ Jr :=
    ⟨1, [], ⟨∅⟩, y, (D, orig, (y.pool, g, old)), (D, read, .inl y), ∅, ∅, D⟩
  have sub := sdG.trans gd
  have nH : H.Named G := SSA.SC.Pool.Env.Named.liberal h.hW h.hM h.hE h.hI h.hsem named (fun _ _ _ h => h)
  have nA : Aobs.Named G := SSA.Vc314fd3e.SC.Pool.Env.Named.tight
    (Env.Named.beside h.hW h.hM h.hE h.hI h.hsem nH (fun _ _ _ h => h))
  have hi : Supports (↑D : Set 𝔸) x.pool := fun π hp => congrArg Prod.fst (source.state π hp)
  have hg : Supports (↑D : Set 𝔸) g := fun π hp => congrArg (fun w => w.2.1) (source.state π hp)
  have ho : Supports (↑D : Set 𝔸) o := fun π hp => congrArg (fun w => w.2.2) (source.state π hp)
  have hx : Supports (↑D : Set 𝔸) x := LzSt.supports_iff.mpr
    ⟨hi, hg, ho, Finset.empty_subset _, Finset.empty_subset _, fun _ hn => (List.not_mem_nil hn).elim,
      subset_rfl, fun π _ => NomSepAlg.smul_emp π⟩
  have nL := StageLink.named_lazyOf (F := fun _ => False) h sdG hJ named (fun _ _ _ h => h)
  have st : Start (lazyOf M sem E G R (fun _ => False)) D T t p tk (.inl x) :=
    ⟨nL.mono gd, source.id, source.tbl, source.part, source.tok, fun π hp => congrArg Sum.inl (hx π hp)⟩
  have stack : Start Aobs D T t p tk rest :=
    ⟨nA.mono gd, st.id, st.tbl, st.part, st.tok,
      fun π hπ => Prod.ext (hi π hπ) (Prod.ext (hg π hπ) (ho π hπ))⟩
  have sl : Start H D T t p tk o := ⟨nH.mono gd, st.id, st.tbl, st.part, st.tok, ho⟩
  have sr : Start (H.resume M sem (Tree.go c) fun _ => False) D T t p tk rest :=
    ⟨Env.Named.resume h.hW h.hM h.hE h.hI h.hsem h.hcs.resume sub sl.env (fun _ _ _ h => h),
      st.id, st.tbl, st.part, st.tok, stack.state⟩
  have val := StageValid.entries h sub ha mem (named.mono gd) (fun _ _ _ h => h) st fit
  have body : Supports (↑D : Set 𝔸) (c a) := fun π hπ =>
    (h.hcs π (fun i hi => hπ i (sub hi)) _).trans (congrArg c (ha π hπ))
  have loop : Supports (↑D : Set 𝔸) (Tree.dagger c a) := fun π hπ =>
    (h.hcs.dagger π (fun i hi => hπ i (sub hi)) _).trans (congrArg (Tree.dagger c) (ha π hπ))
  have reading : RoundAt M sem H c (fun _ => False) (fun K => sumPost Set.univ (J K))
      (fun _ => ∅) t e.1 u e.2 := by
    refine ⟨sr, body, fit, .refl _, val.real, σ, prel_singleD16 T t p tk (Tree.dagger_fix c a),
      ?_, subset_rfl, fun _ _ => Finset.subset_union_left, val.loop.sound, Cfg.one_idsD16 T st.id _ _ _⟩
    exact .mk (split_empty σ) (bigJoin_cfg0 _) val.loop.sound.here.fits subset_rfl (Finset.empty_subset _)
  have all : Rounds M sem H c (fun _ => False) (fun K => sumPost Set.univ (J K))
      (fun _ => ∅) t tk G u [e] := by
    refine ⟨gd, sl.known loop, val.loop.sound, st.id, fun _ => tokOne_val_self _ _, ?_⟩
    intro item hx
    obtain rfl := List.mem_singleton.mp hx
    exact reading
  have colours : Colours t u [e] := by
    refine ⟨fun _ h => (List.not_mem_nil h).elim, List.pairwise_singleton _ _, fun i hi => ?_⟩
    exact .inl ⟨e, List.mem_singleton.mpr rfl, hi⟩
  have aux : OLOk M sem own G (fun _ => False) c τ Jr t e O := by
    refine ⟨?_, clean h sdG hJ nA gd ha mem stack fit, .refl _, rfl, fun _ _ => rfl, subset_rfl⟩
    exact ⟨cfg0 S Y, cfg0 S Y, g, split_empty _, bigJoin_cfg0 _, subset_rfl, rfl, rfl⟩
  obtain ⟨U, publicSup, dis⟩ := conf
  obtain ⟨idU, bodyU, partU⟩ := Cfg.supports_thr publicSup (FMap.val_single_self _ _)
  have tokenU : supp (𝔸 := 𝔸) tk ⊆ U := by
    cases tk with
    | none => rw [supp_none]; exact Finset.empty_subset _
    | some f =>
      rw [supp_some]
      exact (Cfg.supports_tok publicSup (tokOne_val_self t (some f))).2
  have noted (i : 𝔸) (free : i ∈ o.free) : NotGiven M sem G (fun _ => False) c b τ Jr t e O i :=
    ⟨U, bodyU, partU, idU, tokenU, Finset.disjoint_right.mp dis free,
      (LibSt.supports_iff.mp ho).2.2.2.1 free, .refl _⟩
  obtain ⟨lk, th⟩ := Tbl.supports_iff.mp (Cfg.supports_iff.mp publicSup).1
  refine ⟨t, tk, u, [(e, O)], sdG, all, colours, ⟨(e, O), rfl, next.imp_right (fun w => ⟨rfl, w⟩)⟩, ?_, ?_,
    List.pairwise_singleton _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by rw [idle]; exact Finset.empty_subset _), ?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact aux
  · intro L₁ L₂ pair eq i
    cases L₁ with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq.symm
      exact ⟨fun h => (Finset.notMem_empty i h).elim, fun ⟨_, h, _⟩ => (List.not_mem_nil h).elim⟩
    | cons a l =>
      have eq := (List.cons.inj eq.symm).2
      have hn : pair ∈ l.append (pair :: L₂) := List.mem_append_right l (List.mem_cons_self ..)
      rw [eq] at hn
      exact (List.not_mem_nil hn).elim
  · intro i hi; exact (List.not_mem_nil hi).elim
  · intro i hi n hn
    obtain rfl := List.mem_singleton.mp hi
    exact noted n (hidden n hn)
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    intro _ _ _ _ _ ℓ hℓ
    exact (Finset.notMem_empty ℓ (Finset.mem_sdiff.mp hℓ).1).elim
  · intro _ _ _ _ _ ℓ hℓ
    rw [idle] at hℓ
    exact (Finset.notMem_empty ℓ (Finset.mem_sdiff.mp hℓ).1).elim
  · intro ℓ n entry he hv hn
    rw [table] at he
    have hentry : Supports (↑U : Set 𝔸) entry := FMap.supports_val lk he
    have part : Supports (↑U : Set 𝔸) entry.2.part := by
      intro π hπ
      have hh := congrArg (fun e => e.2.part) (hentry π hπ)
      obtain ⟨φ, slot⟩ := entry
      cases slot <;> first | exact hh | exact NomSepAlg.smul_emp π
    exact (Finset.disjoint_left.mp dis (supports_iff_supp.mp part hv) (hidden n hn)).elim
  · intro a n entry he hv hn
    rw [table] at he
    have hentry : Supports (↑U : Set 𝔸) entry := FMap.supports_val th he
    have part : Supports (↑U : Set 𝔸) entry.2.part := by
      intro π hπ
      have hh := congrArg (fun e => e.2.part) (hentry π hπ)
      obtain ⟨φ, slot⟩ := entry
      cases slot <;> first | exact hh | exact NomSepAlg.smul_emp π
    exact (Finset.disjoint_left.mp dis (supports_iff_supp.mp part hv) (hidden n hn)).elim
  · intro L₁ L₂ item eq ℓ hℓ
    have hi : item ∈ [(e, O)] := eq.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)
    obtain rfl := List.mem_singleton.mp hi
    exact (Finset.notMem_empty ℓ (Finset.mem_sdiff.mp hℓ).1).elim
  · intro ℓ hℓ
    rw [idle] at hℓ
    exact (Finset.notMem_empty ℓ (Finset.mem_sdiff.mp hℓ).1).elim
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    exact Finset.empty_subset _

/-- Split S4 initialization at the actual public boundary. No S3 or
S4 premise, body comparison, tightness or marked run is required. -/
theorem initial (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (sdG : sd ⊆ G) (hJ : Supports (↑G : Set 𝔸) J₀) (named : E.Named G)
    (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ Machine.namesPost J₀ D) :
    let J := Machine.namesPost J₀
    let R := StageLink.Rs G J c τ
    let g := (liberal M sem E (fun _ => False)).part o
    let x := LzSt.start S Y g o D
    let orig := Cfg.one T t (c a) p tk
    let read := Cfg.one T t (Tree.bind (c a) (Tree.rmap τ)) p tk
    PreStart M sem E G R (fun _ => False) D (Cfg.one T t (b (τ a)) p tk) g o D → Fits sem orig g →
    S4Inv M sem E own G R (fun _ => False) (StageLink.Jr G J) J c b τ sd 1 [] x
      (D, orig, (x.pool, g, o)) (D, read, .inl x) := by
  intro J R g x orig read pre fit
  have st := pre.known.start
  obtain ⟨hi, hg, ho, _⟩ := LzSt.supports_iff.mp (supports_lzOf st.state)
  have gd := pre.seen.2.1
  have nH := SSA.SC.Pool.Env.Named.liberal (F := fun _ => False)
    h.hW h.hM h.hE h.hI h.hsem (named.mono gd) (fun _ _ _ h => h)
  have source : Start (goOn M sem E (fun _ => False) (Tree.go c)) D T t p tk (x.pool, g, o) :=
    ⟨Env.Named.resume h.hW h.hM h.hE h.hI h.hsem h.hcs.resume (sdG.trans gd) nH (fun _ _ _ h => h),
      st.id, st.tbl, st.part, st.tok, fun π hp => Prod.ext (hi π hp) (Prod.ext (hg π hp) (ho π hp))⟩
  exact rebuild h sdG hJ named ha mem gd pre.conf rfl (fun _ hi => hi) source fit (.inl rfl) rfl

end SSA.Pool.StageForward.Entry.Proofs
