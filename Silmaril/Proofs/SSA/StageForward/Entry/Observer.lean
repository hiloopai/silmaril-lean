module

public import Silmaril.SSA.StageForward.Entry.Singleton.Thms
public import Silmaril.SSA.StageForward.Entry.Move.Thms

/-! Guard and preserve successive observer moves at a singleton.
Independent extension of Neel Krishnaswami’s *ssa-v2*, §4.15.
See `docs/ssa/ssa-v2/comparisons/stage-entry.md`. -/

public section

universe u

namespace SSA.Pool.StageForward.Entry.Proofs

open Nom SepAlg
open SSA.V15c66f83.SC.Pool (cfg0)
open scoped ProdAlg Pointwise

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y A X : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 A]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {a : A}
  {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {p : Part 𝔸 W Fml} {tk : Option Fml}
  {E : Env 𝔸 W Fml Y} {q : E.Q}

open SSA.Ve2a996fe.SC.Pool (BkGh)
open SSA.SC.Pool (LibSt)
open SSA.Vc314fd3e.SC.Pool.Env (goOn)
open SSA.Vf590ad4c.SC.Pool (FwdAtW)

variable [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸}
  {Rs : Y ⊕ X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {F : E.Q → Prop} {τ : A → X} {own : W → Finset 𝔸}
  {Jr : Y ⊕ A → Part 𝔸 W Fml → Prop}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool.Env (liberal)
open SSA.Vf590ad4c.SC.Pool (S4Inv FwdAt)

variable {o : LibSt 𝔸 S W Fml Y E.Q} {fz : Y ⊕ X → Y}
  {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {J₀ : Set (A × Part 𝔸 W Fml)}

open SSA.V79f482db.SC.Pool (StageOk)
open SSA.Vf590ad4c.SC.Pool (FwdMoveTo)
variable {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : RestSt S E}
  {r r' : RealSt S E A} {l : LazySt S E X}
  {g : Part 𝔸 W Fml} {σ : Cfg 𝔸 S W Fml (Y ⊕ A)}

open SSA.Ve2a996fe.SC.Pool (CopyKept)
variable {B N : Finset 𝔸} {lb : MvLbl 𝔸 W Fml (Y ⊕ A)}
  {σ' : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {q' : (goOn M sem E (fun _ => False) (Tree.go c)).Q} {acc : Bool}

-- A liberal move can mention allocations consumed at this move.
-- It cannot mention the remaining free names when its inputs avoid them.
private theorem label_apart (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (named : E.Named G) {u : MvLbl 𝔸 W Fml Y} {o' : LibSt 𝔸 S W Fml Y E.Q}
    (act : (liberal M sem E (fun _ => False)).move o B N u acc o')
    (conf : ∃ U : Finset 𝔸, Supports (↑U : Set 𝔸) o.pool ∧ Supports (↑U : Set 𝔸) o.env ∧ Disjoint U o.free)
    (perm : Disjoint G o.free) (made : Disjoint B o.free) (given : Disjoint u.given o.free) :
    o'.free ⊆ o.free ∧ Disjoint u.names o'.free := by
  obtain ⟨U, hp, he, apart⟩ := conf
  rcases act with ⟨old, _⟩ | ⟨under, fr, _⟩
  · cases old with
    | @out σ σ' g g' q s A N V P _ st _ _ _ =>
      have covers := MvLbl.supports_iff.mp (st.supports hW hM hI hp).2
      have fresh : Disjoint (U ∪ A ∪ u.given) (V \ A) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨apart.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩, given.mono_right Finset.sdiff_subset⟩
      exact ⟨Finset.sdiff_subset, fresh.mono_left covers⟩
    | own => exact ⟨Finset.sdiff_subset, Finset.disjoint_empty_left _⟩
  · rw [fr]
    refine ⟨subset_rfl, ?_⟩
    obtain ⟨ρ, g, q, V, P⟩ := o
    obtain ⟨ρ', g', q', V', P'⟩ := o'
    cases under with
    | take => exact Finset.disjoint_empty_left _
    | env base _ _ _ =>
      have covers := MvLbl.supports_iff.mp (named.made (U ∪ G) _ _ _ _ _ _ Finset.subset_union_right
        (he.mono (Finset.coe_subset.mpr Finset.subset_union_left)) base).2
      exact (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨apart, perm⟩, made⟩, given⟩).mono_left covers

private theorem singleton_move
    (mv : Move sem (Cfg.one T t (c a) p tk) g lb σ' q'.2.1)
    (conf : ∃ U : Finset 𝔸, Supports (↑U : Set 𝔸) (Cfg.one T t (b (τ a)) p tk) ∧ Disjoint U o.free) :
    Disjoint lb.given o.free ∧
    (q'.2.2.free ⊆ o.free → Disjoint lb.names q'.2.2.free →
      σ' = Cfg.one σ'.toTbl t (c a) p tk ∧
      ∃ U : Finset 𝔸, Supports (↑U : Set 𝔸) (Cfg.one σ'.toTbl t (b (τ a)) p tk) ∧ Disjoint U q'.2.2.free) := by
  obtain ⟨U, sup, apart⟩ := conf
  obtain ⟨ρ, g', o'⟩ := q'
  cases mv with
  | quiet =>
    exact ⟨Finset.disjoint_empty_left _, fun sub _ => ⟨rfl, U, sup, apart.mono_right sub⟩⟩
  | cont out _ _ => cases out
  | @node _ lbl _ act _ =>
    have tbl := Cfg.supports_tbl sup
    refine ⟨apart.mono_left (act.given_subset tbl), fun sub names => ?_⟩
    have widen := sup.mono (Finset.coe_subset.mpr (show U ⊆ U ∪ lbl.names from Finset.subset_union_left))
    have larger := Cfg.supports_tbl widen
    have full := Cfg.supports_withTbl widen (act.supports_tbl larger Finset.subset_union_right)
    exact ⟨rfl, _, full,
      Finset.disjoint_union_left.mpr ⟨apart.mono_right sub, names⟩⟩

/-- The three move side conditions at a confined singleton.
No thread of the empty rest can step and no result is pending. -/
theorem guards (ok : StageOk M sem J sd G c b τ D σ g o)
    (src : FwdAtW M sem E own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c)
      θ pre gh x (D, σ, (cfg0 S Y, g, o)) l)
    (mv : Move sem σ g lb σ' q'.2.1) :
    CopyKept θ pre x σ σ' ∧ Disjoint (θ • lb).given x.env.free ∧
      ¬ RsThr M sem (liberal M sem E (fun _ => False)) (Tree.go c) (cfg0 S Y, g, o) B N lb q' := by
  obtain ⟨T, t, a, p, tk, rfl, _, _, _, _, conf⟩ := ok.one
  refine ⟨copy src rfl, ?_, ?_⟩
  · rw [MvLbl.given_smul, src.env]
    exact (Finset.disjoint_map θ.toEmbedding).mpr (singleton_move (q' := q') mv conf).1
  · intro hr
    cases hr with
    | thr _ hb => cases hb with | mk step _ => cases step <;> contradiction
    | resume _ _ _ => cases mv.cont_out

/-- Until a round-pool step is taken, every real observer move has
a strong response and leaves another singleton satisfying StageOk. -/
theorem observer (ok : StageOk M sem (Machine.namesPost J₀) sd G c b τ D σ g o)
    (H : FwdHyp M sem E fz own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c) Jr)
    (src : FwdAt M sem E own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c)
      θ pre gh x (D, σ, (cfg0 S Y, g, o)) l)
    (edge : (sys M sem (goOn M sem E (fun _ => False) (Tree.go c))).move
      (D, σ, (cfg0 S Y, g, o)) acc r') :
    r'.2.2.1 = cfg0 S Y ∧ r'.2.2.2.1 = (liberal M sem E (fun _ => False)).part r'.2.2.2.2 ∧
    StageOk M sem (Machine.namesPost J₀) sd G c b τ r'.1 r'.2.1 r'.2.2.2.1 r'.2.2.2.2 ∧
    FwdMoveTo M sem E own G Rs (fun _ => False) (Sum.map id τ) (Tree.go c) θ D acc r' l := by
  obtain ⟨T, t, a, p, tk, rfl, mem, sup, idD, stop, conf⟩ := ok.one
  cases edge with
  | @mk _ _ dst _ q' B N lbl w fits obs mv fit fresh =>
  have dsub : D ⊆ D ∪ N ∪ supp (𝔸 := 𝔸) w.1 :=
    Finset.subset_union_left.trans Finset.subset_union_left
  obtain ⟨_, ren, no⟩ := guards (B := B) (N := N) (q' := q') ok src.toFwdAtW mv
  obtain ⟨given, keep⟩ := singleton_move (q' := q') mv conf
  have old := src.libFree
  have perm := src.gFree
  have eq : x.env = θ • o := src.env
  rw [eq] at old perm
  obtain ⟨U, hp, he, hd⟩ := old
  let V := U.map θ⁻¹.toEmbedding
  have map : (θ⁻¹.toPerm '' (↑U : Set 𝔸)) ⊆ ↑V := by
    rintro _ ⟨i, hi, rfl⟩; exact Finset.mem_map_of_mem _ hi
  have pool : Supports (↑V : Set 𝔸) o.pool := by
    change Supports (↑U : Set 𝔸) (θ • o.pool) at hp
    simpa only [inv_smul_smul] using (hp.smul θ⁻¹).mono map
  have env : Supports (↑V : Set 𝔸) o.env := by
    change Supports (↑U : Set 𝔸) (θ • o.env) at he
    simpa only [inv_smul_smul] using (he.smul θ⁻¹).mono map
  have dis : Disjoint V o.free := by
    refine Finset.disjoint_left.mpr fun i hi hf => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    apply Finset.disjoint_left.mp hd hj
    exact Finset.mem_map.mpr ⟨θ⁻¹ j, hf, θ.toPerm.apply_symm_apply j⟩
  have pg : Disjoint G o.free := Finset.disjoint_left.mpr fun i hi hf =>
    Finset.disjoint_left.mp perm hi (Finset.mem_map.mpr ⟨i, hf, src.fixG i hi⟩)
  have ho : Supports (↑D : Set 𝔸) o :=
    fun π hπ => congrArg (fun s => s.2.2) (src.knownR.state π hπ)
  have made := (fresh.mono_right Finset.subset_union_left).mono_right (LibSt.supports_iff.mp ho).2.2.2.1
  have edge' := obs
  rcases obs with ⟨hr, _⟩ | ⟨lb, cmp, side⟩
  · exact (no hr).elim
  obtain ⟨ρ', g', o'⟩ := q'
  cases side with
  | take _ out _ _ _ => cases out
  | env act _ _ prod =>
    obtain ⟨gv, nm⟩ := cmp.names_noRes
    obtain ⟨sub, sep⟩ := label_apart H.back.w1 H.back.pers H.back.noInv H.back.named act ⟨V, pool, env, dis⟩ pg made (gv ▸ given)
    obtain ⟨same, conf'⟩ := keep sub (nm.symm ▸ sep)
    refine ⟨rfl, SSA.V15c66f83.SC.Pool.bigJoin_cfg0_eq prod,
      ⟨ok.sdG, ok.gD.trans dsub, ⟨dst.toTbl, t, a, p, tk, same, ?_, sup.mono (Finset.coe_subset.mpr dsub),
        dsub idD, stop, conf'⟩, fit⟩, ?_⟩
    · exact ⟨mem.1, mem.2.trans dsub⟩
    · exact move H src rfl fits edge' mv fit fresh (fun _ _ _ => ren)
        (fun _ hr => (no hr).elim) (fun _ _ _ bad => nomatch bad) (fun ne => (ne rfl).elim)

/-- Every related endpoint of an observer move at a singleton satisfies S4.
In particular preservation does not assume a canonical response. -/
theorem preserved (h : UnifHypR M sem (Machine.namesPost J₀) J' sd c b τ)
    (hJ : Supports (↑G : Set 𝔸) J₀)
    (ok : StageOk M sem (Machine.namesPost J₀) sd G c b τ D σ g o)
    (H : FwdHyp M sem E fz own G (StageLink.Rs G (Machine.namesPost J₀) c τ)
      (fun _ => False) (Sum.map id τ) (Tree.go c) (StageLink.Jr G (Machine.namesPost J₀)))
    (src : FwdAt M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ)
      (fun _ => False) (Sum.map id τ) (Tree.go c) θ pre gh x (D, σ, (cfg0 S Y, g, o)) l)
    (edge : (sys M sem (goOn M sem E (fun _ => False) (Tree.go c))).move
      (D, σ, (cfg0 S Y, g, o)) acc r')
    {θ' : FinPerm 𝔸} {bs : List (𝔸 × 𝔸)} {gh' : BkGh 𝔸} {x' : RestSt S E} {l' : LazySt S E X}
    (dst : FwdAtW M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ)
      (fun _ => False) (Sum.map id τ) (Tree.go c) θ' bs gh' x' r' l') :
    S4Inv M sem E own G (StageLink.Rs G (Machine.namesPost J₀) c τ) (fun _ => False)
      (StageLink.Jr G (Machine.namesPost J₀)) (Machine.namesPost J₀) c b τ sd θ' bs x' r' l' := by
  obtain ⟨idle, part, ok', _⟩ := observer ok H src edge
  obtain ⟨D', ρ, rest, g', o'⟩ := r'
  change rest = cfg0 S Y at idle
  subst rest
  exact stage h hJ H.back.named ok' part dst.knownR dst (.inl rfl)

end SSA.Pool.StageForward.Entry.Proofs
