module

public import Silmaril.SSA.KrishnaswamiForwardS4.Thread.PoolLazyS4.Shared.Defs
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyS4ChainLem.lean
   Revision 12a1dcfa25edb35efda91b7370db4d45d2fa11b1. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V12a1dcfa.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.V710257e1.SC.Pool
open _root_.SSA.Vc314fd3e.SC.Pool hiding FwdAt CopyKept FwdStartOk FwdStepOk FwdMoveOk
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open _root_.SSA.V79f482db.SC.Pool hiding FwdAt FwdStepOk FwdStartOk
open scoped Pointwise ProdAlg
open _root_.SSA.Veacde6ef.SC.Pool
open _root_.SSA.SC.Pool.Script (Mv)

theorem IsTake.proof_takesPool {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
    {l : MvLbl 𝔸 W Fml X} (h : IsTake l) :
    ∃ PL PT : Finset 𝔸, TakesPool PL PT l := by
  rcases l with _ | l | ⟨t, x, p, o⟩
  · exact False.elim h
  · cases l with
    | acquire ℓ r => exact ⟨{ℓ}, ∅, Finset.mem_singleton_self ℓ⟩
    | destroy ℓ r => exact ⟨{ℓ}, ∅, Finset.mem_singleton_self ℓ⟩
    | join a pq => exact ⟨∅, {a}, Finset.mem_singleton_self a⟩
    | fork _ _ => exact False.elim h
    | stop _ _ => exact False.elim h
    | detach _ => exact False.elim h
    | newlock _ _ _ => exact False.elim h
    | release _ _ => exact False.elim h
  · exact False.elim h

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem proof_take_rec_ok (hW : NomSepAlg.W1 𝔸 W) {σ σ₁ : Cfg 𝔸 S W Fml X} {g₁ : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {x : SHist 𝔸 W Fml X} (hl : IsTake l)
    (hMv : Move sem σ x.part l σ₁ g₁) :
    (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X).lbl.made ⊆ (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X).made ∧
    ∀ s : Finset 𝔸, Supports (↑s : Set 𝔸) x →
      Supports (↑(s ∪ (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X).made ∪
        (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X).lbl.given) : Set 𝔸)
        (⟨∅, l, false, g₁⟩ : SRec 𝔸 W Fml X) := by
  obtain ⟨PL, PT, hTP⟩ := IsTake.proof_takesPool hl
  obtain ⟨hlm, hln, hlg⟩ := Move.probe_names hW hMv hTP
  refine ⟨by show l.made ⊆ ∅; rw [hlm], fun s hx => ?_⟩
  have hgs : supp (𝔸 := 𝔸) x.part ⊆ s :=
    supp_subset fun ρ hρ => by rw [← SHist.part_smul, hx ρ hρ]
  have hsub : ∀ y, y ∈ supp (𝔸 := 𝔸) x.part ∪ l.given → y ∈ s ∪ (∅ : Finset 𝔸) ∪ l.given := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hgs hy))
    · exact Finset.mem_union_right _ hy
  intro ρ hρ
  rw [SRec.smul_def]
  show (⟨(∅ : Finset 𝔸).map ρ.toEmbedding, ρ • l, false, ρ • g₁⟩ : SRec 𝔸 W Fml X) =
    ⟨∅, l, false, g₁⟩
  rw [Finset.map_empty, MvLbl.supports_iff.2 (fun y hy => hsub y (hln hy)) ρ hρ,
    supports_iff_supp.2 (fun y hy => hsub y (hlg hy)) ρ hρ]

theorem Script.Ok.proof_pre_snoc {G : Finset 𝔸} {x : SHist 𝔸 W Fml X} {r : SRec 𝔸 W Fml X}
    (hok : Script.Ok G {y | y.Pre x}) (hf : r.lbl.made ⊆ r.made)
    (hm : ∀ s : Finset 𝔸, G ⊆ s → Supports (↑s : Set 𝔸) x →
      Supports (↑(s ∪ r.made ∪ r.lbl.given) : Set 𝔸) r) :
    Script.Ok G {y | y.Pre (x.snoc r)} := by
  refine ⟨fun y r' hy => ?_, fun y r' hy s hs hy₀ => ?_⟩
  · rcases SHist.pre_snoc_cases hy with ⟨-, rfl⟩ | hy
    · exact hf
    · exact hok.fresh y r' hy
  · rcases SHist.pre_snoc_cases hy with ⟨rfl, rfl⟩ | hy
    · exact hm s hs hy₀
    · exact hok.made y r' hy s hs hy₀

end

theorem sdDark.proof_reach_sdSys {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
    {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {sem : Fml → Set (Part 𝔸 W Fml)} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
    [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {u : 𝔸}
    {v w : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (h : (sdDark M sem L u).Reach v w) : (sdSys M sem L).Reach v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ ht ih =>
    exact ih.tail (ht.elim (fun h => Or.inl h.1) fun ⟨acc, h⟩ => Or.inr ⟨acc, h⟩)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem proof_chain_script (hW : NomSepAlg.W1 𝔸 W) (u : 𝔸)
    {σ σ₂ : Cfg 𝔸 S W Fml X} {g g₂ : Part 𝔸 W Fml} {PL PT PL₂ PT₂ : Finset 𝔸}
    (hc : TakeChain sem σ g PL PT σ₂ g₂ PL₂ PT₂) :
    ∀ x : SHist 𝔸 W Fml X, x.part = g → Fits sem σ g →
    ∃ x' : SHist 𝔸 W Fml X, x.Pre x' ∧ x'.part = g₂ ∧
      (∀ G : Finset 𝔸, Script.Ok G {y | y.Pre x} → Script.Ok G {y | y.Pre x'}) ∧
      ∀ (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)), (∀ y, y.Pre x' → y ∈ H) →
        ∀ D : Finset 𝔸, ∃ D' : Finset 𝔸,
          (sdDark M sem (Env.script G H) u).Reach ((D, σ, x), PL, PT) ((D', σ₂, x'), PL₂, PT₂) := by
  induction hc with
  | nil =>
    intro x hx _
    exact ⟨x, SHist.Pre.refl x, hx, fun _ h => h, fun G H _ D => ⟨D, Relation.ReflTransGen.refl⟩⟩
  | @cons σ σ₁ σ₂ g g₁ g₂ PL PT PL₁ PT₁ PL₂ PT₂ l hl hMv hF1 hPL hPT _ ih =>
    intro x hx hF
    subst hx
    have hpr : (x.snoc ⟨∅, l, false, g₁⟩).part = g₁ := by simp [SHist.part, SHist.snoc]
    obtain ⟨x', hpre, hpart, hok, hrun⟩ := ih (x.snoc ⟨∅, l, false, g₁⟩) hpr hF1
    obtain ⟨hf, hm⟩ := proof_take_rec_ok hW hl hMv
    refine ⟨x', (SHist.pre_snoc x _).trans hpre, hpart,
      fun G hG => hok G (Script.Ok.proof_pre_snoc hG hf fun s _ hs => hm s hs), fun G H hH D => ?_⟩
    obtain ⟨z, hz⟩ := hF
    obtain ⟨D', hR⟩ := hrun G H hH (D ∪ ∅ ∪ supp z.1)
    refine ⟨D', Relation.ReflTransGen.head (Or.inr ⟨false, ⟨?_, hPL, hPT⟩⟩) hR⟩
    show EMove sem SHist.part (fun q B N l q' => Script.Mv G H q B N l false q')
      (D, σ, x) (D ∪ ∅ ∪ supp z.1, σ₁, x.snoc ⟨∅, l, false, g₁⟩)
    refine EMove.mk (z := z) (B := ∅) (N := ∅) (l := l) hz ?_ ?_ ?_
      (Finset.disjoint_empty_left _)
    · exact ⟨_, rfl, rfl, Finset.Subset.refl _, rfl, rfl, 1, fun _ _ => rfl, _,
        hH _ hpre, (one_smul _ _).symm⟩
    · show Move sem σ (SHist.part x) l σ₁ (SHist.part (x.snoc ⟨∅, l, false, g₁⟩))
      rw [hpr]
      exact hMv
    · show Fits sem σ₁ (SHist.part (x.snoc ⟨∅, l, false, g₁⟩))
      rw [hpr]
      exact hF1

end

theorem proof_dark_replay {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {L : SSA.Pool.Env 𝔸 W Fml X} {u : 𝔸}
    (hkn : ∀ q B N l acc q', L.move q B N l acc q' → B ⊆ N) {q₀ : L.Q}
    {h : SHist 𝔸 W Fml X} {w₀ : Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q} {PL PT : Finset 𝔸}
    (hg : Script.Gen L q₀ h w₀.2.2)
    {v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × L.Q) × Finset 𝔸 × Finset 𝔸}
    (hr : (sdDark M sem L u).Reach (w₀, PL, PT) v) :
    ∃ h', Script.Gen L q₀ h' v.1.2.2 ∧ h.Pre h' ∧ ∀ (G : Finset 𝔸) (H : Set (SHist 𝔸 W Fml X)),
      (∀ h₁ : SHist 𝔸 W Fml X, h₁.Pre h' → h₁ ∈ H) →
        (sdDark M sem (Env.script G H) u).Reach ((w₀.1, w₀.2.1, h), PL, PT)
          ((v.1.1, v.1.2.1, h'), v.2.1, v.2.2) := by
  induction hr with
  | refl => exact ⟨h, hg, SHist.Pre.refl h, fun _ _ _ => Relation.ReflTransGen.refl⟩
  | @tail u₁ u₂ hr₁ ht ih =>
    obtain ⟨h₁, hg₁, hp₁, ih₁⟩ := ih
    obtain ⟨w₁, PL₁, PT₁⟩ := u₁
    obtain ⟨w₂, PL₂, PT₂⟩ := u₂
    have e : SHist.part h₁ = L.part w₁.2.2 := hg₁.part
    rcases ht with ⟨⟨hs, hsL, hsT⟩, hdark⟩ | ⟨acc, hm, hmL, hmT⟩
    · have hs' : EStep M sem L.part w₁ w₂ := hs
      cases hs' with
      | @mk D₁ σ₁ σ₂ q₁ t B N z hFit hstep hd =>
        refine ⟨h₁, hg₁, hp₁, fun G H hH => (ih₁ G H hH).tail (Or.inl ⟨⟨?_, hsL, hsT⟩, hdark⟩)⟩
        show EStep M sem SHist.part (D₁, σ₁, h₁) (_, σ₂, h₁)
        refine EStep.mk (z := z) (t := t) (B := B) (N := N) ?_ ?_ hd
        · rw [e]; exact hFit
        · show Step M sem σ₁ (SHist.part h₁) t B N σ₂
          rw [e]; exact hstep
    · have hm' : EMove sem L.part (fun q B N l q' => L.move q B N l acc q') w₁ w₂ := hm
      cases hm' with
      | @mk D₁ σ₁ σ₂ q₁ q₂ B N l z hFit hmv hmove hfit hd =>
        have hg₂ := Script.Gen.snoc hg₁ hmv
        have e' : SHist.part (h₁.snoc ⟨B, l, acc, L.part q₂⟩) = L.part q₂ := hg₂.part
        refine ⟨_, hg₂, hp₁.trans (SHist.pre_snoc _ _), fun G H hH =>
          (ih₁ G H fun h₂ hh₂ => hH h₂ (hh₂.trans (SHist.pre_snoc _ _))).tail
            (Or.inr ⟨acc, ⟨?_, hmL, hmT⟩⟩)⟩
        show EMove sem SHist.part (fun q B N l q' => Script.Mv G H q B N l acc q')
          (D₁, σ₁, h₁) (_, σ₂, h₁.snoc ⟨B, l, acc, L.part q₂⟩)
        refine EMove.mk (z := z) (B := B) (N := N) (l := l) ?_ ?_ ?_ ?_ hd
        · rw [e]; exact hFit
        · exact ⟨_, rfl, rfl, hkn _ _ _ _ _ _ hmv, rfl, rfl, 1, fun _ _ => rfl, _,
            hH _ (SHist.Pre.refl _), (one_smul _ _).symm⟩
        · rw [e, e']; exact hmove
        · rw [e']; exact hfit

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem proof_stepFix_of_dark {Q : Type u} {u u' : 𝔸}
    {v v' : (Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) × Finset 𝔸 × Finset 𝔸}
    (hd : StepDark u v v') (hK : Supports (↑v.1.1 : Set 𝔸) v.1.2.1) (hu' : u' ∉ v.1.1) :
    StepFix (FinPerm.swap u u') v v' := by
  refine ⟨fun ℓ hℓ hne e he => ?_, fun a ha hne e he => ?_⟩
  · have h1 := hd.1 ℓ hℓ hne e he
    have h2 := supp_lk_part hK he
    exact smul_eq_of_fixes_supp fun b hb => FinPerm.swap_apply_of_ne_of_ne
      (fun e => h1 (e ▸ hb)) (fun e => hu' (e ▸ h2 hb))
  · have h1 := hd.2 a ha hne e he
    have h2 := supp_th_part hK he
    exact smul_eq_of_fixes_supp fun b hb => FinPerm.swap_apply_of_ne_of_ne
      (fun e => h1 (e ▸ hb)) (fun e => hu' (e ▸ h2 hb))

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem proof_dark_cut (hK : PEOkKn (X := X) M sem own) (hP : PEHyp M sem own)
    {D₀ D G : Finset 𝔸} {H : Set (SHist 𝔸 W Fml X)}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {o : Option Fml} {h : SHist 𝔸 W Fml X} {s : Finset 𝔸} {u u' : 𝔸}
    (hle : LeR M sem Sp D₀ c c' p) (hD0 : D₀ ⊆ D) (hok : Script.Ok G H)
    (hS : Start (Env.script G H) D T t p o h) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) h.part)
    (hs : Supports (↑s : Set 𝔸) c') (hps : supp (𝔸 := 𝔸) p ⊆ s) (hts : t ∈ s)
    (hos : supp (𝔸 := 𝔸) o ⊆ s) (huD : u ∈ D) (hus : u ∉ s)
    {v : (Finset 𝔸 × Cfg 𝔸 S W Fml X × SHist 𝔸 W Fml X) × Finset 𝔸 × Finset 𝔸}
    (hR : (sdDark M sem (Env.script G H) u).Reach ((D, Cfg.one T t c p o, h), ∅, ∅) v)
    (hu' : u' ∉ v.1.1) :
    (sdCut M sem (Env.script G H) (FinPerm.swap u u')).Reach
      ((D, Cfg.one T t c p o, h), ∅, ∅) v := by
  have hW := hP.w1
  have hc : Supports (↑D : Set 𝔸) c := (hle.valid.mono hD0).sup
  induction hR with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v₁ v₂ hv₁ ht ih =>
    have hmono : v₁.1.1 ⊆ v₂.1.1 := sys_reach_mono (sdSys.reach_sys (Relation.ReflTransGen.single
      (ht.elim (fun h => Or.inl h.1) fun ⟨acc, h⟩ => Or.inr ⟨acc, h⟩)))
    have hu'₁ : u' ∉ v₁.1.1 := fun h' => hu' (hmono h')
    have hcut := ih hu'₁
    have hKn : Known (Env.script G H) v₁.1.1 v₁.1.2.1 v₁.1.2.2 :=
      Known.reach hW (sdSys.reach_sys (sdCut.reach_sdSys hcut)) (hS.known hc)
    rcases ht with ⟨hs1, hdark⟩ | ⟨acc', hm1⟩
    · exact hcut.tail (Or.inl ⟨hs1, proof_stepFix_of_dark hdark hKn.pool hu'₁⟩)
    · by_cases hfix : MoveFix (FinPerm.swap u u') v₁ v₂
      · exact hcut.tail (Or.inr ⟨acc', hm1, hfix⟩)
      · exfalso
        obtain ⟨_, _, _, l', _, _, _, _, hMv1, hF1, _, hTP1, hul1⟩ :=
          cross_move hm1 hfix hKn.pool hu'₁
        obtain ⟨⟨Dw, σw, hw⟩, PLw, PTw⟩ := v₁
        exact probe_false hK hP hle hD0 hok hS hSp hfit hs hps hts hos huD hus hcut hu'₁ hMv1
          hF1 hTP1 hul1

end

end SSA.V12a1dcfa.SC.Pool
