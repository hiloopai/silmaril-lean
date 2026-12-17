module

public import Silmaril.SSA.KrishnaswamiStageInvariant.Thread.PoolLazyS4Frame.Thms
public import Silmaril.SSA.KrishnaswamiForwardGuard.Thread.PoolLazyS4Chain.Thms

/-! Applying Neel Krishnaswami's frame and chain theorems to a subpart.
Independent Silmaril proof. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vcf4d4394.SC.Pool.Comparison

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool (PEHyp TakesPool)
open _root_.SSA.V79f482db.SC.Pool (sdDark IsTake TakeChain)
open scoped Pointwise ProdAlg

universe u

variable {𝔸 W Fml X : Type u} {S : ActSig.{u}} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- A take never supplies a free lock or a stopped thread. -/
private theorem before {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (act : TAct sem T g l T' g') (take : IsTake (X := X) (.node l)) :
    (∀ a Q p, T'.lk.val a = some (Q, .free p) → T.lk.val a = some (Q, .free p)) ∧
    (∀ a Q p, T'.th.val a = some (Q, .stopped p) → T.th.val a = some (Q, .stopped p)) := by
  cases act with
  | fork | stop | detach | newlock | release => exact take.elim
  | join b =>
    refine ⟨fun _ _ _ h => h, ?_⟩
    intro a Q p h
    change (T.th.erase b).val a = _ at h
    by_cases eq : a = b
    · rw [eq, FMap.val_erase_self] at h
      cases h
    · rwa [FMap.val_erase_of_ne _ eq] at h
  | destroy b =>
    refine ⟨?_, fun _ _ _ h => h⟩
    intro a Q p h
    change (T.lk.erase b).val a = _ at h
    by_cases eq : a = b
    · rw [eq, FMap.val_erase_self] at h
      cases h
    · rwa [FMap.val_erase_of_ne _ eq] at h
  | acquire b c =>
    refine ⟨?_, fun _ _ _ h => h⟩
    intro a Q p h
    change (T.lk.insert b (c.fml, .held)).val a = _ at h
    by_cases eq : a = b
    · rw [eq, FMap.val_insert_self] at h
      cases h
    · rwa [FMap.val_insert_of_ne _ eq] at h

private theorem survives {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {PL PT PL' PT' : Finset 𝔸} (hc : TakeChain sem σ g PL PT σ' g' PL' PT') :
    (∀ a Q p, σ'.lk.val a = some (Q, .free p) →
      σ.lk.val a = some (Q, .free p) ∧ (a ∈ PL' ↔ a ∈ PL)) ∧
    (∀ a Q p, σ'.th.val a = some (Q, .stopped p) →
      σ.th.val a = some (Q, .stopped p) ∧ (a ∈ PT' ↔ a ∈ PT)) := by
  induction hc with
  | nil => exact ⟨fun _ _ _ h => ⟨h, Iff.rfl⟩, fun _ _ _ h => ⟨h, Iff.rfl⟩⟩
  | cons ht mv fit locks threads tail ih =>
    cases mv with
    | quiet | cont => exact ht.elim
    | node act fresh =>
      rename_i label tbl
      have plain : label.plain := by cases label <;> first | exact ht.elim | trivial
      obtain ⟨hl, hr⟩ := before (act.tact_of_plain plain) ht
      constructor
      · intro a Q p h
        obtain ⟨now, side⟩ := ih.1 a Q p h
        have old := hl a Q p now
        exact ⟨old, side.trans ((locks a).trans (and_iff_left (now.trans old.symm)))⟩
      · intro a Q p h
        obtain ⟨now, side⟩ := ih.2 a Q p h
        have old := hr a Q p now
        exact ⟨old, side.trans ((threads a).trans (and_iff_left (now.trans old.symm)))⟩

theorem proof_takesPool_iff {σ σ' σ'' : Cfg 𝔸 S W Fml X} {g g' g'' : Part 𝔸 W Fml}
    {PL PT PL' PT' : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (hc : TakeChain sem σ g PL PT σ' g' PL' PT') (mv : Move sem σ' g' l σ'' g'') :
    TakesPool PL' PT' l ↔ TakesPool PL PT l := by
  obtain ⟨hl, hr⟩ := survives hc
  cases mv with
  | quiet | cont => rfl
  | node act fresh =>
    cases act with
    | fork | stop | gone => rfl
    | node _ tact =>
      cases tact with
      | acquire _ _ _ _ _ h _ _ => exact (hl _ _ _ h).2
      | destroy _ _ _ _ h _ => exact (hl _ _ _ h).2
      | join _ _ _ _ h _ => exact (hr _ _ _ h).2
      | fork | stop | detach | newlock | release => rfl

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {own : W → Finset 𝔸} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

theorem proof_framedProbe (hyp : PEHyp M sem own)
    {L : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) L.Q]
    {D₀ D D₁ s PL PT : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X}
    {p g₁ g₂ g₃ f : Part 𝔸 W Fml} {T : Tbl 𝔸 W Fml} {t v : 𝔸}
    {o : Option Fml} {q q₁ : L.Q} {σ₁ σ₂ σ₃ : Cfg 𝔸 S W Fml X} {l : MvLbl 𝔸 W Fml X}
    (order : LeR M sem Sp D₀ c c' p) (sub : D₀ ⊆ D)
    (start : Start L D T t p o q) (stop : StopOk sem Sp o)
    (fits : Fits sem (Cfg.one T t c p o) (L.part q))
    (tree : Supports (↑s : Set 𝔸) c') (part : supp (𝔸 := 𝔸) p ⊆ s) (tid : t ∈ s)
    (token : supp (𝔸 := 𝔸) o ⊆ s) (known : v ∈ D) (outside : v ∉ s)
    (run : (sdDark M sem L v).Reach ((D, Cfg.one T t c p o, q), ∅, ∅) ((D₁, σ₁, q₁), PL, PT))
    (partJoin : Join g₁ f (L.part q₁)) (chain : RawChain sem σ₁ g₁ σ₂ g₂)
    (mv : Move sem σ₂ g₂ l σ₃ g₃) (take : TakesPool PL PT l) :
    v ∉ l.given := by
  have fit₁ : Fits sem σ₁ (L.part q₁) := SSA.Veacde6ef.SC.Pool.sys_reach_fits
    (SSA.Veacde6ef.SC.Pool.sdSys.reach_sys (SSA.V12a1dcfa.SC.Pool.sdDark.reach_sdSys run)) fits
  obtain ⟨gf₂, PL₂, PT₂, join₂, hc, fit₂⟩ := RawChain.frame chain partJoin fit₁ PL PT
  have kind : IsTake l ∨ ∃ i z r o, l = .cont i z r o := by
    cases l with
    | quiet => exact take.elim
    | cont i z r o => exact .inr ⟨i, z, r, o, rfl⟩
    | node n => cases n <;> first | exact take.elim | exact .inl trivial
  obtain ⟨gf₃, _, move, fit₃⟩ := Move.take_frame kind mv join₂ fit₂
  exact SSA.V77bedd6d.SC.Pool.givenChainOk hyp L D₀ D c c' p T t o q s v D₁ σ₁ σ₂ σ₃ q₁
    gf₂ gf₃ PL PT PL₂ PT₂ l order sub start stop fits tree part tid token known outside run hc move
    fit₃ ((proof_takesPool_iff hc move).mpr take)

end SSA.Vcf4d4394.SC.Pool.Comparison
