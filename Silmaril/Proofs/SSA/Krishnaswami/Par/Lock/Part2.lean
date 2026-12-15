module

public import Silmaril.SSA.Krishnaswami.Par.Lock.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Lock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {ι : Type u}

variable {M}

variable [DecidableEq ι]

section Family

omit [DecidableEq ι] in
theorem Locks.proof_ofFamily_closed {acq rel : ι → S.Act} {okA : ∀ i, S.R (acq i) → Prop}
    {okR : ∀ i, S.R (rel i) → Prop} {R : ι → Set W} {hi : Function.Injective acq}
    {hr : Function.Injective rel} {hne : ∀ i j, acq i ≠ rel j}
    {hacq : ∀ i b, okA i b → ∀ h r h', r ∈ R i → Join h r h' →
      ∃ O, M.step (acq i) h = some O ∧ Res.mk ∅ (b, h') ∈ O}
    {hrel : ∀ i h, M.step (rel i) h ≠ none → ∃ r h'', r ∈ R i ∧ Join h'' r h ∧
      ∀ b, okR i b → ∃ O, M.step (rel i) h = some O ∧ Res.mk ∅ (b, h'') ∈ O}
    (facq : ∀ (π : FinPerm 𝔸) i, π • acq i = acq i) (frel : ∀ (π : FinPerm 𝔸) i, π • rel i = rel i)
    (fokA : ∀ (π : FinPerm 𝔸) i (b : S.R (acq i)), okA i b → okA i (π • b))
    (fokR : ∀ (π : FinPerm 𝔸) i (b : S.R (rel i)), okR i b → okR i (π • b))
    (fR : ∀ (π : FinPerm 𝔸) i r, r ∈ R i → π • r ∈ R i) :
    (Locks.ofFamily M acq rel okA okR R hi hr hne hacq hrel).Closed := by
  have kA : ∀ (π : FinPerm 𝔸) (a : S.Act) i, π • a = acq i ↔ a = acq i := fun π a i =>
    ⟨fun e => by rw [← inv_smul_smul π a, e, facq], fun e => by rw [e, facq]⟩
  have kR : ∀ (π : FinPerm 𝔸) (a : S.Act) i, π • a = rel i ↔ a = rel i := fun π a i =>
    ⟨fun e => by rw [← inv_smul_smul π a, e, frel], fun e => by rw [e, frel]⟩
  refine ⟨fun π a => ?_, fun π a b => ?_, fR⟩
  · show famOp acq rel (π • a) = famOp acq rel a
    cases hop : famOp acq rel a with
    | none =>
      obtain ⟨h1, h2⟩ := famOp_none.1 hop
      exact famOp_none.2 ⟨fun i e => h1 i ((kA π a i).1 e), fun i e => h2 i ((kR π a i).1 e)⟩
    | some o =>
      cases o with
      | acq i => exact (famOp_acq hi).2 ((kA π a i).2 ((famOp_acq hi).1 hop))
      | rel i => exact (famOp_rel hr hne).2 ((kR π a i).2 ((famOp_rel hr hne).1 hop))
  · show famOk acq rel okA okR (π • a) (π • b) ↔ famOk acq rel okA okR a b
    unfold famOk
    refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
    · constructor
      · intro h e
        subst e
        obtain ⟨b', hb, hok⟩ := h (facq π i)
        obtain rfl := eq_of_heq hb
        have := fokA π⁻¹ i _ hok
        rw [inv_smul_smul] at this
        exact ⟨b, HEq.rfl, this⟩
      · intro h e
        have e' := (kA π a i).1 e
        subst e'
        obtain ⟨b', hb, hok⟩ := h rfl
        obtain rfl := eq_of_heq hb
        exact ⟨π • b, HEq.rfl, fokA π i _ hok⟩
    · constructor
      · intro h e
        subst e
        obtain ⟨b', hb, hok⟩ := h (frel π i)
        obtain rfl := eq_of_heq hb
        have := fokR π⁻¹ i _ hok
        rw [inv_smul_smul] at this
        exact ⟨b, HEq.rfl, this⟩
      · intro h e
        have e' := (kR π a i).1 e
        subst e'
        obtain ⟨b', hb, hok⟩ := h rfl
        obtain rfl := eq_of_heq hb
        exact ⟨π • b, HEq.rfl, fokR π i _ hok⟩

end Family

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {ι : Type u}

theorem proof_ghostLocks_closed (hW1 : NomSepAlg.W1 𝔸 W) {s : ι → Srt}
    (𝓟 : ∀ i, Fam 𝔸 (El (s i)) W) (e : ∀ i, El (s i)) (hdet : ∀ i, (𝓟 i).Determinate)
    (hone : ∀ i a p, p ∈ (𝓟 i).sat a → a = e i)
    (he : ∀ i, supp (𝔸 := 𝔸) (e i) ⊆ supp (𝓟 i))
    (hnames : ∀ i, ∀ p ∈ (𝓟 i).sat (e i), supp (𝔸 := 𝔸) p ⊆ supp (𝓟 i))
    (hinj : Function.Injective fun i => (⟨s i, 𝓟 i⟩ : Σ s, Fam 𝔸 (El s) W))
    (hfix : ∀ (π : FinPerm 𝔸) i, π • 𝓟 i = 𝓟 i) (hfe : ∀ (π : FinPerm 𝔸) i, π • e i = e i) :
    (ghostLocks M₀ hW1 𝓟 e hdet hone he hnames hinj).Closed :=
  Locks.proof_ofFamily_closed
    (fun π i => by
      show ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.inhale (s i))) (π • 𝓟 i) = _
      rw [hfix])
    (fun π i => by
      show ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale (s i))) (π • 𝓟 i) = _
      rw [hfix])
    (fun π i b hb => by
      have hb' : (b : El (s i)) = e i := hb
      show π • (b : El (s i)) = e i
      rw [hb']
      exact hfe π i)
    (fun π i b hb => by
      have hb' : (b : El (s i)) = e i := hb
      show π • (b : El (s i)) = e i
      rw [hb']
      exact hfe π i)
    (fun π i _ hr => Fam.smul_mem_sat (hfix π i) (hfe π i) hr)

end Ghost

end Machine

end SSA
