module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest

/-! # Proofs: syntactic one-request blocks satisfy the per-block witness -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice choiceModel mrun pending)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

omit [HasEff Φ ε] in
/-- An operation-free term runs purely, to one value in every model. -/
theorem mrun_opFree {n : Nat} {β : BoundCtx (Ty α) n} {t : LTm n} {A : Ty α} (d : LDer β t A) :
    opFree t = true → ∀ ρ : BoundEnv (CVal α Φ) β, ∃ v : CVal α Φ A,
      ∀ M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ), mrun M d ρ = pure v := by
  induction d with
  | @fv _ _ x _ _ => exact x.elim
  | bv => exact fun _ ρ => ⟨_, fun _ => rfl⟩
  | op _ _ => intro h; simp [opFree] at h
  | let₁ _ _ iha ihb =>
    intro h ρ
    simp only [opFree, Bool.and_eq_true] at h
    obtain ⟨va, ha⟩ := iha h.1 ρ
    obtain ⟨vb, hb⟩ := ihb h.2 (ρ.snoc va)
    refine ⟨vb, fun M => ?_⟩
    have ha' := ha M
    have hb' := hb M
    simp only [mrun] at ha' hb' ⊢
    simp only [LetCase.LocallyNameless.Derivation.denote]
    rw [ha', pure_bind, hb']
  | unit => exact fun _ _ => ⟨(), fun _ => rfl⟩
  | pair _ _ iha ihb =>
    intro h ρ
    simp only [opFree, Bool.and_eq_true] at h
    obtain ⟨va, ha⟩ := iha h.1 ρ
    obtain ⟨vb, hb⟩ := ihb h.2 ρ
    refine ⟨(va, vb), fun M => ?_⟩
    have ha' := ha M
    have hb' := hb M
    simp only [mrun] at ha' hb' ⊢
    simp only [LetCase.LocallyNameless.Derivation.denote]
    rw [ha', pure_bind, hb', pure_bind]
    rfl
  | let₂ _ _ iha ihc =>
    intro h ρ
    simp only [opFree, Bool.and_eq_true] at h
    obtain ⟨va, ha⟩ := iha h.1 ρ
    obtain ⟨vc, hc⟩ := ihc h.2 ((ρ.snoc (va : CVal α Φ _ × CVal α Φ _).1).snoc (va : CVal α Φ _ × CVal α Φ _).2)
    refine ⟨vc, fun M => ?_⟩
    have ha' := ha M
    have hc' := hc M
    simp only [mrun] at ha' hc' ⊢
    simp only [LetCase.LocallyNameless.Derivation.denote]
    rw [ha', pure_bind]
    exact hc'
  | inl _ ih =>
    intro h ρ
    obtain ⟨va, ha⟩ := ih h ρ
    refine ⟨.inl va, fun M => ?_⟩
    have ha' := ha M
    simp only [mrun] at ha' ⊢
    simp only [LetCase.LocallyNameless.Derivation.denote]
    rw [ha', pure_bind]
    rfl
  | inr _ ih =>
    intro h ρ
    obtain ⟨va, ha⟩ := ih h ρ
    refine ⟨.inr va, fun M => ?_⟩
    have ha' := ha M
    simp only [mrun] at ha' ⊢
    simp only [LetCase.LocallyNameless.Derivation.denote]
    rw [ha', pure_bind]
    rfl
  | case _ _ _ ihe ihl ihr =>
    intro h ρ
    simp only [opFree, Bool.and_eq_true] at h
    obtain ⟨ve, he⟩ := ihe h.1.1 ρ
    rcases hv : (ve : CVal α Φ _) with x | x
    · obtain ⟨vl, hl⟩ := ihl h.1.2 (ρ.snoc x)
      refine ⟨vl, fun M => ?_⟩
      have he' := he M
      have hl' := hl M
      simp only [mrun] at he' hl' ⊢
      simp only [LetCase.LocallyNameless.Derivation.denote]
      rw [he', pure_bind, hv]
      exact hl'
    · obtain ⟨vr, hr⟩ := ihr h.2 (ρ.snoc x)
      refine ⟨vr, fun M => ?_⟩
      have he' := he M
      have hr' := hr M
      simp only [mrun] at he' hr' ⊢
      simp only [LetCase.LocallyNameless.Derivation.denote]
      rw [he', pure_bind, hv]
      exact hr'
  | abort _ ih =>
    intro h ρ
    obtain ⟨z, _⟩ := ih h ρ
    exact (z : PEmpty).elim

theorem eval_visible (hvis : ∀ f : Φ, ¬ IsPure pe f) (ch : Choice α Φ) (f : Φ)
    (x : CVal α Φ (instrSrc (τ := Ty α) f)) : (choiceModel pe ch).eval f x = pending f x := by
  unfold choiceModel
  simp only [hvis f, ↓reduceIte]

open Classical in
/-- **The shape `let₁ (op f x) k`** with operation-free `x` and `k` makes one
request per run, given any fallback result (used only off the request's
own generator). -/
theorem phaseOneStep_shape (hvis : ∀ f : Φ, ¬ IsPure pe f) {A T : Ty α} {f : Φ} {x : LTm 1} {k : LTm 2}
    (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (.let₁ (.op f x) k) T)
    (hx : opFree x = true) (hk : opFree k = true) (dflt : CVal α Φ A → CVal α Φ T) : PhaseOneStep pe d := by
  cases d with
  | let₁ da db =>
    cases da with
    | op dx =>
      have hX := fun s : CVal α Φ A => mrun_opFree dx hx (env₀.snoc s)
      have hK := fun (s : CVal α Φ A) (y : CVal α Φ (instrTrg (τ := Ty α) f)) =>
        mrun_opFree db hk ((env₀.snoc s).snoc y)
      choose X hX using hX
      choose Kf hKf using hK
      refine ⟨fun s => ⟨f, X s⟩, fun s e => if h : e.generator = f then Kf s (h ▸ e.reply) else dflt s,
        fun ch s => ?_⟩
      have h₁ := hX s (choiceModel pe ch)
      simp only [mrun] at h₁
      simp only [mrun, LetCase.LocallyNameless.Derivation.denote, oneExchange]
      rw [h₁, pure_bind, eval_visible hvis]
      refine bind_congr fun y => ?_
      have h₂ := hKf s y (choiceModel pe ch)
      simp only [mrun] at h₂
      rw [h₂]
      simp

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem opFree_injL {m : Nat} (i : Nat) (a : LTm m) (h : opFree a = true) : opFree (injL i a) = true := by
  induction i with
  | zero => simpa [injL, opFree] using h
  | succ i ih => simpa [injL, opFree] using ih

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem opFree_flatL {blocks exits m : Nat} (f : Flat Φ (blocks + exits) m) (h : Flat.opFree f = true) :
    opFree (flatL f) = true := by
  induction f with
  | br i a =>
    simp only [Flat.opFree] at h
    simp only [flatL, routeL]
    split <;> simp [opFree, opFree_injL _ _ h]
  | let₁ a b ih =>
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [flatL, opFree, h.1, ih h.2]
  | let₂ a b ih =>
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [flatL, opFree, h.1, ih h.2]
  | case e l r ihl ihr =>
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [flatL, opFree, h.1.1, ihl h.1.2, ihr h.2]

/-- A value at position `i` of a right-nested packed sum. -/
def packV : {L : List (Ty α)} → (i : Nat) → {A : Ty α} → At L i A → CVal α Φ A → CVal α Φ (packedExitType L)
  | [], _, _, h, _ => absurd h (by simp [At])
  | _ :: _, 0, _, h, v => .inl (cast (congrArg (CVal α Φ) (Option.some.inj h).symm) v)
  | _ :: _, i + 1, _, h, v => .inr (packV i h v)

theorem phaseOneStep_cast {A T : Ty α} {t t' : LTm 1} (e : t = t')
    (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) t T) (h : PhaseOneStep pe (castLTm e d)) :
    PhaseOneStep pe d := by
  subst e
  exact h

variable {blocks exits : Nat} {R : Fin blocks → Ty α} {D : Fin exits → Ty α}

/-- Any derivation of a one-request flat block's compiled code. -/
theorem phaseOneStep_block (hvis : ∀ f : Φ, ¬ IsPure pe f) {labels exits' : Nat} {A T : Ty α}
    (b : Flat Φ (labels + exits') 1)
    (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) (flatL (blocks := labels) (exits := exits') b) T)
    (hb : oneRequestBlock b = true) (dflt : CVal α Φ A → CVal α Φ T) : PhaseOneStep pe d := by
  match b, d, hb with
  | .let₁ (.op f x) k, d, hb =>
    simp only [oneRequestBlock, Bool.and_eq_true] at hb
    exact phaseOneStep_shape hvis d hb.1 (opFree_flatL k hb.2) dflt

/-- **A syntactic one-request block satisfies the per-block witness.** -/
theorem Witness.block_phaseOneStep (hvis : ∀ f : Φ, ¬ IsPure pe f) {g : FiniteCFG Φ blocks exits 0}
    (w : Witness g BoundCtx.nil R D) (j : Fin blocks) (h : oneRequestBlock (g.block j) = true) :
    PhaseOneStep pe (w.block j).letD :=
  phaseOneStep_block hvis (g.block j) (w.block j).letD h fun s =>
    .inr (packV j.val (Positional.Iter.ofFn_at R j rfl) s)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
