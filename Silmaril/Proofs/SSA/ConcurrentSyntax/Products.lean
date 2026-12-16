module

public import Silmaril.SSA.ConcurrentSyntax.Defs

/-!
# S7. Product inversion and recovery of effects

Extends Neel Krishnaswami's *ssa-v2*, `notes/concurrent/theorems.md` §6.1.
See `docs/projects/compilers/ssa-concurrent-syntax.md` for scope and attribution.
-/

public section

namespace SSA.ConcurrentSyntax.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L : LTyR T.parts Γ l}

private def InvLab (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (μ : Mode) (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .fst t, M => ∃ N, CDer Sg 𝓔 Ax (.lab μ L t (.prod (M.set Fx.none) N))
  | _, .snd t, N => ∃ M, CDer Sg 𝓔 Ax (.lab μ L t (.prod M (N.set Fx.none)))
  | _, .pair t u, Z => match Z with
    | .prod M N =>
      CDer Sg 𝓔 Ax (.lab μ L t (M.set Fx.none)) ∧ CDer Sg 𝓔 Ax (.lab μ L u (N.set Fx.none))
  | _, _, _ => True

private def Inverts (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) : CJudg T 𝓔 → Prop
  | .lab μ L t M => InvLab Sg 𝓔 Ax μ L t M
  | _ => True

private theorem sub_set {M N : LTyR T.parts Γ k} (h : SubD M N) :
    SubD (M.set Fx.none) (N.set Fx.none) := by
  induction h with
  | arr h _ => exact .arr h (Fx.le_refl _)
  | prod _ _ h g => exact .prod h g
  | top => exact .top

private theorem meet_none (M N : LTyR T.parts Γ k) :
    SubD ((M.set Fx.none).meet (N.set Fx.none)) ((M.meet N).set Fx.none) := by
  induction M with
  | arr => cases N; exact .arr (fun _ _ h => h) (Fx.le_none _)
  | prod _ _ h g => cases N; exact .prod (h _) (g _)
  | top => cases N; exact .top

private theorem ex_none {A : S.Ty} (M : LTyR T.parts (A :: Γ) k) :
    (M.set Fx.none).ex = M.ex.set Fx.none := by
  induction M <;> simp_all [LTyR.set, LTyR.ex]

private theorem seq_none (M : LTyR T.parts Γ k) (φ : Fx) :
    SubD ((M.set Fx.none).seq φ) ((M.seq φ).set Fx.none) := by
  simpa only [LTyR.set_seq, LTyR.set_set] using SubD.set_none ((M.set Fx.none).seq φ)

-- Invert after forgetting predicates at the requested outputs only. This
-- makes eq-effect transparent while keeping both mode and stoup intact.
set_option maxHeartbeats 800000 in
private theorem invert {j : CJudg T 𝓔} (d : CDer Sg 𝓔 Ax j) : Inverts Sg 𝓔 Ax j := by
  induction d <;> try exact trivial
  case fst ht _ => exact ⟨_, .subLab _ ht (.prod (SubD.set_none _) (.refl _))⟩
  case snd ht _ => exact ⟨_, .subLab _ ht (.prod (.refl _) (SubD.set_none _))⟩
  case pair h g _ _ => exact ⟨.subLab _ h (SubD.set_none _), .subLab _ g (SubD.set_none _)⟩
  case forgetLab M t _ ih =>
    cases t <;> try exact trivial
    case fst => exact ⟨_, .forgetLab ih.choose_spec⟩
    case snd => exact ⟨_, .forgetLab ih.choose_spec⟩
    case pair => cases M; exact ⟨.forgetLab ih.1, .forgetLab ih.2⟩
  case subLab t _ h ih =>
    cases t <;> try exact trivial
    case fst => exact ⟨_, .subLab _ ih.choose_spec (.prod (sub_set h) (.refl _))⟩
    case snd => exact ⟨_, .subLab _ ih.choose_spec (.prod (.refl _) (sub_set h))⟩
    case pair =>
      cases h with
      | prod a b => exact ⟨.subLab _ ih.1 (sub_set a), .subLab _ ih.2 (sub_set b)⟩
  case narrowLab M t _ h ih =>
    cases t <;> try exact trivial
    case fst => exact ⟨_, .narrowLab _ ih.choose_spec h⟩
    case snd => exact ⟨_, .narrowLab _ ih.choose_spec h⟩
    case pair => cases M; exact ⟨.narrowLab _ ih.1 h, .narrowLab _ ih.2 h⟩
  case meet M N t _ _ h g =>
    cases t <;> try exact trivial
    case fst =>
      exact ⟨_, .subLab _ (.meet _ h.choose_spec g.choose_spec) (.prod (meet_none M N) (.refl _))⟩
    case snd =>
      exact ⟨_, .subLab _ (.meet _ h.choose_spec g.choose_spec) (.prod (.refl _) (meet_none M N))⟩
    case pair =>
      cases M; cases N
      exact ⟨.subLab _ (.meet _ h.1 g.1) (meet_none _ _), .subLab _ (.meet _ h.2 g.2) (meet_none _ _)⟩
  case exLab M t _ ih =>
    cases t <;> try exact trivial
    case fst =>
      simp only [Inverts, InvLab, ← ex_none]
      exact ⟨_, .exLab _ ih.choose_spec⟩
    case snd =>
      simp only [Inverts, InvLab, ← ex_none]
      exact ⟨_, .exLab _ ih.choose_spec⟩
    case pair =>
      cases M
      simp only [Inverts, InvLab, LTyR.ex, ← ex_none]
      exact ⟨.exLab _ ih.1, .exLab _ ih.2⟩
  case frameLab M t _ F ih =>
    cases t <;> try exact trivial
    case fst =>
      simp only [Inverts, InvLab, LTyR.set_star]
      exact ⟨_, .frameLab _ ih.choose_spec F⟩
    case snd =>
      simp only [Inverts, InvLab, LTyR.set_star]
      exact ⟨_, .frameLab _ ih.choose_spec F⟩
    case pair =>
      cases M
      simp only [Inverts, InvLab, LTyR.star, LTyR.set_star]
      exact ⟨.frameLab _ ih.1 F, .frameLab _ ih.2 F⟩
  case thenLab M t _ e ih =>
    cases t <;> try exact trivial
    case fst => exact ⟨_, .subLab _ (.thenLab _ ih.choose_spec e) (.prod (seq_none _ _) (.refl _))⟩
    case snd => exact ⟨_, .subLab _ (.thenLab _ ih.choose_spec e) (.prod (.refl _) (seq_none _ _))⟩
    case pair =>
      cases M
      exact ⟨.subLab _ (.thenLab _ ih.1 e) (seq_none _ _), .subLab _ (.thenLab _ ih.2 e) (seq_none _ _)⟩
  case eqEffectLab M N t _ _ he _ _ h _ _ =>
    cases t <;> try exact trivial
    case fst => simp only [Inverts, InvLab, ← he]; exact h
    case snd => simp only [Inverts, InvLab, ← he]; exact h
    case pair =>
      cases M; cases N
      obtain ⟨a, b⟩ := LTyR.prod.inj he
      simp only [Inverts, InvLab, ← a, ← b]
      exact h

private theorem meet_sub (M N : LTyR T.parts Γ k) :
    SubD (M.meet N) (M.set Fx.none) ∧ SubD (M.meet N) (N.set Fx.none) := by
  induction M with
  | arr => cases N; exact ⟨.arr (fun _ _ h => Or.inl h) (Fx.le_none _),
      .arr (fun _ _ h => Or.inr h) (Fx.le_none _)⟩
  | prod _ _ h g =>
    cases N with
    | prod X Y => exact ⟨.prod (h X).1 (g Y).1, .prod (h X).2 (g Y).2⟩
  | top => cases N; exact ⟨.top, .top⟩

private theorem partial_label {μ : Mode} {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)}
    (h : CDer Sg 𝓔 Ax (.lab μ L t M)) : CDer Sg 𝓔 Ax (.lab .part L t M) := by
  cases μ with
  | part => exact h
  | tot => exact .forgetLab h

/-- Product η contracts in either mode, preserving the exact refined type.
    The input may use all the rules, including equation-to-effect transfer. -/
theorem product_eta {k' : S.LTy} {t : CTm T Γ l (.lab (.prod k k'))} {μ : Mode}
    {M : LTyR T.parts Γ k} {N : LTyR T.parts Γ k'}
    (h : CDer Sg 𝓔 Ax (.lab μ L (.pair (.fst t) (.snd t)) (.prod M N))) :
    CDer Sg 𝓔 Ax (.lab μ L t (.prod M N)) ∧
    CDer Sg 𝓔 Ax (.eqLab false L (.pair (.fst t) (.snd t)) t (.prod M N)) := by
  obtain ⟨a, b⟩ := invert h
  obtain ⟨Y, f⟩ := invert a
  obtain ⟨X, g⟩ := invert b
  rw [LTyR.set_set] at f g
  let K := LTyR.prod M N
  have ht : CDer Sg 𝓔 Ax (.lab μ L t (K.set Fx.none)) := by
    have hf := (meet_sub (M.set Fx.none) X).1
    have hg := (meet_sub Y (N.set Fx.none)).2
    rw [LTyR.set_set] at hf hg
    exact .subLab _ (.meet _ f g) (.prod hf hg)
  have hu := partial_label h
  have e : CDer Sg 𝓔 Ax (.eqLab false L (.pair (.fst t) (.snd t)) t K) :=
    .effLab (.andEta (.subLab _ hu (SubD.set_none K)) (partial_label ht)) rfl (K.set_set _ _)
  exact ⟨.eqEffectLab _ ht (K.set_set _ _) (.symmLab e) hu, e⟩

/-- Combine two typings that give the desired components separately. -/
theorem mix_product {μ : Mode} {k' : S.LTy} {t : CTm T Γ l (.lab (.prod k k'))}
    {M M' : LTyR T.parts Γ k} {N N' : LTyR T.parts Γ k'}
    (h : CDer Sg 𝓔 Ax (.lab μ L t (.prod M N')))
    (g : CDer Sg 𝓔 Ax (.lab μ L t (.prod M' N))) :
    CDer Sg 𝓔 Ax (.lab μ L t (.prod M N)) := by
  exact (product_eta (.pair _ (.fst _ h) (.snd _ g))).1

end SSA.ConcurrentSyntax.Proofs
