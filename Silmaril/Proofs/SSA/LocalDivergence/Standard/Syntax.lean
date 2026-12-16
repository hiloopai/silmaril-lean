module

public import Silmaril.SSA.LocalDivergence.Standard.Defs
import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms

/-!
# From standard terms to finite choices at every node

The induction adapts Neel Krishnaswami's `RTm.acts_den` in
`lean/SSA/Ref/Par.lean` to `CTm`. See NOTICES/KrishnaswamiSSA.
-/

namespace SSA.LocalDivergence.Standard.Proofs
open Nom Ref SSA.Std Machine
variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sig} {l : sig.LTy} {P : sig.CTy}

public theorem of_noInhale {r : CTm (thr A) Γ l P} (h : RefinedConcurrent.NoInhale r) :
    FiniteGhosts r := by
  induction r <;> first
    | exact trivial
    | exact h.1.elim
    | apply_assumption; exact h
    | constructor <;> apply_assumption <;> first | exact h.1 | exact h.2

private theorem lifted {a : (model A).sig.Act} (h : ∀ w, FiniteInhale w a) :
    Acts Allowed (Tree.thrF (𝔸 := A) (Fml := Fml A) (Tree.op (R := (model A).sig.R) a)) := by
  rw [Tree.op, Tree.thrF_node]
  exact Acts.node_intro h fun (x : (model A).sig.R a) => by rw [Tree.thrF_ret]; exact Acts.ret _ _

private theorem structural (k : ThrKind) (v : ThrKind.ArgF A (Fml A) k) :
    Acts Allowed (Tree.thrOp (S := (model A).sig) k v) := Acts.op trivial

private def SemActs (l : sig.LTy) : (P : sig.CTy) → CSem (thr A) l P → Prop
  | .reg, c => Acts Allowed c
  | .lab _, f => ∀ e, Acts Allowed (f e)

private theorem acts : {Γ : Ctx sig} → {l : sig.LTy} → {P : sig.CTy} →
    (t : CTm (thr A) Γ l P) → FiniteGhosts t → (γ : (model A).env Γ) → SemActs l P (t.den γ)
  | _, _, _, .stoup, _, _ => fun e => Acts.ret _ e
  | _, _, _, .fst t, h, γ => fun e => acts t h γ (.inl e)
  | _, _, _, .snd t, h, γ => fun e => acts t h γ (.inr e)
  | _, _, _, .pair t s, h, γ => fun e =>
      match e with
      | .inl e => acts t h.1 γ e
      | .inr e => acts s h.2 γ e
  | _, _, _, .top, _, _ => fun e => e.elim
  | _, _, _, .lam r, h, γ => fun a => acts r h (γ, a)
  | _, _, _, .fix s t, h, γ => fun e => (Acts.dagger (acts t h.2 γ) e).bind (acts s h.1 γ)
  | _, _, _, .app t v, h, γ => acts t h γ ((model A).val v γ)
  | _, _, _, .let_ v r, h, γ => acts r h (γ, (model A).val v γ)
  | _, _, _, .op f v r, h, γ =>
      (lifted (a := ⟨.inl f, (model A).val v γ⟩) (fun _ => trivial)).bind fun a => acts r h (γ, a)
  | _, _, _, .letpair v r, h, γ => acts r h ((γ, ((model A).val v γ).1), ((model A).val v γ).2)
  | _, _, _, .case v r s, h, γ => by
      simp only [CTm.den]
      cases (model A).val v γ with
      | inl a => exact acts r h.1 (γ, a)
      | inr b => exact acts s h.2 (γ, b)
  | _, _, _, .abort v, _, γ => ((model A).val v γ).elim
  | _, _, .lab _, .slet t u, h, γ => fun e =>
      (acts u h.2 γ e).bind (acts t h.1 γ)
  | _, _, .reg, .slet t u, h, γ => Acts.bind (acts u h.2 γ) (acts t h.1 γ)
  | _, _, _, .inhale B U r, h, γ =>
      (lifted (a := ⟨.inr (.inhale B), U.fam γ⟩) (h.1 γ)).bind fun a => acts r h.2 (γ, a)
  | _, _, _, .exhale B U r, h, γ =>
      (lifted (a := ⟨.inr (.exhale B), U.fam γ⟩) (fun _ => trivial)).bind fun a => acts r h (γ, a)
  | _, _, _, .observe B U r, h, γ =>
      (lifted (a := ⟨.inr (.observe B), U.fam γ⟩) (fun _ => trivial)).bind fun a => acts r h (γ, a)
  | _, _, _, .new r, h, γ =>
      (lifted (A := A) (a := ⟨.inr .new, PUnit.unit⟩) (fun _ => trivial)).bind fun a => acts r h (γ, a)
  | _, _, _, .fork _ _ c r, h, γ => (structural .fork _).bind fun b =>
      match b with
      | .inl a => acts r h.2 (γ, a)
      | .inr _ => Acts.bind (acts c h.1 γ) fun _ => (structural .stop _).bind fun e => e.elim
  | _, _, _, .join _ r, h, γ => (structural .join _).bind fun _ => acts r h γ
  | _, _, _, .detach _ r, h, γ => (structural .detach _).bind fun _ => acts r h γ
  | _, _, _, .newlock _ r, h, γ => (structural .newlock _).bind fun a => acts r h (γ, a)
  | _, _, _, .acquire _ r, h, γ => (structural .acquire _).bind fun _ => acts r h γ
  | _, _, _, .release _ r, h, γ => (structural .release _).bind fun _ => acts r h γ
  | _, _, _, .destroy _ r, h, γ => (structural .destroy _).bind fun _ => acts r h γ

public theorem label {m : sig.LTy} {t : CTm (thr A) Γ l (.lab m)}
    (ht : FiniteGhosts t) (γ : (model A).env Γ) (e : (model A).lab m) :
    Acts Allowed (t.den γ e) := acts t ht γ e

public theorem region {r : CTm (thr A) Γ l .reg}
    (hr : FiniteGhosts r) (γ : (model A).env Γ) : Acts Allowed (r.den γ) := acts r hr γ

end SSA.LocalDivergence.Standard.Proofs
