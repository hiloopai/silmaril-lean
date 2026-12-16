module

public import Silmaril.SSA.ThreadLaws.Defs

/-! The typed denotation satisfies the scoping discipline even through iteration. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Silmaril.SSA.ThreadLaws

variable {𝔸 : Type} {S : ActSig} {Fml Y X : Type}

local notation "Sg" => thrSigF 𝔸 Fml S
local notation "Tr" => Tree (ActSig.R (thrSigF 𝔸 Fml S))

/-- At the root, one unfolding of the structural scoping invariant. -/
inductive Form : Tr Y → Prop
  | bot : Form ⊥
  | ret (x : Y) : Form (Tree.ret x)
  | node {a : (Sg).Act} {κ : (Sg).R a → Tr Y} :
      a.kind ≠ .inr .fork → a.kind ≠ .inr .stop → (∀ b, Scoped (κ b)) → Form (Tree.node a κ)
  | fork {Z : Type} (P Q : Fml) (c : Tr Z) {r : 𝔸 → Tr Y} :
      (∀ a, Scoped (r a)) →
      Form (Tree.node ⟨.inr .fork, (P, Q)⟩ (Sum.elim r fun _ => Tree.bind c fun _ => Tree.stopT))

theorem bind_spawn {Z : Type} (P Q : Fml) (c : Tr Z) (r : 𝔸 → Tr Y) (k : Y → Tr X) :
    Tree.bind (Tree.node (⟨.inr .fork, (P, Q)⟩ : (Sg).Act)
      (Sum.elim r fun _ => Tree.bind c fun _ => Tree.stopT)) k =
    Tree.node (⟨.inr .fork, (P, Q)⟩ : (Sg).Act)
      (Sum.elim (fun a => Tree.bind (r a) k) fun _ => Tree.bind c fun _ => Tree.stopT) := by
  erw [Tree.bind_node]
  congr 1
  funext b
  cases b with
  | inl a => rfl
  | inr _ => simp only [Sum.elim_inr, Tree.bind_assoc, Tree.stopT_bind]

theorem Form.bind {e : Tr Y} {k : Y → Tr X} (h : Form e) (hk : ∀ y, Scoped (k y))
    (hr : ∀ y, e = Tree.ret y → Form (k y)) : Form (Tree.bind e k) := by
  cases h with
  | bot => rw [Tree.bot_bind]; exact .bot
  | ret x => rw [Tree.ret_bind]; exact hr x rfl
  | node hf hs hκ =>
    rw [Tree.bind_node]
    exact .node hf hs (fun b => .bind (hκ b) hk)
  | fork P Q c hroot =>
    rw [bind_spawn]
    exact .fork P Q c fun a => .bind (hroot a) hk

theorem scoped_form {c : Tr Y} (hc : Scoped c) : Form c := by
  induction hc with
  | bot => exact .bot
  | ret x => exact .ret x
  | node hf hs h _ => exact .node hf hs h
  | fork P Q c h _ => exact .fork P Q c h
  | bind _ hk he ih => exact he.bind hk (fun y _ => ih y)
  | @loop Y Z d hd y ih =>
    by_cases he : Tree.dagger d y = ⊥
    · rw [he]; exact .bot
    obtain ⟨y', _, hn, he⟩ := Tree.dagger_ne_bot he
    rw [he, Tree.dagger_fix]
    refine (ih y').bind ?_ ?_
    · rintro (x | y)
      · exact .ret x
      · exact .loop hd y
    · rintro (x | y) eh
      · exact .ret x
      · exact (hn y eh).elim

end SSA.Pool.ThreadLaws

namespace SSA.Ref.ThreadLaws

open Nom SepAlg Pool.ThreadLaws
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

open Silmaril.SSA.ThreadLaws

private theorem scoped_op (a : I.sig.Act) :
    Scoped (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op (R := I.sig.R) a)) := by
  rw [Tree.op, Tree.thrF_node]
  refine .node (by intro e; cases e) (by intro e; cases e) (fun b => ?_)
  erw [Tree.thrF_ret]
  exact .ret b

private theorem scoped_thr {k : ThrKind} (v : ThrKind.ArgF 𝔸 T.Fml k)
    (hf : k ≠ .fork) (hs : k ≠ .stop) : Scoped (Tree.thrOp (S := I.sig) k v) :=
  .node (fun h => hf (Sum.inr.inj h)) (fun h => hs (Sum.inr.inj h)) Scoped.ret

@[reducible] private def ScopedDen (T : ThrModel I) (l : S.LTy) : (m : S.CTy) → CSem T l m → Prop
  | .lab _, f => ∀ x, Scoped (f x)
  | .reg, c => Scoped c

private theorem scoped_den :
    {Γ : Ctx S} → {l : S.LTy} → {m : S.CTy} → (d : CTm T Γ l m) →
    (γ : I.env Γ) → ScopedDen T l m (d.den γ)
  | _, _, _, .stoup, _ => fun x => Scoped.ret x
  | _, _, _, .fst d, γ => fun x => scoped_den d γ (.inl x)
  | _, _, _, .snd d, γ => fun x => scoped_den d γ (.inr x)
  | _, _, _, .pair d e, γ => fun x => match x with
    | .inl x => scoped_den d γ x
    | .inr x => scoped_den e γ x
  | _, _, _, .top, _ => fun x => x.elim
  | _, _, _, .lam r, γ => fun x => scoped_den r (γ, x)
  | _, _, _, .fix d e, γ => fun x => (Scoped.loop (scoped_den e γ) x).bind (scoped_den d γ)
  | _, _, _, .app d v, γ => scoped_den d γ (I.val v γ)
  | _, _, _, .let_ v d, γ => scoped_den d (γ, I.val v γ)
  | _, _, _, .letpair v d, γ => scoped_den d ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v d e, γ => by
    simp only [CTm.den]
    cases I.val v γ with
    | inl x => exact scoped_den d (γ, x)
    | inr x => exact scoped_den e (γ, x)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet d e, γ => fun x => (scoped_den e γ x).bind (scoped_den d γ)
  | _, _, .reg, .slet d e, γ => Scoped.bind (scoped_den e γ) (scoped_den d γ)
  | _, _, _, .op _ _ d, γ => Scoped.bind (scoped_op _) (fun x => scoped_den d (γ, x))
  | _, _, _, .inhale _ _ d, γ => Scoped.bind (scoped_op _) (fun x => scoped_den d (γ, x))
  | _, _, _, .exhale _ _ d, γ => Scoped.bind (scoped_op _) (fun x => scoped_den d (γ, x))
  | _, _, _, .observe _ _ d, γ => Scoped.bind (scoped_op _) (fun x => scoped_den d (γ, x))
  | _, _, _, .new d, γ => Scoped.bind (scoped_op _) (fun x => scoped_den d (γ, I.ofName x))
  | _, _, _, .fork P Q c r, γ => by
    rw [CTm.den_fork]
    exact .fork _ _ _ (fun a => scoped_den r (γ, T.tidN.of a))
  | _, _, _, .join _ r, γ =>
    Scoped.bind (scoped_thr _ (by intro e; cases e) (by intro e; cases e)) (fun _ => scoped_den r γ)
  | _, _, _, .detach _ r, γ =>
    Scoped.bind (scoped_thr _ (by intro e; cases e) (by intro e; cases e)) (fun _ => scoped_den r γ)
  | _, _, _, .newlock _ r, γ =>
    Scoped.bind (scoped_thr _ (by intro e; cases e) (by intro e; cases e)) (fun a => scoped_den r (γ, T.lckN.of a))
  | _, _, _, .acquire _ r, γ =>
    Scoped.bind (scoped_thr _ (by intro e; cases e) (by intro e; cases e)) (fun _ => scoped_den r γ)
  | _, _, _, .release _ r, γ =>
    Scoped.bind (scoped_thr _ (by intro e; cases e) (by intro e; cases e)) (fun _ => scoped_den r γ)
  | _, _, _, .destroy _ r, γ =>
    Scoped.bind (scoped_thr _ (by intro e; cases e) (by intro e; cases e)) (fun _ => scoped_den r γ)

theorem scoped_region {Γ : Ctx S} {l : S.LTy} (r : CTm T Γ l .reg) (γ : I.env Γ) :
    Scoped (r.den γ) := scoped_den r γ

theorem scoped_label {Γ : Ctx S} {l k : S.LTy} (t : CTm T Γ l (.lab k)) (γ : I.env Γ) :
    ∀ x, Scoped (t.den γ x) := scoped_den t γ

end SSA.Ref.ThreadLaws
