module

public import Silmaril.SSA.AssertionCompleteness.Schema.Defs

/-! Typed program combinators. Each carries real syntax and the equality
with its tree in every model, even in an extended context. -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.AssertionCompleteness.Schema.Proofs

open _root_.SSA

abbrev D (w : World) := w.model.ty
abbrev T (w : World) := w.model.T

structure Prog (A B : S.Ty) where
  run : (w : World) → D w A → T w (D w B)
  code : ∀ Γ, Lbl S Γ (.arr B) (.arr A)
  pure : ∀ Γ, Pure (code Γ)
  den : ∀ w Γ (γ : w.model.env Γ), (realize w.model (code Γ)).den γ = run w

namespace Prog

variable {A B C E : S.Ty}

def pureVal (f : (w : World) → D w A → D w B) (v : ∀ Γ, Tm S .pure (A :: Γ) B)
    (hf : ∀ w Γ (γ : w.model.env Γ) x, w.model.val (v Γ) (γ, x) = f w x) : Prog A B where
  run w x := Tree.ret (f w x)
  code Γ := .lam (.app .stoup (v Γ))
  pure _ := trivial
  den w Γ γ := by funext x; simp only [realize, Ref.RTm.den, hf]

def ident : Prog A A := pureVal (fun _ x => x) (fun _ => .var .z)
  (by intros; simp only [Ref.Model.val, Ref.Model.var])

def unit : Prog A .unit := pureVal (fun _ _ => .unit) (fun _ => .unit) (by intros; rfl)

def fst : Prog (.prod A B) A := pureVal (fun _ x => x.1)
  (fun _ => .letpair (.var .z) (.var (.s .z))) (by intros; simp only [Ref.Model.val, Ref.Model.var])

def snd : Prog (.prod A B) B := pureVal (fun _ x => x.2)
  (fun _ => .letpair (.var .z) (.var .z)) (by intros; simp only [Ref.Model.val, Ref.Model.var])

def inl : Prog A (.sum A B) := pureVal (fun _ x => .inl x) (fun _ => .inl (.var .z))
  (by intros; simp only [Ref.Model.val, Ref.Model.var])

def inr : Prog B (.sum A B) := pureVal (fun _ x => .inr x) (fun _ => .inr (.var .z))
  (by intros; simp only [Ref.Model.val, Ref.Model.var])

def call (p : Symbol) : Prog (S.psrc p) (S.ptrg p) :=
  pureVal (fun w x => w.model.pop p x) (fun _ => Tm.pop (S := S) p (.var .z))
    (by intros; simp only [Ref.Model.val, Ref.Model.var])

def seq (f : Prog A B) (g : Prog B C) : Prog A C where
  run w x := Tree.bind (f.run w x) (g.run w)
  code Γ := .slet (g.code Γ) (f.code Γ)
  pure Γ := ⟨g.pure Γ, f.pure Γ⟩
  den w Γ γ := by funext x; simp only [realize, Ref.RTm.den, den]

def pair (f : Prog A B) (g : Prog A C) : Prog A (.prod B C) where
  run w x := Tree.bind (f.run w x) fun y => Tree.bind (g.run w x) fun z => Tree.ret (y, z)
  code _ := .lam (.slet (.lam (.slet (.lam (.app .stoup (.pair (.var (.s .z)) (.var .z))))
    (.app (g.code _) (.var (.s .z))))) (.app (f.code _) (.var .z)))
  pure _ := ⟨⟨trivial, g.pure _⟩, f.pure _⟩
  den w Γ γ := by funext x; simp only [realize, Ref.RTm.den, Ref.Model.val, Ref.Model.var, den]

def branch (f : Prog A (.sum B C)) (l : Prog (.prod A B) E) (r : Prog (.prod A C) E) :
    Prog A E where
  run w x := Tree.bind (f.run w x) (Sum.elim (fun y => l.run w (x, y)) (fun z => r.run w (x, z)))
  code _ := .lam (.slet (.lam (.case (.var .z)
      (.app (l.code _) (.pair (.var (.s (.s .z))) (.var .z)))
      (.app (r.code _) (.pair (.var (.s (.s .z))) (.var .z)))))
    (.app (f.code _) (.var .z)))
  pure _ := ⟨⟨l.pure _, r.pure _⟩, f.pure _⟩
  den w Γ γ := by
    funext x
    simp only [realize, Ref.RTm.den, Ref.Model.val, Ref.Model.var, den]
    congr 1
    funext v
    cases v <;> rfl

def loop (f : Prog A (.sum B A)) : Prog A B where
  run w := Tree.dagger (f.run w)
  code Γ := .fix .stoup (.slet (.lam (.case (.var .z)
    (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z)))) (f.code Γ))
  pure Γ := ⟨trivial, trivial, ⟨trivial, trivial⟩, f.pure Γ⟩
  den w Γ γ := by
    funext x
    simp only [realize, Ref.RTm.den, Ref.Model.val, Ref.Model.var, den, Tree.bind_ret]
    congr 1
    funext y
    refine Eq.trans ?_ (Tree.bind_ret (f.run w y))
    congr 1
    funext z
    cases z <;> rfl

def diverge : Prog A B where
  run _ _ := ⊥
  code _ := .fix .stoup (.snd .stoup)
  pure _ := ⟨trivial, trivial, trivial⟩
  den w Γ γ := by
    funext x
    let c : D w A → T w (D w B ⊕ D w A) := fun u => Tree.ret (.inr u)
    change Tree.bind (Tree.dagger c x) Tree.ret = ⊥
    rw [Tree.bind_ret]
    exact bot_unique (Tree.dagger_le c (φ := fun _ => ⊥)
      (fun _ => by simp [Tree.dagF, c, Tree.ret_bind]) x)

end Prog
end Silmaril.SSA.AssertionCompleteness.Schema.Proofs
