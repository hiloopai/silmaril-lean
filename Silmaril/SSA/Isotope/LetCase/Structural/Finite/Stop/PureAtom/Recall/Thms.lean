module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall

/-! # Recalling a pure key after a request

A native replay step across one typed intervening request. Under
`case e of inl x ⇒ …`, a later test of the same pure key `e`, weakened
across the reply binder of `r ← g(a)`, is natively its `inl` branch. The
branch is renamed by the typed contraction onto `x`, so it reuses the
earlier payload. The request and its argument stay in order, and the outer
`inr` branch is untouched. The `inr` side is symmetric.

- `recall_left`, `recall_right`: for arbitrary typed terms as the kept
  branch, dropped branch and outer branch.
- `step_recall_left`, `step_recall_right`: for a request step of any kit
  with lawful residuals. A step whose next segment starts by testing the
  enclosing key is natively the step whose next segment is the kept
  subtree, with residuals renamed through the contraction.
  - Residual request arguments are renamed by the kit's renaming.
  - Terminal bodies stay well typed.
- `step_recall_ok_left`, `step_recall_ok_right`: the specialized step stays
  `ok`.

Each equality holds for the enclosing case, which binds the key. It is not
a statement about the open leaf. No validity, nonaliasing or inhabitance is
assumed.

Not covered here:
- **Rank-free comparison.** No general completeness theorem for two
  arbitrary segment trees that repeat earlier keys. That needs this step
  applied recursively along every common-basis path, at any position in
  the later segment and at any request depth, before reflection. Here the
  repeat is the root of the segment directly after the request, under the
  enclosing case of its key.
- **Adaptive keys** within a segment.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Equiv HasType Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat} {Γ : BoundCtx (Ty α) n}
  {f g : Φ} {A B C : Ty α}

/-- **A recalled key after a request, `inl` side.** -/
theorem recall_left (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (a : Symbol (Γ.snoc A) (instrSrc (τ := Ty α) g))
    {t u : Tm Empty Φ (n + 3)} {v : Tm Empty Φ (n + 1)}
    (tt : HasType Φ Γ₀ (((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)).snoc A) t C)
    (tu : HasType Φ Γ₀ (((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)).snoc B) u C)
    (tv : HasType Φ Γ₀ (Γ.snoc B) v C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) (.let₁ (.op g a.term)
        (.case (.op f ((arg.term.rename Fin.succ).rename Fin.succ)) t u)) v)
      (.case (.op f arg.term) (.let₁ (.op g a.term)
        (t.rename (recallRen (Γ := (Γ.snoc A).snoc (instrTrg (τ := Ty α) g)) (X := A) 1 rfl).toFun)) v)
      C :=
  RecallProofs.recall_left hf htrg arg a tt tu tv

/-- **A recalled key after a request, `inr` side.** -/
theorem recall_right (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (a : Symbol (Γ.snoc B) (instrSrc (τ := Ty α) g))
    {t u : Tm Empty Φ (n + 3)} {l : Tm Empty Φ (n + 1)}
    (tl : HasType Φ Γ₀ (Γ.snoc A) l C)
    (tt : HasType Φ Γ₀ (((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)).snoc A) t C)
    (tu : HasType Φ Γ₀ (((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)).snoc B) u C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) l (.let₁ (.op g a.term)
        (.case (.op f ((arg.term.rename Fin.succ).rename Fin.succ)) t u)))
      (.case (.op f arg.term) l (.let₁ (.op g a.term)
        (u.rename (recallRen (Γ := (Γ.snoc B).snoc (instrTrg (τ := Ty α) g)) (X := B) 1 rfl).toFun)))
      C :=
  RecallProofs.recall_right hf htrg arg a tl tt tu

variable {K : LeafKit Φ C} {KO : {m : Nat} → {Δ : BoundCtx (Ty α) (m + 1)} → Query Φ Δ → Prop}

/-- **A request step recalls the enclosing key, `inl` side.** -/
theorem step_recall_left (hK : K.Lawful) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Γ (instrSrc (τ := Ty α) f))
    (a : Symbol (Γ.snoc A) (instrSrc (τ := Ty α) g))
    (l : TestTree Φ ((Γ.snoc A).snoc (instrTrg (τ := Ty α) g))
      (((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)).snoc A))
    (r : TestTree Φ ((Γ.snoc A).snoc (instrTrg (τ := Ty α) g))
      (((Γ.snoc A).snoc (instrTrg (τ := Ty α) g)).snoc B))
    (Fl : l.LFill K) (Fr : r.LFill K) {v : Tm Empty Φ (n + 1)} (tv : HasType Φ Γ₀ (Γ.snoc B) v C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) ((stepKit pe KO K).term ⟨g, a,
        .node ⟨f, (arg.rename (BoundCtx.Renaming.succ Γ A)).rename
          (BoundCtx.Renaming.succ (Γ.snoc A) (instrTrg (τ := Ty α) g))⟩ htrg l r, (Fl, Fr)⟩) v)
      (.case (.op f arg.term) ((stepKit pe KO K).term ⟨g, a,
        l.mapKeys (BoundCtx.Renaming.id _),
        l.mapLF K (BoundCtx.Renaming.id _) (recallRen (Γ := (Γ.snoc A).snoc (instrTrg (τ := Ty α) g))
          (X := A) 1 rfl) Fl⟩) v) C :=
  RecallProofs.step_recall_left hK hf htrg arg a l r Fl Fr tv

/-- **A request step recalls the enclosing key, `inr` side.** -/
theorem step_recall_right (hK : K.Lawful) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Γ (instrSrc (τ := Ty α) f))
    (a : Symbol (Γ.snoc B) (instrSrc (τ := Ty α) g))
    (l : TestTree Φ ((Γ.snoc B).snoc (instrTrg (τ := Ty α) g))
      (((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)).snoc A))
    (r : TestTree Φ ((Γ.snoc B).snoc (instrTrg (τ := Ty α) g))
      (((Γ.snoc B).snoc (instrTrg (τ := Ty α) g)).snoc B))
    (Fl : l.LFill K) (Fr : r.LFill K) {w : Tm Empty Φ (n + 1)} (tw : HasType Φ Γ₀ (Γ.snoc A) w C) :
    Equiv pe Γ₀ Γ
      (.case (.op f arg.term) w ((stepKit pe KO K).term ⟨g, a,
        .node ⟨f, (arg.rename (BoundCtx.Renaming.succ Γ B)).rename
          (BoundCtx.Renaming.succ (Γ.snoc B) (instrTrg (τ := Ty α) g))⟩ htrg l r, (Fl, Fr)⟩))
      (.case (.op f arg.term) w ((stepKit pe KO K).term ⟨g, a,
        r.mapKeys (BoundCtx.Renaming.id _),
        r.mapLF K (BoundCtx.Renaming.id _) (recallRen (Γ := (Γ.snoc B).snoc (instrTrg (τ := Ty α) g))
          (X := B) 1 rfl) Fr⟩)) C :=
  RecallProofs.step_recall_right hK hf htrg arg a l r Fl Fr tw

/-- The specialized step stays `ok`, `inl` side. -/
theorem step_recall_ok_left (hK : K.Lawful) {Γ' : BoundCtx (Ty α) n} (g : Φ)
    (a : Symbol Γ' (instrSrc (τ := Ty α) g)) (k : Query Φ (Γ'.snoc (instrTrg (τ := Ty α) g)))
    (htrg : instrTrg (τ := Ty α) k.op = .coprod A B)
    (l : TestTree Φ (Γ'.snoc (instrTrg (τ := Ty α) g)) ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc A))
    (r : TestTree Φ (Γ'.snoc (instrTrg (τ := Ty α) g)) ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc B))
    (Fl : l.LFill K) (Fr : r.LFill K)
    (V : BoundCtx.Renaming ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc A) (Γ'.snoc (instrTrg (τ := Ty α) g)))
    (h : (stepKit pe KO K).ok (⟨g, a, .node k htrg l r, (Fl, Fr)⟩ : ReqStep K Γ')) :
    (stepKit pe KO K).ok
      (⟨g, a, l.mapKeys (BoundCtx.Renaming.id _), l.mapLF K (BoundCtx.Renaming.id _) V Fl⟩ :
        ReqStep K Γ') :=
  RecallProofs.step_recall_ok_left hK g a k htrg l r Fl Fr V h

/-- The specialized step stays `ok`, `inr` side. -/
theorem step_recall_ok_right (hK : K.Lawful) {Γ' : BoundCtx (Ty α) n} (g : Φ)
    (a : Symbol Γ' (instrSrc (τ := Ty α) g)) (k : Query Φ (Γ'.snoc (instrTrg (τ := Ty α) g)))
    (htrg : instrTrg (τ := Ty α) k.op = .coprod A B)
    (l : TestTree Φ (Γ'.snoc (instrTrg (τ := Ty α) g)) ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc A))
    (r : TestTree Φ (Γ'.snoc (instrTrg (τ := Ty α) g)) ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc B))
    (Fl : l.LFill K) (Fr : r.LFill K)
    (V : BoundCtx.Renaming ((Γ'.snoc (instrTrg (τ := Ty α) g)).snoc B) (Γ'.snoc (instrTrg (τ := Ty α) g)))
    (h : (stepKit pe KO K).ok (⟨g, a, .node k htrg l r, (Fl, Fr)⟩ : ReqStep K Γ')) :
    (stepKit pe KO K).ok
      (⟨g, a, r.mapKeys (BoundCtx.Renaming.id _), r.mapLF K (BoundCtx.Renaming.id _) V Fr⟩ :
        ReqStep K Γ') :=
  RecallProofs.step_recall_ok_right hK g a k htrg l r Fl Fr V h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
