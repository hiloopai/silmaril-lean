module

public import Silmaril.SSA.Krishnaswami599.Sig.ETm.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ThrSig.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/ToLab.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# Erased terms as terms of λ_lab (notes/concurrent/bridge.md 2.2)

The seven thread formers of the erased language are derived forms of λ_lab over the signature with
the eight thread operations:

```
let a = fork (k'. c); r    let b = fork(); case b {ιl a. r;  ιr _. let k' = (λ_. let z = stop(); abort z); c}
join v; r                  let _ = join(v); r            and the same for detach, acquire, release, destroy
let ℓ = newlock; r         let ℓ = newlock(); r
```

* `ETm.stopLbl`: the label term `λ_. let z = stop(); abort z`.
* `ETm.toLab`: the translation.  It keeps each former of λ_lab; a value is lifted (`Tm.lift`).
-/

@[expose] public section

namespace SSA

namespace ETm

variable {S : Sig} {tid lck : S.Base}

/-- The label term that stops its thread: `λ_. let z = stop(); abort z`. -/
def stopLbl {Γ : Ctx S} {L : S.LTy} : LTm (S.withThr tid lck) Γ L (.lab (.arr .unit)) :=
  .lam (.op (S := S.withThr tid lck) (.inr .stop) .unit (.abort (.var .z)))

/-- **The translation of an erased term to a term of λ_lab** over the signature with the thread
operations. -/
def toLab : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → ETm S tid lck Γ L P →
    LTm (S.withThr tid lck) Γ L P
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst t.toLab
  | _, _, _, .snd t => .snd t.toLab
  | _, _, _, .pair t s => .pair t.toLab s.toLab
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam r.toLab
  | _, _, _, .fix s t => .fix s.toLab t.toLab
  | _, _, _, .app t v => .app t.toLab v.lift
  | _, _, _, .let_ v r => .let_ v.lift r.toLab
  | _, _, _, .op f v r => .op (S := S.withThr tid lck) (.inl f) v.lift r.toLab
  | _, _, _, .letpair v r => .letpair v.lift r.toLab
  | _, _, _, .case v r₁ r₂ => .case v.lift r₁.toLab r₂.toLab
  | _, _, _, .abort v => .abort v.lift
  | _, _, _, .slet t u => .slet t.toLab u.toLab
  | _, _, _, .fork c r =>
      .op (S := S.withThr tid lck) (.inr .fork) .unit
        (.case (.var .z) r.toLab.wk₁ (.slet stopLbl c.toLab.wk.wk))
  | _, _, _, .join v r => .op (S := S.withThr tid lck) (.inr .join) v.lift r.toLab.wk
  | _, _, _, .detach v r => .op (S := S.withThr tid lck) (.inr .detach) v.lift r.toLab.wk
  | _, _, _, .newlock r => .op (S := S.withThr tid lck) (.inr .newlock) .unit r.toLab
  | _, _, _, .acquire v r => .op (S := S.withThr tid lck) (.inr .acquire) v.lift r.toLab.wk
  | _, _, _, .release v r => .op (S := S.withThr tid lck) (.inr .release) v.lift r.toLab.wk
  | _, _, _, .destroy v r => .op (S := S.withThr tid lck) (.inr .destroy) v.lift r.toLab.wk

end ETm

end SSA
