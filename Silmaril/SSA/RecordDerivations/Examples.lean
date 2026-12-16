module

public import Silmaril.SSA.RecordDerivations.Thms
public import Silmaril.SSA.RecordBasis.Example.Thms

/-!
# Public clients of the refined SSA record rules

Examples for Neel Krishnaswami's standard heap. The first uses the two
domains in `RecordBasis.Example.no_selector`. The others hide an address used in a
jump and allow cuts in the body of a recursive handler.
-/

public noncomputable section
namespace SSA.RecordDerivations.Example
open SSA.Std Ref BasePreservation.Escape BaseStructure

private abbrev X (Γ : Ctx sig) := LTyR.arr (I := model ℕ) (Γ := Γ) Addr .top .none

/-- Pass control to the original exit or recur on the same address. -/
private abbrev round (Γ : Ctx sig) : RTm (model ℕ) Γ (.prod (.arr Addr) (.arr Addr)) (.lab (.arr Addr)) :=
  .lam (RTm.choice (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z)))

private abbrev loop (Γ : Ctx sig) := RTm.fix .stoup (round Γ)

private theorem jump {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model ℕ) Γ l} {P : Assn (model ℕ) Γ}
    {t : RTm (model ℕ) Γ l (.lab (.arr Addr))} {v : Tm sig .pure Γ Addr}
    (d : Proven (.lab .part L t (X Γ))) : Proven (.reg .part L (.app t v) P Fx.none) :=
  (Der.app (ε := Fx.none) d v (Fx.le_refl _)).conseq (fun _ _ _ => trivial)

private theorem round_typed (Γ : Ctx sig) : Proven (.lab .part ((X Γ).prod (X Γ)) (round Γ) (X Γ)) :=
  .lam (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none) (.subEffectReg (.inhale
    (.case (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none) (ε' := Fx.none)
      (jump (.fst .stoup)) (jump (.snd .stoup)))) (Fx.le_none _))

private theorem loop_typed (Γ : Ctx sig) : Proven (.lab .part (X Γ) (loop Γ) (X Γ)) :=
  .fix .stoup (round_typed Γ)

private abbrev long := RTm.lam (.app (loop []).wk (.var .z))

private theorem long_typed : Proven (.lab .part (X []) long (X [])) :=
  .lam (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none) (.app (loop_typed [Addr]) (.var .z) (Fx.le_refl _))

private abbrev arrow (n : ℕ) := LTyR.arr Addr (RecordBasis.Example.cell n) .none
private theorem restrict (n : ℕ) : SubD (X []) (arrow n) :=
  .arr (fun _ _ _ => trivial) (Fx.le_refl _)

private theorem compare (n : ℕ) : Outer RecordRule (.eqLab (X []) long (loop []) (arrow n)) :=
  Outer.step (.arrEta (.lab (long_typed.subLab (restrict n)))
    (.lab ((loop_typed []).subLab (restrict n)))) trivial

private abbrev wrapped (t : RTm (model ℕ) [] (.arr Addr) (.lab (.arr Addr))) := RTm.fst (.pair t .top)

private theorem unwrap {t : RTm (model ℕ) [] (.arr Addr) (.lab (.arr Addr))}
    (h : Proven (.lab .part (X []) t (X []))) (n : ℕ) :
    Outer RecordRule (.eqLab (X []) (wrapped t) t (arrow n)) :=
  let d := h.subLab (restrict n)
  Outer.step (.andBeta1 (.lab (.fst (.pair d .top))) (.lab d)) trivial

private theorem inside (n : ℕ) :
    Outer RecordRule (.eqLab (X []) (wrapped long) (wrapped (loop [])) (arrow n)) :=
  Outer.step (.congFst (Outer.step (.congPair (compare n)
    (Outer.step (.reflLab (.lab .top)) trivial)) trivial)) trivial

/-- The first proof projects before η. The second projects after η.
The actual middle labels differ on the two domains. -/
example : Proven (.eqLab (X []) (wrapped long) (loop []) ((arrow 0).meet (arrow 1))) :=
  meet_record (Outer.step (.transLab (unwrap long_typed 0) (compare 0)) trivial)
    (Outer.step (.transLab (inside 1) (unwrap (loop_typed []) 1)) trivial)

private abbrev payload : RTm (model ℕ) [] (.arr Addr) (.lab (.arr Addr)) :=
  .lam (.app .stoup (.var .z))

private abbrev witness : RTm (model ℕ) [Addr] (.arr Addr) (.lab (.arr Addr)) :=
  .lam (.app .stoup (.var (.s .z)))

private abbrev diagonal : LTyR (model ℕ) [Addr] (.arr Addr) :=
  .arr Addr (Assn.eqTop (.var .z)) .none

private theorem at_payload :
    Proven (.eqReg (X [Addr, Addr]) (.app .stoup (.var .z)) (.app .stoup (.var (.s .z)))
      (Assn.eqTop (Γ := [Addr]) (.var .z))) := by
  simpa [RTm.subst₁, RTm.subst, Tm.subst, Subst.cons, Proven] using
    (Der.rewrite (P := Assn.eqTop (I := model ℕ) (Γ := [Addr]) (.var .z))
      (v := .var .z) (w := .var (.s .z)) (.app .stoup (.var .z))
      (fun γ ⟨_, h⟩ => by simpa [Assn.eqTop, Assn.pure, Model.val, Model.var] using h) (jump .stoup) (jump .stoup))

private theorem left : Outer RecordRule (.eqLab (X []).wk payload.wk witness diagonal) :=
  Outer.step (.congLam (.eqReg at_payload)) trivial

private theorem project_payload : Outer RecordRule (.eqLab (X []).wk payload.wk .stoup diagonal) :=
  Outer.step (Step.arrEta (t := .stoup) (Outer.lab (.lam (𝓔 := HeapTypicality.effects ℕ) (ε := Fx.none) (jump .stoup)))
    (Outer.lab (.subLab .stoup (.arr (fun _ _ _ => trivial) (Fx.le_refl _))))) trivial

private theorem right : Outer RecordRule (.eqLab (X []).wk witness .stoup diagonal) :=
  Outer.step (.transLab (Outer.step (.symmLab left) trivial) project_payload) trivial

/-- The middle handler jumps with the hidden address. Every address satisfies
the existential entry, since the payload itself can serve as witness. -/
example : Proven (.eqLab (X []) payload .stoup diagonal.ex) :=
  ex_record (Outer.step (.transLab left right) trivial)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy} {A Y : sig.Ty}
    {L : LTyR (model N) Γ l} {K : LTyR (model N) (Y :: Γ) k}
    {B : LTyR (model N) (Y :: Γ) (.arr A)}
    {t u : RTm (model N) Γ l (.lab k)}
    {r s : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
    {m : RTm (model N) (Y :: Γ) (.prod k (.arr A)) (.lab (.arr A))}

/-- Neither the recursive interface nor the middle handler has to omit the witness. -/
example (e : Scoped (.eqLab L.wk t.wk u.wk K))
    (a : Outer RecordRule (.eqLab (.prod K B) r.wk m B))
    (b : Outer RecordRule (.eqLab (.prod K B) m s.wk B)) :
    Proven (.eqLab L (.fix t r) (.fix u s) B.ex) :=
  ex (.eqLab (X := Scoped) (by unfold NoCut; decide)
    (.congFix e (.record (Outer.step (.transLab a b) trivial))) (fun _ h => h))

/-- Compose independent cuts after a producer with different interfaces
in the two proofs. Neither comparison shifts the region or label proofs. -/
example {j : sig.LTy} {f g : RTm (model N) Γ k (.lab j)}
    {D E : LTyR (model N) Γ k} {M V : LTyR (model N) Γ j}
    (a : Outer Direct (.eqLab L t u D)) (b : Outer Direct (.eqLab L t u E))
    (c : Outer RecordRule (.eqLab D f g M)) (d : Outer RecordRule (.eqLab E f g V)) :
    Proven (.eqLab L (.slet t f) (.slet u g) (M.meet V)) :=
  (meet a b).congSletLab (join_record c d)

end SSA.RecordDerivations.Example
