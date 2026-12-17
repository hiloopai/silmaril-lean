module

public import Silmaril.SSA.LoopConversion.Factor.Defs

/-! Rolling the least fixed point and cancelling round trips. -/

public section
universe u
namespace SSA.LoopConversion.Proofs
open Machine

section Trees

variable {S : ActSig.{u}} {X Y Z : Type u}

theorem slide (m : X → Tree S.R Z) (b : Z → Tree S.R (Y ⊕ X)) (x : X) :
    Tree.dagger (fun a => Tree.bind (m a) b) x =
      Tree.bind (m x) (Tree.dagger fun z => Tree.bind (b z) (hat m)) := by
  let t a := Tree.bind (m a) b
  let u z := Tree.bind (b z) (hat m)
  let f (k : Z → Tree S.R Y) a := Tree.bind (m a) k
  let g (k : X → Tree S.R Y) z := Tree.bind (b z) (Sum.elim Tree.ret k)
  have left k a : Tree.dagF t k a = f (g k) a := Tree.bind_assoc _ _ _
  have right k z : Tree.dagF u k z = g (f k) z := by
    change Tree.bind (Tree.bind (b z) (hat m)) (Sum.elim Tree.ret k) = _
    rw [Tree.bind_assoc]
    unfold g
    congr 1
    funext w
    cases w <;> simp [hat, f, Tree.bind_assoc, Tree.ret_bind]
  have lt : Tree.dagger t = f (g (Tree.dagger t)) :=
    funext fun a => (Tree.dagger_fix _ _).trans (left _ a)
  have rt : Tree.dagger u = g (f (Tree.dagger u)) :=
    funext fun z => (Tree.dagger_fix _ _).trans (right _ z)
  change Tree.dagger t x = f (Tree.dagger u) x
  apply le_antisymm
  · apply Tree.dagger_le
    intro a
    rw [left, ← rt]
  · rw [lt]
    apply Tree.bind_mono_right
    apply Tree.dagger_le
    intro z
    rw [right, ← lt]
end Trees

namespace Labels
open SSA.LoopConversion.Labels
open Nom SepAlg Designated.SC Designated.Ref
open scoped ProdAlg
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable {E : EqSem T} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ m} {J' : LTyR T.parts Γ m'}
  {e : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
  {t : CTm T Γ ξ (.prod k m) (.lab m)} {u : CTm T Γ ξ (.prod k m') (.lab m')}
  {b : CTm T Γ ξ (.prod k m) (.lab m')} {p : CTm T Γ ξ m (.lab m')}

private theorem edge_den (γ : I.env Γ) :
    (edge (k := k) h).den γ = hat (Y := I.lab k) (h.den γ) := by
  funext w
  cases w with
  | inl _ => rfl
  | inr x => exact CTm.den_ssubst_lab _ _ γ x

theorem slide_den (γ : I.env Γ) :
    (CTm.fix e (h.ssubst b)).den γ = (h.ssubst (.fix e (b.ssubst (edge h)))).den γ := by
  have L : (h.ssubst b).den γ = fun x => Tree.bind (h.den γ x) (b.den γ) :=
    funext fun x => CTm.den_ssubst_lab _ _ γ x
  have R : (b.ssubst (edge h)).den γ = fun x => Tree.bind (b.den γ x) (hat (h.den γ)) :=
    funext fun x => by rw [CTm.den_ssubst_lab, edge_den]
  funext x
  rw [CTm.den_ssubst_lab]
  change Tree.bind (Tree.dagger ((h.ssubst b).den γ) x) (e.den γ) =
    Tree.bind (h.den γ x) (fun z => Tree.bind (Tree.dagger ((b.ssubst (edge h)).den γ) z) (e.den γ))
  rw [L, R, slide, Tree.bind_assoc]

private theorem comp {c c' : CTm T Γ ξ l (.lab k)} {a a' : CTm T Γ ξ k (.lab m)}
    (f : CEqLab E K a a' J) (g : CEqLab E L c c' K) : CEqLab E L (a.ssubst c) (a'.ssubst c') J := by
  intro γ x q hq D hn hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  exact g.slet f γ x q hq D hn hp

variable (he : I.mach.Equivariant) (hw : NomSepAlg.W1 A W)
include he hw

theorem factored (ve : CValidLab L e K) (vh : CValidLab J' h J)
    (fst : CEqLab E (.prod K J) t (h.ssubst b) J)
    (snd : CEqLab E (.prod K J') (b.ssubst (edge h)) u J') :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J := by
  have ex : CEqLab E L e e K := CEqLab.refl he hw ve
  have start := comp (CEqLab.refl he hw vh) (ex.fix snd)
  intro γ x q hq D hn hp
  have L := ex.fix fst γ x q hq D hn hp
  rw [slide_den] at L
  exact L.trans (start γ x q hq D hn hp)

private theorem cancel {r : CTm T Γ ξ l (.lab m)} (vr : CValidLab L r J)
    (back : CEqLab E J (h.ssubst p) .stoup J) :
    CEqLab E L (h.ssubst (p.ssubst r)) r J := by
  have eq := comp back (CEqLab.refl he hw vr)
  intro γ x q hq D hn hp
  have rel := eq γ x q hq D hn hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc] at rel
  change RelAt E L γ D _ (Tree.bind (Tree.ret x) (r.den γ)) q at rel
  rw [Tree.ret_bind] at rel
  rw [CTm.den_ssubst_lab]
  have aux : (p.ssubst r).den γ = fun z => Tree.bind (p.den γ z) (r.den γ) :=
    funext fun _ => CTm.den_ssubst_lab _ _ _ _
  rw [aux]
  exact rel

theorem reversible (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
    (vu : CValidLab (.prod K J') u J') (vh : CValidLab J' h J) (vp : CValidLab J p J')
    (old : CEqLab E J (h.ssubst p) .stoup J) (new : CEqLab E J' (p.ssubst h) .stoup J')
    (sq : UniformDer.Square E K J J' t u h) :
    CEqLab E L (.fix e t) (h.ssubst (.fix e u)) J := by
  refine factored he hw ve vh (cancel he hw vt old).symm ?_
  have eq := (comp (CEqLab.refl he hw vp) sq).trans (cancel he hw vu new)
  intro γ x q hq D hn hp
  have rel := eq γ x q hq D hn hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab, Tree.bind_assoc]
  rw [CTm.den_ssubst_lab] at rel
  have aux : (t.ssubst (edge h)).den γ = fun z => Tree.bind (t.den γ z) ((edge h).den γ) :=
    funext fun _ => CTm.den_ssubst_lab _ _ _ _
  change RelAt E _ γ D (Tree.bind (p.den γ x) ((t.ssubst (edge h)).den γ)) _ q at rel
  rw [aux] at rel
  exact rel

theorem wrap (ve : CValidLab L e K) (vt : CValidLab (.prod K J) t J)
    (vh : CValidLab J' h J) (vp : CValidLab J p J')
    (old : CEqLab E J (h.ssubst p) .stoup J) :
    CEqLab E L (.fix e t) (h.ssubst (.fix e ((p.ssubst t).ssubst (edge h)))) J := by
  refine factored he hw ve vh (cancel he hw vt old).symm ?_
  have idK : CEqLab (ξ := ξ) E (.prod K J') .stoup .stoup (.prod K J') :=
    CEqLab.refl he hw (SafeRel.ValidLab.stoup (R := scPart T) scPart_ret _)
  exact comp (comp (CEqLab.refl he hw vp) (CEqLab.refl he hw vt))
    (idK.fst.pair (comp (CEqLab.refl he hw vh) idK.snd))

end Labels
end SSA.LoopConversion.Proofs
