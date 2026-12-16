module

public import Silmaril.SSA.FiniteFeedback.Defs

/-!
# Finite iteration of Neel Krishnaswami's concurrent simulation square

New proofs for *ssa-v2* §§4.6 and 4.14. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.FiniteFeedback.Proofs

open Nom Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k j j' : S.LTy}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {J : LTyR T.parts Γ j} {J' : LTyR T.parts Γ j'}
  {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k j) (.lab j)}
  {t' : CTm T Γ (.prod k j') (.lab j')} {h : CTm T Γ j' (.lab j)}

private theorem pair_den (a : CTm T Γ l (.lab k)) (b : CTm T Γ l (.lab j)) (γ : I.env Γ) :
    (CTm.pair a b).den γ = Sum.elim (a.den γ) (b.den γ) := by
  funext z
  cases z <;> rfl

/-- Include the exit code in a round while retaining the distinction
between a final result on the left and a recursive entry on the right. -/
@[expose] def closed (s : CTm T Γ l (.lab k)) (t : CTm T Γ (.prod k j) (.lab j)) :
    CTm T Γ (.prod l j) (.lab j) :=
  .slet (.pair (.slet (.fst .stoup) s) (.snd .stoup)) t

theorem fix_den (γ : I.env Γ) :
    (CTm.fix s t).den γ = Tree.dagger ((closed s t).den γ) := by
  funext e
  change Tree.bind (Tree.dagger (t.den γ) e) (s.den γ) = _
  rw [Tree.dagger_bind]
  change _ = Tree.dagger (fun x => Tree.bind (t.den γ x)
    ((CTm.pair (CTm.slet (.fst .stoup) s) (.snd .stoup) :
      CTm T Γ (.prod l j) (.lab (.prod k j))).den γ)) e
  rw [pair_den]
  rfl

theorem unroll_den (d : CTm T Γ l (.lab j)) (n : ℕ) (γ : I.env Γ) :
    (unroll s t d n).den γ = Tree.cutOff ((closed s t).den γ) (d.den γ) n := by
  induction n with
  | zero =>
    funext e
    exact (Tree.ret_bind (.inr e) (Sum.elim Tree.ret (d.den γ))).symm
  | succ n ih =>
    funext e
    rw [Tree.cutOff_succ, ← ih]
    change Tree.bind (t.den γ e) ((CTm.pair s (unroll s t d n)).den γ) =
      Tree.bind (Tree.bind (t.den γ e) _) _
    rw [Tree.bind_assoc]
    apply congrArg (Tree.bind (t.den γ e))
    funext z
    cases z with
    | inl x =>
      change s.den γ x = Tree.bind (Tree.bind (s.den γ x) fun y => Tree.ret (Sum.inl y)) _
      simp only [Tree.bind_assoc, Tree.ret_bind, Sum.elim_inl, Tree.bind_ret]
    | inr x => exact (Tree.ret_bind (.inr x) (Sum.elim Tree.ret ((unroll s t d n).den γ))).symm

variable (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)

include hE hW

theorem unroll_valid (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    {d : CTm T Γ l (.lab j)} (hd : CValidLab L d J) (n : ℕ) : CValidLab L (unroll s t d n) J := by
  induction n with
  | zero => exact hd
  | succ _ ih => exact CValidLab.slet hE hW (hs.pair ih) ht

theorem unroll_square {A : EqSem T} (hs : CValidLab L s K) (ht : CValidLab (.prod K J) t J)
    (ht' : CValidLab (.prod K J') t' J') (hh : CValidLab J' h J)
    (square : CEqLab A (.prod K J')
      (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t) (.slet t' h) J)
    {d : CTm T Γ l (.lab j')} (hd : CValidLab L d J') (n : ℕ) :
    CEqLab A L (unroll s t (.slet d h) n) (.slet (unroll s t' d n) h) J := by
  induction n with
  | zero => exact CEqLab.refl hE hW (CValidLab.slet hE hW hd hh)
  | succ n ih =>
    let v := unroll s t' d n
    have sv : CValidLab L (.pair s v) (.prod K J') := hs.pair (unroll_valid hE hW hs ht' hd n)
    have r := ((CEqLab.refl hE hW hs).pair ih).slet (CEqLab.refl hE hW ht)
    have mid := (CEqLab.refl hE hW sv).slet square
    refine r.trans ?_
    intro γ e p hp D hD hP
    have m := mid γ e p hp D hD hP
    have comp : (CTm.slet (.pair s v)
        (.slet (.pair (.fst .stoup) (.slet (.snd .stoup) h)) t)).den γ e =
        (CTm.slet (.pair s (.slet v h)) t).den γ e := by
      change Tree.bind (Tree.bind (t.den γ e) _) _ = Tree.bind (t.den γ e) _
      rw [Tree.bind_assoc]
      apply congrArg (Tree.bind (t.den γ e))
      funext z
      cases z with
      | inl y => exact Tree.ret_bind (.inl y) ((CTm.pair s v).den γ)
      | inr x =>
        change Tree.bind (Tree.bind (h.den γ x) fun y => Tree.ret (Sum.inr y)) _ =
          Tree.bind (h.den γ x) (v.den γ)
        simp only [Tree.bind_assoc, Tree.ret_bind]
        rfl
    rw [comp, CTm.den_slet_assoc] at m
    exact m

end SSA.FiniteFeedback.Proofs
