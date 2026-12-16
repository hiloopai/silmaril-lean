module

public import Silmaril.SSA.LexicalReflection.Feedback.Defs
import Silmaril.Proofs.SSA.LexicalReflection.Feedback

/-! Multi-exit sequencing and the derived laws of unary feedback. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations

variable {S : Sig} {Γ Δ K L : Ctx S} {A B C : S.Ty}

theorem branch_paper {k : Rgn S (A :: Γ) L} {l : Rgn S (B :: Γ) L}
    (hk : IsPaper k) (hl : IsPaper l) : IsPaper (branch k l) :=
  Proofs.branch_paper hk hl

theorem branch_congr {k k' : Rgn S (A :: Γ) L} {l l' : Rgn S (B :: Γ) L}
    (h : RegionEq k k') (e : RegionEq l l') : RegionEq (branch k l) (branch k' l') :=
  Proofs.branch_congr h e

theorem branch_ren (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L) (ρ : Ren Γ Δ) :
    (branch k l).ren ρ.lift = branch (k.ren ρ.lift) (l.ren ρ.lift) :=
  Proofs.branch_ren k l ρ

theorem branch_lren (k : Rgn S (A :: Γ) K) (l : Rgn S (B :: Γ) K) (κ : Ren K L) :
    (branch k l).lren κ = branch (k.lren κ) (l.lren κ) :=
  Proofs.branch_lren k l κ

theorem branch_subst₁ (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L)
    (v : Tm S .pure Γ (.sum A B)) : (branch k l).subst₁ v = .case v k l :=
  Proofs.branch_subst₁ k l v

theorem branch_lsubst (k : Rgn S (A :: Γ) K) (l : Rgn S (B :: Γ) K) (f : LSubst S Γ K L) :
    (branch k l).lsubst f.wk = branch (k.lsubst f.wk) (l.lsubst f.wk) :=
  Proofs.branch_lsubst k l f

theorem route_lsubst (f : LSubst S Γ [A, B] L) :
    (route B A).lsubst f.wk = branch (f (.s .z)) (f .z) :=
  Proofs.route_lsubst f

theorem bind_branch (k : Rgn S (A :: Γ) [C]) (l : Rgn S (B :: Γ) [C]) (m : Rgn S (C :: Γ) L) :
    bindR (branch k l) (m.ren Ren.wk.lift) =
      branch (bindR k (m.ren Ren.wk.lift)) (bindR l (m.ren Ren.wk.lift)) :=
  Proofs.bind_branch k l m

theorem inject_left (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L)
    (hk : IsPaper k) (hl : IsPaper l) :
    RegionEq (bindR (ret (.inl (.var .z))) ((branch k l).ren Ren.wk.lift)) k :=
  Proofs.inject_left k l hk hl

theorem inject_right (k : Rgn S (A :: Γ) L) (l : Rgn S (B :: Γ) L)
    (hk : IsPaper k) (hl : IsPaper l) :
    RegionEq (bindR (ret (.inr (.var .z))) ((branch k l).ren Ren.wk.lift)) l :=
  Proofs.inject_right k l hk hl

theorem loop_lsubst (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: K)) (f : LSubst S Γ K L) :
    (loop r s).lsubst f = loop r (s.lsubst (f.up [A]).wk) :=
  Proofs.loop_lsubst r s f

theorem call_paper (s : Rgn S (A :: Γ) (A :: L)) (hs : IsPaper s) : IsPaper (call s) :=
  Proofs.call_paper s hs

theorem one_wk (s : Rgn S (A :: Γ) (A :: L)) :
    LSubst.wk (B := B) (Blocks.one s) = Blocks.one (s.ren Ren.wk.lift) :=
  Proofs.one_wk s

theorem wh_replace (r : Rgn S Γ (A :: L)) (s : Rgn S (A :: Γ) (A :: L))
    (hr : IsPaper r) (hs : IsPaper s) :
    RegionEq (.wh [A] r (Blocks.one s)) (r.lsubst (replace (call s))) :=
  Proofs.wh_replace r s hr hs

theorem loop_bind (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L))
    (hr : IsPaper r) (hs : IsPaper s) : RegionEq (loop r s) (bindR r (call s)) :=
  Proofs.loop_bind r s hr hs

theorem call_unfold (s : Rgn S (A :: Γ) (A :: L)) (hs : IsPaper s) :
    RegionEq (call s) (s.lsubst (replace (call (s.ren Ren.wk.lift)))) :=
  Proofs.call_unfold s hs

theorem loop_paper (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: L))
    (hr : IsPaper r) (hs : IsPaper s) : IsPaper (loop r s) :=
  Proofs.loop_paper r s hr hs

theorem loop_diagonal (r : Rgn S Γ [A]) (s : Rgn S (A :: Γ) (A :: A :: L))
    (hr : IsPaper r) (hs : IsPaper s) :
    RegionEq (loop r (call s)) (loop r (s.lren (Ren.contr [A]))) :=
  Proofs.loop_diagonal r s hr hs

theorem redirect (r : Rgn S Γ (A :: L)) (v : Tm S .pure (A :: Γ) B) (hr : IsPaper r) :
    RegionEq (.wh [A] (r.lren Ren.wk.lift) (Blocks.one (.br (.s .z) v)))
      (r.lsubst (LSubst.ext [B] (single (.br .z v)))) :=
  Proofs.redirect r v hr

/-- Change state through a pure map. The commutation premise is itself
a paper derivation, with the new state substituted on the left. -/
theorem loop_uniform (v : Tm S .pure (A :: Γ) B)
    (s : Rgn S (B :: Γ) (B :: L)) (t : Rgn S (A :: Γ) (A :: L)) (r : Rgn S Γ [A])
    (hs : IsPaper s) (ht : IsPaper t) (hr : IsPaper r)
    (h : RegionEq ((s.ren Ren.wk.lift).subst₁ v)
      (t.lsubst (LSubst.ext [B] (single (.br .z (v.ren Ren.wk.lift)))))) :
    RegionEq (loop (bindR r (ret v)) s) (loop r t) :=
  Proofs.loop_uniform v s t r hs ht hr h

end SSA.LexicalReflection
