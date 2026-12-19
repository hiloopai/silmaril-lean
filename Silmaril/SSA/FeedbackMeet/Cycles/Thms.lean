module

public import Silmaril.SSA.FeedbackMeet.Cycles.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Complete
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Project
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Cut
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Empty
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Factor
import Silmaril.Proofs.SSA.FeedbackMeet.Cycles.Meet

/-! # Binary meet across an unguarded recursive component

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cycles

open Ref BaseRuleRepair
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}
section
variable {L : LTyR I Γ l} {K : LTyR I Γ j} {B M V D : LTyR I Γ k}
    {s : RTm I Γ l (.lab j)} {b c : RTm I Γ (.prod (.prod j (.prod k k)) k) (.lab k)}

/-- Every refined label can be partially typed at the empty record. -/
theorem unused (L : LTyR I Γ l) (x : RTm I Γ l (.lab k)) :
    Der Sg E (.lab .part L x (empty I Γ k)) :=
  Proofs.unused L x

/-- Any two labels are derivably equal on the empty record. No weakening hypothesis is needed. -/
theorem silent (L : LTyR I Γ l) (x y : RTm I Γ l (.lab k)) :
    Der Sg E (.eqLab L x y (empty I Γ k)) :=
  Proofs.silent L x y

/-- Restore the original recursive interface. -/
theorem tying (d : Der Sg E (.lab .part ((K.prod (B.prod B)).prod B) b B)) :
    Der Sg E (.lab .part (K.prod B) (tie b) B) :=
  Proofs.tying d

/-- Expose two exits as parameters of a residual loop. Recursive calls may continue forever. -/
theorem factor (a : Der Sg E (.lab .part L s K))
    (d : Der Sg E (.lab .part ((K.prod (B.prod B)).prod B) b B)) :
    Der Sg E (.eqLab L (.fix s (tie b)) (inner s (.fix s (tie b)) (.fix s (tie b)) b) B) :=
  Proofs.factor a d

/-- Cut through a third loop with one exit to each endpoint. The residual
comparison uses D for local recursion and M and V for the two external calls. -/
theorem across (ds : Der Sg E (.lab .part L s K))
    (p : Der Sg E (.lab .part (full K B) b (B.set .none)))
    (q : Der Sg E (.lab .part (full K B) c (B.set .none)))
    (i : Inside D B) (im : Inside M B) (iv : Inside V B)
    (shared : TypedEquation Sg E (inputs K M V D) b c D)
    (m : Der Sg E (.eqLab L (.fix s (tie b)) (.fix s (tie c)) M))
    (n : Der Sg E (.eqLab L (.fix s (tie b)) (.fix s (tie c)) V)) :
    let x := RTm.fix s (tie b)
    let y := RTm.fix s (tie c)
    TypedEquation Sg E L x (inner s x y b) D ∧ TypedEquation Sg E L (inner s x y b) y D :=
  Proofs.across ds p q i im iv shared m n
end

section
variable {L : LTyR I Γ l} {K : LTyR I Γ j} {s : RTm I Γ l (.lab j)}
    {d z : S.LTy} {b : RTm I Γ (exits j d z) (.lab d)}
    {u v : RTm I Γ (exits j d z) (.lab z)} {P Q : LTyR I Γ d} {U T : LTyR I Γ z}

/-- Close an entire component by recursion. The open rounds need only
share b. The two premise equations can have unrelated proofs. -/
theorem component (a : Der Sg E (.lab .part L s K))
    {B M V : LTyR I Γ (.prod d z)} (im : Inside M B) (iv : Inside V B) (i : Inside (focus P z) B)
    (x : Der Sg E (.lab .part (full K B) (.pair b u) (B.set .none)))
    (y : Der Sg E (.lab .part (full K B) (.pair b v) (B.set .none)))
    (body : Der Sg E (.lab .part (inputs K M V (focus P z)) b (P.set .none)))
    (m : Der Sg E (.eqLab L (program s b u) (program s b v) M))
    (n : Der Sg E (.eqLab L (program s b u) (program s b v) V)) :
    TypedEquation Sg E L (program s b u) (program s b v) (focus P z) :=
  Proofs.component a im iv i x y body m n

/-- Binary meet for two programs with a common recursive component.
Only the remaining entries need an observable cover. No termination,
effect side condition or bound on the number of visits is required. -/
theorem meet (a : Der Sg E (.lab .part L s K)) (h : BaseRecordEquality.Covered U T)
    (body : Der Sg E (.lab .part (inputs K (P.prod U) (Q.prod T) (focus (P.meet Q) z))
      b ((P.meet Q).set .none)))
    (p : Der Sg E (.lab .part (full K ((P.prod U).meet (Q.prod T))) u ((U.meet T).set .none)))
    (q : Der Sg E (.lab .part (full K ((P.prod U).meet (Q.prod T))) v ((U.meet T).set .none)))
    (m : Der Sg E (.eqLab L (program s b u) (program s b v) (P.prod U)))
    (n : Der Sg E (.eqLab L (program s b u) (program s b v) (Q.prod T))) :
    TypedEquation Sg E L (program s b u) (program s b v) ((P.prod U).meet (Q.prod T)) :=
  Proofs.meet a h body p q m n

end

variable {L : LTyR I Γ l} {K : LTyR I Γ j} {s : RTm I Γ l (.lab j)}
    {d z : S.LTy} {P Q : LTyR I Γ d} {U T : LTyR I Γ z}
    {r v : RTm I Γ (.prod j (.prod d z)) (.lab (.prod d z))}

/-- Combine a comparison of the first entries of the open rounds with
a comparison of the remaining entries of the complete loops. The two
groups can still jump to one another. -/
theorem complete (ds : Der Sg E (.lab .part L s K))
    (p : Der Sg E (.lab .part (K.prod ((P.prod U).set .none)) r ((P.prod U).set .none)))
    (q : Der Sg E (.lab .part (K.prod ((P.prod U).set .none)) v ((P.prod U).set .none)))
    (first : Der Sg E (.eqLab (K.prod ((P.prod U).set .none)) (.fst r) (.fst v) P))
    (rest : Der Sg E (.eqLab L (.snd (.fix s r)) (.snd (.fix s v)) U)) :
    TypedEquation Sg E L (.fix s r) (.fix s v) (P.prod U) :=
  Proofs.complete ds p q first rest

/-- Derive binary meet by comparing the open rounds only on the first
group of entries. The cut at the remaining entries is constructed from
the premise equations. The supplied programs need no extra call sites. -/
theorem project (ds : Der Sg E (.lab .part L s K)) (h : BaseRecordEquality.Covered U T)
    {B : LTyR I Γ (.prod d z)} (union : B = (P.prod U).meet (Q.prod T))
    (p : Der Sg E (.lab .part (K.prod (B.set .none)) r (B.set .none)))
    (q : Der Sg E (.lab .part (K.prod (B.set .none)) v (B.set .none)))
    (first : Der Sg E (.eqLab (K.prod (B.set .none)) (.fst r) (.fst v) (P.meet Q)))
    (m : Der Sg E (.eqLab L (.fix s r) (.fix s v) (P.prod U)))
    (n : Der Sg E (.eqLab L (.fix s r) (.fix s v) (Q.prod T))) :
    TypedEquation Sg E L (.fix s r) (.fix s v) ((P.prod U).meet (Q.prod T)) :=
  Proofs.project ds h union p q first m n

variable {f : RTm I Γ (.prod j (.prod d z)) (.lab d)}
    {g t : RTm I Γ (.prod j (.prod d z)) (.lab z)}

/-- Binary meet for a shared group of recursive handlers and a covered
group of arbitrary handlers. Only typings and the two original equations
are needed. There is no test on any cut, grade, or individual call. -/
theorem shared (ds : Der Sg E (.lab .part L s K)) (h : BaseRecordEquality.Covered U T)
    (a : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) f ((P.meet Q).set .none)))
    (b : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) g ((U.meet T).set .none)))
    (c : Der Sg E (.lab .part (K.prod (((P.prod U).meet (Q.prod T)).set .none)) t ((U.meet T).set .none)))
    (m : Der Sg E (.eqLab L (.fix s (.pair f g)) (.fix s (.pair f t)) (P.prod U)))
    (n : Der Sg E (.eqLab L (.fix s (.pair f g)) (.fix s (.pair f t)) (Q.prod T))) :
    TypedEquation Sg E L (.fix s (.pair f g)) (.fix s (.pair f t)) ((P.prod U).meet (Q.prod T)) :=
  Proofs.shared ds h a b c m n

end SSA.FeedbackMeet.Cycles
