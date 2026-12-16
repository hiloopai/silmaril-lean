module

public import Silmaril.SSA.AddressSimulation.Cut.Thms
import Silmaril.Proofs.SSA.AddressSimulation.Loop
import Silmaril.Proofs.SSA.AddressSimulation.Factor
import Silmaril.Proofs.SSA.AddressSimulation.Insert

/-! New M9 derivation for Neel Krishnaswami's λ_lab at typed endpoints.
Composition by stoup let avoids weakening the body and the handler.
See NOTICES/KrishnaswamiSSA and the comparison of theory §5.5. -/

public section

namespace SSA.AddressSimulation.Proofs

section General

open ResetSimulation Ref BaseStructure ResourceLaws Nom SepAlg Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k l : S.LTy} {A : S.Ty}
  {E : EffAlg I} {Sg : Specs I} {L : LTyR I Γ l} {K : LTyR I Γ k}
  {P Q : Assn I (A :: Γ)} {u : RTm I Γ l (.lab (.arr A))}
  (g : EffectSubst E) (hq : Silmaril.SSA.FixIgnores.Precise Q)

private theorem cut_identity {B : S.CTy} (v : RTm I Γ l B) : v.ssubst .stoup = v := by
  induction v <;> simp only [RTm.ssubst, RTm.wk, RTm.ren, *]

private theorem let_identity {v : RTm I Γ l (.lab k)}
    (d : Der Sg E (.lab .part L v K)) :
    Der Sg E (.eqLab L (.slet .stoup v) v K) := by
  have a := Der.stoupBetaLab (Der.sletLab Der.stoup d) ((cut_identity v).symm ▸ d)
  rwa [cut_identity] at a

private theorem associate {i j : S.LTy} {M : LTyR I Γ i} {R : LTyR I Γ j}
    {v : RTm I Γ l (.lab k)} {a : RTm I Γ k (.lab i)} {b : RTm I Γ i (.lab j)}
    (dv : Der Sg E (.lab .part L v K)) (da : Der Sg E (.lab .part K a M))
    (db : Der Sg E (.lab .part M b R)) :
    Der Sg E (.eqLab L (.slet v (.slet a b)) (.slet (.slet v a) b) R) := by
  have expand := Der.congSletLab dv.reflLab (Der.congSletLab (let_identity da).symmLab db.reflLab)
  exact expand.transLab
    (Der.stoupBetaLab (dv.sletLab ((Der.stoup.sletLab da).sletLab db)) ((dv.sletLab da).sletLab db))

-- Compose a local equation with a typing, leaving the arbitrary term
-- outside every value binder. Only the local composition is contracted.
private theorem use_local {i j : S.LTy} {M : LTyR I Γ i} {R : LTyR I Γ j}
    {v : RTm I Γ l (.lab k)} {a : RTm I Γ k (.lab i)} {b : RTm I Γ i (.lab j)}
    {c : RTm I Γ k (.lab j)}
    (dv : Der Sg E (.lab .part L v K)) (da : Der Sg E (.lab .part K a M))
    (db : Der Sg E (.lab .part M b R)) (dab : Der Sg E (.lab .part K (b.ssubst a) R))
    (eq : Der Sg E (.eqLab K (b.ssubst a) c R)) :
    Der Sg E (.eqLab L (.slet (.slet v a) b) (.slet v c) R) := by
  exact (associate dv da db).symmLab.transLab
    (Der.congSletLab dv.reflLab ((Der.stoupBetaLab (da.sletLab db) dab).transLab eq))

include g hq in
private theorem factor_insert (d : On Sg E WithoutReplaceInv (.lab .part L u (inv P Q))) :
    Der Sg E (.eqLab L (remove Q (refill Q u)) (hv Q u) (inv P Q)) := by
  have j := toDer (call g (refill_insert g d))
  have swap : (Q.star P).Entails (P.star Q) :=
    fun _ _ ⟨p, q, hp, hq, e⟩ => ⟨q, p, hq, hp, SepAlg.join_comm e⟩
  have z := (toDer (call (P := P.star Q) g d)).conseq swap
  have h : Der Sg E (.reg .part L.wk (.inhale .unit Q.wk (RTm.app u.wk (.var .z)).wk)
      P (E.seq E.inhale E.inhale)) := Der.inhale (weaken_nameFree g z .unit Std.supp_punit)
  exact factor_of_beta g hq (contract_of_type j h)

variable {t : RTm I Γ (.prod k (.arr A)) (.lab (.arr A))} {s : RTm I Γ l (.lab k)}

include g hq in
/-- Derive M9 given the partial typings of the displayed terms. There
are no rule restrictions on these derivations or on the equation. -/
theorem fix_endpoints
    (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (absorb : Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))
    (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (hb' : Der Sg E (.lab .part (.prod K (inv P Q)) (hv Q (onBack Q t)) (inv P Q)))
    (hr : Der Sg E (.lab .part L (hv Q (.fix s t)) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  let M := inv P Q
  let R := rest P
  have m : On Sg E WithoutReplaceInv (.lab .part M .stoup M) := .stoup (by decide)
  have r : On Sg E WithoutReplaceInv (.lab .part R .stoup R) := .stoup (by decide)
  have p : On Sg E WithoutReplaceInv (.lab .part (.prod K R) .stoup (.prod K R)) := .stoup (by decide)
  have del := toDer (remove_insert g hq r)
  have add := toDer (refill_insert g m)
  have reset : Der Sg E (.lab .part M (entry Q) M) := toDer (reset_insert g hq m)
  have drop := toDer (remove_insert g hq (On.snd (by decide) p))
  have c := Der.pair (toDer p).fst drop
  -- Change the argument to the recursive exit while keeping the body bound.
  rw [← entry_cut] at hb' eq
  have z := eq.transLab (Der.stoupBetaLab (hb.sletLab reset) hb').symmLab
  have tr := let_transfer g hq absorb ht (ht.sletLab reset) hb (hb.sletLab reset) z
  have raw := c.sletLab ht
  have ignores := tr.transLab (associate c ht reset)
  -- The two factors need weakening only at the identity stoup.
  have fac := factor_insert g hq m
  have typed := toDer (remove_insert g hq (refill_insert g m))
  have factorEq := use_local raw add del typed fac
  have shift := ignores.transLab factorEq.symmLab
  -- Expand the simulator and original round once before simulation.
  have unroll := Der.stoupBetaLab ((toDer p).snd.sletLab del) drop
  have backEq := Der.congPair (toDer p).fst.reflLab unroll
  have sq := (Der.congSletLab backEq ht.reflLab).transLab shift
  have outer := Der.stoup.sletLab ht
  have inner := raw.sletLab add
  have aux := Der.fix hs inner
  have sim := Der.stoup.sletLab (ResetSimulation.simulator (P := P) (Sg := Sg) g hq)
  have result := Der.fixSim (φ := Fx.none) (φ' := Fx.none)
    (h := .slet .stoup (remove Q .stoup)) (Or.inl det)
    (outer.narrowLab (SubD.set_one _)) (inner.narrowLab (SubD.set_one _))
    sim (Der.fix hs outer) (aux.sletLab del) sq
  have orig := (Der.congFix hs.reflLab (let_identity ht).symmLab).transLab result
  -- Contract only the final endpoint supplied by the caller.
  have absorbT := toDer (reset_insert g hq (remove_insert g hq r))
  rw [← entry_cut] at absorbT absorb hr
  have keep := use_local aux del reset absorbT absorb
  have go := Der.congSletLab orig.symmLab reset.reflLab
  have close := Der.stoupBetaLab ((Der.fix hs ht).sletLab reset) hr
  rw [entry_cut] at close
  exact orig.transLab (keep.symmLab.transLab (go.transLab close))

include g hq in
/-- With name-free arguments only one back-edge typing is needed.
The handler and body still admit all the base rules. -/
theorem fix_nameFree (hA : ∀ x : I.ty A, supp (𝔸 := N) x = ∅)
    (det : (E.fx (E.seq (Γ := A :: Γ) E.exhale E.one)).det)
    (absorb : Der Sg E (.eqLab (rest P) (hv Q (remove Q .stoup)) (remove Q .stoup) (inv P Q)))
    (hs : Der Sg E (.lab .part L s K))
    (ht : Der Sg E (.lab .part (.prod K (inv P Q)) t (inv P Q)))
    (hb : Der Sg E (.lab .part (.prod K (inv P Q)) (onBack Q t) (inv P Q)))
    (eq : Der Sg E (.eqLab (.prod K (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q))) :
    Der Sg E (.eqLab L (.fix s t) (hv Q (.fix s t)) (inv P Q)) := by
  exact fix_endpoints g hq det absorb hs ht hb (hv_of_typed g hq hA hb)
    (hv_of_typed g hq hA (Der.fix hs ht)) eq

end General

section Heap

open ResetSimulation Ref BaseStructure Nom Silmaril.SSA.FixIgnores SSA.Std RuleCorrespondence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k l : sig.LTy}
  {A : sig.Ty} {L : LTyR (model N) Γ l} {K : LTyR (model N) Γ k}
  {P : Assn (model N) (A :: Γ)} (a : Tm sig .pure (A :: Γ) (.base .loc))
  {t : RTm (model N) Γ (.prod k (.arr A)) (.lab (.arr A))}
  {s : RTm (model N) Γ l (.lab k)}

/-- A mutable cell addressed by the loop argument. The body, handler
and endpoints may use all the rules of the validated heap theory. -/
theorem address_endpoints
    (hs : Der (baseSpecs N) (HeapTypicality.effects N) (.lab .part L s K))
    (ht : Der (baseSpecs N) (HeapTypicality.effects N)
      (.lab .part (.prod K (inv P (ptAny a))) t (inv P (ptAny a))))
    (hb : Der (baseSpecs N) (HeapTypicality.effects N)
      (.lab .part (.prod K (inv P (ptAny a))) (onBack (ptAny a) t) (inv P (ptAny a))))
    (hb' : Der (baseSpecs N) (HeapTypicality.effects N)
      (.lab .part (.prod K (inv P (ptAny a))) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a))))
    (hr : Der (baseSpecs N) (HeapTypicality.effects N)
      (.lab .part L (hv (ptAny a) (.fix s t)) (inv P (ptAny a))))
    (eq : Der (baseSpecs N) (HeapTypicality.effects N) (.eqLab (.prod K (inv P (ptAny a)))
      (onBack (ptAny a) t) (hv (ptAny a) (onBack (ptAny a) t)) (inv P (ptAny a)))) :
    Der (baseSpecs N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny a) (.fix s t)) (inv P (ptAny a))) := by
  exact fix_endpoints (heapSubst N) (Cell.cell_precise a)
    ⟨trivial, trivial⟩ (cell_absorbs a (heapSubst N)) hs ht hb hb' hr eq

end Heap

end SSA.AddressSimulation.Proofs
