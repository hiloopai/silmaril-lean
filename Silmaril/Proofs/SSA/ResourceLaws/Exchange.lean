module

public import Silmaril.SSA.ResourceLaws.Exchange.Defs
import Silmaril.Proofs.SSA.ResourceLaws.Refill

/-! Neel Krishnaswami's λ_lab with assertions, theory §5.4.
New nominal step exchange proof. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Proofs

open Nom SepAlg Ref Machine LocalOutcomes Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {A : S.Ty} {X : Type} [Nominal 𝔸 X]
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (h1 : NomSepAlg.W1 𝔸 W)

include he hi h1 in
private theorem two_inhale {b : I.sig.Act} (F : Fam 𝔸 (I.ty A) W) {w : W}
    (hc : LocalAt I.M (Tree.op b) w) (hn : ReflectsFit I b)
    (o : Res 𝔸 (I.sig.R b × W)) :
    let a := inhA (actSigOf S I.base) A F
    I.M.ExitsTo (two a b fun _ y => y) w o ↔ I.M.ExitsTo (two b a fun y _ => y) w o := by
  let a := inhA (actSigOf S I.base) A F
  have e := withGhost_equivariant (El := TyDen I.base) he
  have n := withGhost_noInvent (El := TyDen I.base) hi h1
  let D := supp (𝔸 := 𝔸) F ∪ supp a ∪ supp b
  constructor
  · apply exitsTo_two_comm e n (fun _ _ _ => rfl) D
    intro B x u C y v O T step hx sub hb st hy _ ht
    have eq : some (inhaleSet F w) = some O := step
    rw [← Option.some.inj eq] at hx
    obtain ⟨q, hq, j, eqB⟩ := inhaleSet_mk h1 hx sub (hb.mono_right (by
      intro i; simp only [D, Finset.mem_union]; tauto))
    have hC : Disjoint C (supp q ∪ supp (emp : W)) := by
      rw [NomSepAlg.supp_emp, Finset.union_empty]
      rw [h1 _ _ _ j] at ht
      exact ht.mono_right (by intro i; simp only [Finset.mem_union]; tauto)
    obtain ⟨z, t, jz, jt, hex⟩ := move h1 hc j (join_emp w)
      (exitsTo_op_iff.mpr ⟨T, st, hy⟩) hC
    rw [join_func jt (join_emp z)] at hex
    obtain ⟨U, hs, hm⟩ := exitsTo_op_iff.mp hex
    have bound := n b w U hs _ hm
    rw [Res.supp_mk, supp_prod] at bound
    have fr : Disjoint B (supp y ∪ supp z) := by
      refine Finset.disjoint_left.mpr fun i hb' hz => ?_
      have nc : i ∉ C := Finset.disjoint_right.mp ht (by simp only [Finset.mem_union]; tauto)
      have h := bound (Finset.mem_sdiff.mpr ⟨hz, nc⟩)
      exact Finset.disjoint_left.mp hb hb' (by simp only [D, Finset.mem_union] at *; tauto)
    refine ⟨z, U, inhaleSet F z, hs, hm, rfl, ?_, ht.mono_right ?_,
      fr.mono_right Finset.subset_union_left⟩
    · rw [eqB] at fr ⊢
      exact ⟨x, q, v, hq, jz, fr.mono_right Finset.subset_union_right, rfl⟩
    · intro i; simp only [D, a, Finset.mem_union]; tauto
  · apply exitsTo_two_comm e n (fun _ _ _ => rfl) D
    intro B y u C x v O T step hy sub hb st hx sub' ht
    change I.ty A at x
    have eq : some (inhaleSet F u) = some T := st
    rw [← Option.some.inj eq] at hx
    obtain ⟨q, hq, j, eqC⟩ := inhaleSet_mk h1 hx sub' (ht.mono_right (by
      intro i; simp only [D, Finset.mem_union]; tauto))
    have ex : I.M.Exits (Tree.op b) w B y u := exits_op_iff.mpr
      ⟨O, step, hy, sub, hb.mono_right Finset.subset_union_right,
        hb.mono_right (by intro i; simp only [Finset.mem_union]; tauto)⟩
    obtain ⟨t, jt⟩ := hn ex j
    have fr : Disjoint B (supp x ∪ supp q) := by
      refine Finset.disjoint_left.mpr fun i hb' hq' => ?_
      have nf : i ∉ supp F := fun h => Finset.disjoint_left.mp hb hb'
        (by simp only [D, Finset.mem_union]; tauto)
      have hh : i ∈ C := by rw [eqC, supp_prod]; exact Finset.mem_sdiff.mpr ⟨hq', nf⟩
      exact Finset.disjoint_left.mp ht hh (by simp only [Finset.mem_union]; tauto)
    obtain ⟨z, v', jz, jv, hex⟩ := move h1 hc (join_emp w) jt ⟨_, _, _, ex, rfl⟩
      (by simpa [NomSepAlg.supp_emp] using fr.mono_right Finset.subset_union_right)
    rw [← join_func jz (join_emp z)] at jv
    rw [join_func jv j] at hex
    obtain ⟨U, hs, hm⟩ := exitsTo_op_iff.mp hex
    refine ⟨t, inhaleSet F w, U, rfl, ?_, hs, hm, ht.mono_right ?_,
      fr.mono_right Finset.subset_union_left⟩
    · have hw : Disjoint C (supp w) := ht.mono_right (by intro i; simp only [Finset.mem_union]; tauto)
      rw [eqC] at hw ⊢
      exact ⟨x, q, t, hq, jt, hw, rfl⟩
    · intro i; simp only [D, Finset.mem_union]; tauto

include he in
private theorem safe_two {a b : I.sig.Act} {f : I.sig.R a → I.sig.R b → X} {w : W}
    (ha : ¬ I.M.Faults (Tree.op a) w) (D : Finset 𝔸)
    (hb : ∀ B x u, I.M.Exits (Tree.op a) w B x u → Disjoint B D → ¬ I.M.Faults (Tree.op b) u) :
    ¬ I.M.Faults (two a b f) w := by
  have e := withGhost_equivariant (El := TyDen I.base) he
  intro h
  rcases Halts.of_bind e e.fault (Tree.supports_op (supp_supports a)) h D with
    h | ⟨B, x, u, ex, hd, h⟩
  · exact ha h
  rcases Halts.of_bind e e.fault (Tree.supports_op (supp_supports b)) h ∅ with
    h | ⟨_, _, _, _, _, h⟩
  · exact hb B x u ex hd h
  · exact I.M.not_faults_ret h

include he hi h1 in
/-- An independent inhale whose result is discarded crosses any local step
that reflects compatibility. The continuation can fault or diverge. -/
theorem inhale_exchange {b : I.sig.Act} (F : Fam 𝔸 (I.ty A) W) {D : Set W}
    (hc : Local I.M (Tree.op b) D) (hn : ReflectsFit I b)
    {r : I.sig.R b → I.T X} {t : Finset 𝔸} (hr : FunSupports (↑t : Set 𝔸) r) :
    I.M.Agree ((I.inhale A F).bind fun _ => (Tree.op b).bind r)
      ((Tree.op b).bind fun x => (I.inhale A F).bind fun _ => r x) D := by
  intro p hp g w j
  have hl := frame h1 (hc p hp) j
  have e := withGhost_equivariant (El := TyDen I.base) he
  have n := withGhost_noInvent (El := TyDen I.base) hi h1
  let a := inhA (actSigOf S I.base) A F
  let f := fun (_ : I.sig.R a) (y : I.sig.R b) => y
  let k := fun (y : I.sig.R b) (_ : I.sig.R a) => y
  have ha : ∀ u, ¬ I.M.Faults (Tree.op a) u := fun u =>
    (outIs_op (M := I.M) (a := a) (w := u) (O := inhaleSet F u) rfl).1
  have hab : ¬ I.M.Faults (two a b f) w := by
    apply safe_two he (ha w) (supp F)
    intro B x u h hd
    obtain ⟨O, st, hm, sub, _, hw⟩ := exits_op_iff.mp h
    have eq : some (inhaleSet F w) = some O := st
    rw [← Option.some.inj eq] at hm
    obtain ⟨_, _, l, _⟩ := inhaleSet_mk h1 hm sub (Finset.disjoint_union_right.mpr ⟨hw, hd⟩)
    exact hl.safe l
  have hba : ¬ I.M.Faults (two b a k) w :=
    safe_two he (hl.safe (join_emp w)) ∅ (fun _ _ u _ _ => ha u)
  have H := out_eq_of_exits hab hba (not_diverges_two e w) (not_diverges_two e w)
    (two_inhale he hi h1 F hl hn)
  have eq := out_bind_congr e n (supports_two (f := f) (fun _ _ _ => rfl))
    (supports_two (f := k) (fun _ _ _ => rfl)) hr H
  rw [two_bind, two_bind] at eq
  exact eq

include he hi h1 in
/-- Commutation without a trailing havoc. No availability assumption is needed. -/
theorem havoc_exchange {b : I.sig.Act} {Q : Assn I Γ} (γ : I.env Γ) (hq : Precise Q)
    {D : Set W} (hc : Local I.M (Tree.op b) D) (hn : ReflectsFit I b)
    (hp : ∀ p ∈ D, ∃ o, I.M.ExitsTo (Tree.op b) p o)
    {r : I.sig.R b → I.T X} {t : Finset 𝔸} (hr : FunSupports (↑t : Set 𝔸) r) :
    I.M.Agree ((I.havocT (Q.wk.fam γ)).bind fun _ => (Tree.op b).bind r)
      ((Tree.op b).bind fun x => (I.havocT (Q.wk.fam γ)).bind fun _ => r x)
      (star (Q.sat γ) D) := by
  have si := supports_inhale (Q.wk (A := .unit)) γ
  have sb := Tree.supports_op (supp_supports (𝔸 := 𝔸) b)
  have sl := supports_then sb hr
  have sr := supports_then sb (supports_before si hr)
  have ex := exhale_commutes he hi h1 γ hq sb (supports_before si hr) hc (fun p h => Or.inr (hp p h))
  have H := inhale_exchange he hi h1 ((Q.wk (A := .unit)).fam γ) hc hn hr
  simp only [Model.havocT, Tree.bind_assoc]
  rintro h ⟨q, p, hq', hp', j⟩ f w k
  obtain ⟨g, jg, l⟩ := join_assoc j k
  exact (remove he hi h1 γ hq hq' (join_comm l) (supports_then si (fun π hf _ => sl π hf))).trans
    ((H p hp' f g jg).trans
      ((remove he hi h1 γ hq hq' (join_comm l) sr).symm.trans (ex h ⟨q, p, hq', hp', j⟩ f w k)))

end SSA.ResourceLaws.Proofs
