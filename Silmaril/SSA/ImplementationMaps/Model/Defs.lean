module

public import Silmaril.SSA.ImplementationMaps.Expansion.Thms

/-! # The refined model of implemented operations in Neel Krishnaswami's *ssa-v2* -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (F : Syntax I)

theorem kept_step {a : (actSigOf S I.base).Act} (keep : F.body a.kind = none)
    {w : W} {O} (hs : I.mach.step a w = some O) (hn : O.Nonempty) :
    (pull I.M F.code).step a w = some O := by
  rcases a with ⟨f, v⟩
  simp only [pull, Syntax.code, keep]
  exact collapse_op hs hn

/-- Keep the scheduler primitive. The pure interpretation, locations and states
are those of the target. The ordinary action machine is pulled back. -/
noncomputable abbrev reduct (keep : F.body I.sched.ch.kind = none) : Model 𝔸 S W :=
  { I with
    mach := pull I.M F.code
    sched :=
      { ch := I.sched.ch
        l := I.sched.l
        r := I.sched.r
        ne := I.sched.ne
        fix_ch := I.sched.fix_ch
        fix_res := I.sched.fix_res
        step_eq := fun w => kept_step F keep (I.sched.step_eq w) ⟨_, .inl rfl⟩ } }

/-- Interpret the two open predicates at the actual argument and specification ghost. -/
noncomputable def contract (keep : F.body I.sched.ch.kind = none)
    {f : S.EOp} (sp : Spec I f) : Spec (reduct F keep) f where
  G := sp.G
  pre a b := (F.assn (sp.preAt (Γ := [sp.G, S.esrc f]) (.var (.s .z)) (.var .z))).sat (((), a), b)
  post a b x := (F.assn (sp.postAt (Γ := [sp.G, S.esrc f]) (.var (.s .z)) (.var .z))).sat ((((), a), b), x)
  pre_smul π a b h k :=
    (F.assn (sp.preAt (Γ := [sp.G, S.esrc f]) (.var (.s .z)) (.var .z))).smul_mem π (((), a), b) h k
  post_smul π a b x h k :=
    (F.assn (sp.postAt (Γ := [sp.G, S.esrc f]) (.var (.s .z)) (.var .z))).smul_mem π ((((), a), b), x) h k

/-- The ghost instructions are outside the step collapse. In particular an
inhale can block without being turned into a fault. -/
noncomputable def Syntax.fullCode : Code I.sig I.sig
  | ⟨.inl f, a⟩ => F.code ⟨f, a⟩
  | ⟨.inr k, a⟩ => Tree.op (⟨.inr k, a⟩ : I.sig.Act)

end SSA.Ref.ImplementationMaps
