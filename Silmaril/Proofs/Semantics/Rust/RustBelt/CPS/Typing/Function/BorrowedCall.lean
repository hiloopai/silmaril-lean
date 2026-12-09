module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Borrowed.Lifetime.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.EndLifetime.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Continuation.Consequence.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed
open Iris Iris.BI Iris.Std Iris.ProgramLogic Lifetime

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem call_external (E : ExternalCtx) (κs : List Lft) (fresh : Lft) :
    ⊢ lft_incl G.atomicName fresh (κs.foldr lft_intersect static) -∗
      externalCtx E -∗ externalCtx (callExternal E κs fresh) := by
  induction κs with
  | nil =>
    have empty : callExternal E [] fresh = E := rfl
    rw [empty]
    iintro _ HE
    iexact HE
  | cons κ κs ih =>
    let tail := κs.foldr lft_intersect static
    change ⊢ lft_incl G.atomicName fresh (lft_intersect κ tail) -∗ externalCtx E -∗
      iprop(lft_incl G.atomicName fresh κ ∗ externalCtx (callExternal E κs fresh))
    iintro #Hincl #HE
    isplitl []
    · iapply lft_incl_trans G.atomicName fresh (lft_intersect κ tail) κ $$ Hincl []
      iapply lft_intersect_incl_l
    · iapply ih $$ [] HE
      iapply lft_incl_trans G.atomicName fresh (lft_intersect κ tail) tail $$ Hincl []
      iapply lft_intersect_incl_r

private theorem end_borrowed_call (κ : Lft) (tid : NaInvPoolName) (ty : PackedType GF)
    (L : LocalCtx) (qL : Qp) (κs : List Lft) (q : Qp) (k : Value) :
    ⊢ localCtxAt qL L -∗
      (lft_dead G.atomicName κ ={⊤}=∗ ▷ lft_tok G.atomicName q (κs.foldr lft_intersect static)) -∗
      borrowedCallResult tid L qL κs q ty k -∗
      contCtx tid [returnCont κ (endCallCont k) (packedBox ty)] := by
  iunfold contCtx
  iintro HL Hrecover Hk %entry %mem
  obtain rfl := List.mem_singleton.mp mem
  iunfold contCtxEntry
  isimp only [returnCont]
  iintro %args Hpool Hlocal Hresult
  change Vector Value 1 at args
  let r := args[0]
  have single : args = Vector.singleton r := by
    apply Vector.ext
    intro i hi
    obtain rfl : i = 0 := by omega
    exact (Vector.getElem_singleton _).symm
  have values : args.toList = [r] := congrArg Vector.toList single
  isimp only [values, List.map_cons, List.map_nil]
  let tail := Expr.app k.toExpr [r.toExpr]
  have closed : tail.Closed [] := by
    simp [tail, Expr.Closed, Expr.isClosed, Expr.areClosed, k.closed, r.closed]
  let next : Value := .recursive .anon [.anon] tail closed
  have bind : WP endLifetimeExpr {{ w, WP (Expr.app next.toExpr [w.toExpr]) {{ _v, True }} }} ⊢
      WP (Expr.letIn .anon endLifetimeExpr tail) {{ _v, True }} :=
    wp_bind (EvContext.fill ([.appR next [] []] : CPS.Context))
  have wrapper : unaryBody .anon (.named "_r") (endCallBody k) r =
      .letIn .anon endLifetimeExpr tail := by
    have fixed := subst_eq_self_of_closed _ "_r" r.toExpr k.closed (by simp)
    simp [tail, unaryBody, endCallBody, endLifetimeExpr, Expr.letIn, Expr.substBinder, Expr.subst,
      Expr.substEach, Binder.names, Binder.name?, fixed]
  iunfold endCallCont
  iapply wp_rec_one .anon (.named "_r") (endCallBody k) _ r
  inext
  isimp only [wrapper]
  iapply bind
  iunfold localCtx, localLifetime at Hlocal
  icases Hlocal with ⟨⟨%fresh, %shape, Htok, #Hend⟩, _⟩
  have same : κ = fresh := by
    simpa only [List.foldr_nil, static, lft_intersect, disjUnion_empty_left] using shape
  subst fresh
  ihave Hdeath : (|={⊤}[∅]▷=> lft_dead G.atomicName κ) $$ [Htok]
  · iapply step_fupd_mask_mono LawfulSet.subset_refl CoPset.subseteq_top
    iapply Hend $$ Htok
  iapply wp_step_fupd (E₁ := ⊤) (E₂ := ∅) (e := endLifetimeExpr) rfl LawfulSet.empty_subset $$ Hdeath
  iapply wp_end_lifetime
  inext
  iintro Hdead
  isimp only [next]
  iapply wp_rec_one .anon .anon tail closed (.lit .poison)
  imodintro
  inext
  have reduce : unaryBody .anon .anon tail (.lit .poison) = tail := rfl
  isimp only [reduce, tail]
  iapply fupd_wp
  imod Hrecover $$ Hdead with Htok
  imod Htok with Htok
  imodintro
  iunfold borrowedCallResult at Hk
  iapply Hk $$ %r Hpool HL Htok
  iapply (type_ctx_value tid r (packedBox ty)).mp $$ Hresult

theorem type_call_iris_borrowed_values {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (κs : List Lft) (x : A) (fp : A → FunctionParams GF n) (args : Vector Value n)
    (q qL : Qp) (tid : NaInvPoolName) (f k : Value)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E κs κ) L ((fp x).external κ)) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtxAt qL L -∗
      lft_tok G.atomicName q (κs.foldr lft_intersect static) -∗ functionOwnership fp tid [f] -∗
      typeCtx tid (functionInputs (fp x) args) -∗ borrowedCallResult tid L qL κs q (fp x).result k -∗
      WP (callValues f args k) {{ _v, True }} := by
  iintro #HLft #HE Hpool HL Hloan Hfn Hargs Hk
  iunfold functionOwnership at Hfn
  icases Hfn with ⟨%self, %ret, %params, %body, %closed, %eq, Hbody⟩
  have eqFn := (List.cons.inj eq).1
  subst f
  iunfold callValues
  iapply wp_rec_values self (ret :: params.toList) body closed (endCallCont k :: args.toList)
    (functionBody_substitution self ret params body closed (endCallCont k) args)
  inext
  iapply fupd_wp
  ihave #Hctx := HLft
  iunfold lftCtx at Hctx
  imod recursive_lifetime_create G.atomicName G.intersectionName ⊤ CoPset.subseteq_top $$
    Hctx with ⟨%a, Htok, #Hend⟩
  let κ : Lft := {a}
  let parents := κs.foldr lft_intersect static
  let φ := fun r : Qp => lft_tok (GF := GF) G.atomicName ⟨q.val * r.val, Rat.mul_pos q.2 r.2⟩ parents
  have full : φ 1 = lft_tok (GF := GF) G.atomicName q parents := by
    have mul : (⟨q.val * (1 : Qp).val, Rat.mul_pos q.2 (1 : Qp).2⟩ : Qp) = q :=
      Subtype.ext (Rat.mul_one q.val)
    exact congrArg (fun p => lft_tok G.atomicName p parents) mul
  ihave #Henv := env κ qL $$ HL
  imod bor_create G.atomicName G.intersectionName κ
      (lft_tok G.atomicName q parents) ⊤ CoPset.subseteq_top $$
      Hctx [Hloan] with ⟨Hbor, Hrecover⟩
  · iapply later_intro $$ Hloan
  have fracture := bor_fracture κ φ ⊤ CoPset.subseteq_top
  rw [full] at fracture
  imod fracture $$ HLft Hbor with #Hfracture
  ihave #Hincl := frac_bor_lft_incl κ parents q $$ HLft Hfracture
  ihave #Hcallee := call_external E κs κ $$ Hincl HE
  imodintro
  ihave #Htyped := Hbody $$ %x %κ %(endCallCont k) %args
  iunfold typedBody at Htyped
  iapply Htyped $$ %tid HLft (Henv $$ Hcallee) Hpool [Htok] [HL Hrecover Hk] Hargs
  · iunfold localCtx, localLifetime
    isplitl [Htok]
    · iexists κ
      iframe Htok Hend
      ipureintro
      simp only [List.foldr_nil, lft_intersect, static, disjUnion_empty_left]
    · iunfold localCtx
      itrivial
  · iapply end_borrowed_call κ tid (fp x).result L qL κs q k $$ HL Hrecover Hk

private theorem wp_call_args (tid : NaInvPoolName) (f : Value) (done : List Value)
    (ps : List Expr) (tys : List (PackedType GF)) (lengths : ps.length = tys.length)
    (post : Value → IProp GF) :
    ⊢ typeCtx tid (ps.zipWith (fun p ty => .hasty p (packedBox ty)) tys) -∗
      (∀ vs : List Value, ⌜vs.length = ps.length⌝ -∗
        typeCtx tid (vs.zipWith (fun v ty => .hasty v.toExpr (packedBox ty)) tys) -∗
        WP (Expr.app f.toExpr ((done ++ vs).map Value.toExpr)) {{ post }}) -∗
      WP (Expr.app f.toExpr (done.map Value.toExpr ++ ps)) {{ post }} := by
  induction ps generalizing done tys with
  | nil =>
    cases tys with
    | nil =>
      iintro _ Hnext
      simp only [List.length_nil, List.zipWith_nil_left, List.append_nil] at *
      ihave Hrun := Hnext $$ %([] : List Value) [] []
      · ipureintro
        rfl
      · change ⊢ iprop(True)
        itrivial
      isimp only [List.append_nil] at Hrun
      iexact Hrun
    | cons ty tys => simp at lengths
  | cons p ps ih =>
    cases tys with
    | nil => simp at lengths
    | cons ty tys =>
      have lentail : ps.length = tys.length := Nat.succ.inj lengths
      simp only [List.zipWith_cons_cons]
      have input : typeCtx tid (.hasty p (packedBox ty) ::
          ps.zipWith (fun p ty => .hasty p (packedBox ty)) tys) =
          iprop(typeCtxEntry tid (.hasty p (packedBox ty)) ∗
            typeCtx tid (ps.zipWith (fun p ty => .hasty p (packedBox ty)) tys)) := rfl
      rw [input]
      iintro ⟨Hp, Hps⟩ Hnext
      have bind : WP p {{ v, WP (Expr.app f.toExpr
          (done.map Value.toExpr ++ v.toExpr :: ps)) {{ post }} }} ⊢
          WP (Expr.app f.toExpr (done.map Value.toExpr ++ p :: ps)) {{ post }} :=
        wp_bind (EvContext.fill ([.appR f done ps] : CPS.Context))
      iapply bind
      iapply wp_hasty ⊤ tid p (packedBox ty) _ $$ Hp [Hps Hnext]
      iintro %v _ Hv
      have code : (done ++ [v]).map Value.toExpr ++ ps = done.map Value.toExpr ++ v.toExpr :: ps := by
        simp
      have next := ih (done ++ [v]) tys lentail
      rw [code] at next
      iapply next $$ Hps [Hnext Hv]
      iintro %vs %hv Hvs
      have code : ((done ++ [v]) ++ vs).map Value.toExpr = (done ++ (v :: vs)).map Value.toExpr := by
        rw [List.append_assoc]
        rfl
      isimp only [code]
      iapply Hnext $$ %(v :: vs) [] [Hvs Hv]
      · ipureintro
        exact congrArg Nat.succ hv
      · have eval : evalPath v.toExpr = some v := by cases v <;> exact toValue_toExpr _
        have ctx : typeCtx tid ((v :: vs).zipWith (fun w ty => .hasty w.toExpr (packedBox ty)) (ty :: tys)) =
            iprop(typeCtxEntry tid (.hasty v.toExpr (packedBox ty)) ∗
              typeCtx tid (vs.zipWith (fun w ty => .hasty w.toExpr (packedBox ty)) tys)) := rfl
        isimp only [ctx]
        iframe Hvs
        iapply (tctx_hasty_val' tid v.toExpr v (packedBox ty) eval).mpr $$ Hv

theorem type_call_iris_borrowed_paths {A : Type} (E : ExternalCtx) (L : LocalCtx)
    (κs : List Lft) (x : A) (p : Expr) (ps : List Expr)
    (fp : A → FunctionParams GF ps.length) (q qL : Qp) (tid : NaInvPoolName) (k : Value)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E κs κ) L ((fp x).external κ)) :
    ⊢ lftCtx -∗ externalCtx E -∗ NonAtomicInvariant.own tid ⊤ -∗ localCtxAt qL L -∗
      lft_tok G.atomicName q (κs.foldr lft_intersect static) -∗
      typeCtxEntry tid (.hasty p (functionOwnership fp)) -∗ typeCtx tid (callPathInputs (fp x) ps) -∗
      borrowedCallResult tid L qL κs q (fp x).result k -∗ WP (callPaths p ps k) {{ _v, True }} := by
  let head := endCallCont k
  let post : Value → IProp GF := fun _ => iprop(True)
  iintro #HLft #HE Hpool HL Htok Hf Hps Hret
  have bind : WP p {{ f, WP (Expr.app f.toExpr (head.toExpr :: ps)) {{ post }} }} ⊢
      WP (callPaths p ps k) {{ post }} :=
    wp_bind (EvContext.fill ([.appL (head.toExpr :: ps)] : CPS.Context))
  iapply bind
  iapply wp_hasty ⊤ tid p (functionOwnership fp) _ $$ Hf [Hpool HL Htok Hps Hret]
  iintro %f _ Hf
  have lengths : ps.length = (fp x).args.toList.length := by simp
  have run := wp_call_args tid f [head] ps (fp x).args.toList lengths post
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at run
  iunfold callPathInputs at Hps
  iapply run $$ Hps [Hpool HL Htok Hf Hret]
  iintro %vs %length Hargs
  let args : Vector Value ps.length := ⟨vs.toArray, by simpa using length⟩
  have values : args.toList = vs := by simp [args, Vector.toList]
  have inputs : functionInputs (fp x) args =
      vs.zipWith (fun v ty => .hasty v.toExpr (packedBox ty)) (fp x).args.toList := by
    unfold functionInputs
    rw [values]
  have code : callValues f args k = Expr.app f.toExpr (head.toExpr :: vs.map Value.toExpr) := by
    unfold callValues
    rw [values]
    rfl
  have applyFn := type_call_iris_borrowed_values E L κs x fp args q qL tid f k env
  rw [inputs, code] at applyFn
  iapply applyFn $$ HLft HE Hpool HL Htok Hf Hargs Hret

theorem type_call'_paths {A : Type} (E : ExternalCtx) (L : LocalCtx)
    (κs : List Lft) (T : TypeCtx GF) (p : Expr) (ps : List Expr)
    (fp : A → FunctionParams GF ps.length) (k : Value) (x : A)
    (alive : ∀ κ ∈ κs, LocalLifetimeAlive (GF := GF) E L κ)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E κs κ) L ((fp x).external κ)) :
    ⊢ typedBody E L [⟨k, L, 1, fun vs => .hasty vs[0].toExpr (packedBox (fp x).result) :: T⟩]
      (.hasty p (functionOwnership fp) :: (callPathInputs (fp x) ps ++ T))
      (callPaths p ps k) := by
  let ret : ContCtxEntry GF := ⟨k, L, 1, fun vs => .hasty vs[0].toExpr (packedBox (fp x).result) :: T⟩
  iunfold typedBody
  iintro %tid #HLft #HE Hpool HL HC HT
  iunfold typeCtx at HT
  icases HT with ⟨Hf, HT⟩
  icases (type_ctx_append tid (callPathInputs (fp x) ps) T).mp $$ HT with ⟨Hargs, HT⟩
  iapply fupd_wp
  isimp only [← local_ctx_at_one L] at HL
  imod call_lifetime_loan E L κs alive 1 ⊤ CoPset.subseteq_top $$ HE HL with ⟨%q, Htok, HL, Hclose⟩
  imodintro
  iapply type_call_iris_borrowed_paths E L κs x p ps fp q (1 : Qp).half tid k env $$
    HLft HE Hpool HL Htok Hf Hargs [Hclose HC HT]
  iunfold borrowedCallResult
  iintro %r Hpool HL Htok Hr
  iapply fupd_wp
  imod Hclose $$ Htok HL with HL
  isimp only [local_ctx_at_one L] at HL
  imodintro
  iunfold contCtx at HC
  have mem : ret ∈ [ret] := List.mem_cons_self
  ihave Hk := HC $$ %ret %mem
  iunfold contCtxEntry at Hk
  isimp only [ret] at Hk
  let actual := Vector.singleton r
  ihave Hjump := Hk $$ %actual Hpool HL
  have code : actual.toList.map Value.toExpr = [r.toExpr] := rfl
  have input : actual[0].toExpr = r.toExpr := rfl
  isimp only [code, input, typeCtx] at Hjump
  iapply Hjump
  iframe HT
  ihave Hr := (type_ctx_value tid r (packedBox (fp x).result)).mpr $$ Hr
  iunfold typeCtx at Hr
  icases Hr with ⟨Hr, _⟩
  iexact Hr

theorem type_call_with_lifetimes {A : Type} {n : Nat} (x : A) (E : ExternalCtx) (L : LocalCtx) (C : ContCtx GF)
    (T rest : TypeCtx GF) (p : Expr) (ps : List Expr) (fp : A → FunctionParams GF n)
    (arity : ps.length = n) (lent : List Lft)
    (k : Value) (out : Vector Value 1 → TypeCtx GF)
    (memFn : .hasty p (functionOwnership fp) ∈ T)
    (alive : ∀ κ ∈ lent, LocalLifetimeAlive (GF := GF) E L κ)
    (env : ∀ κ, ExternalCtxSat (GF := GF) (callExternal E lent κ) L ((fp x).external κ))
    (extract : TypeCtxExtractCtx E L (callPathInputs (fp x) ps) T rest)
    (memK : (⟨k, L, 1, out⟩ : ContCtxEntry GF) ∈ C)
    (result : ∀ r : Value, TypeCtxIncl E L (.hasty r.toExpr (packedBox (fp x).result) :: rest)
      (out (Vector.singleton r))) :
    ⊢ typedBody E L C T (callPaths p ps k) := by
  subst n
  let received := fun (vs : Vector Value 1) => .hasty vs[0].toExpr (packedBox (fp x).result) :: rest
  have convert (args : Vector Value 1) : TypeCtxIncl E L (received args) (out args) := by
    have single : Vector.singleton args[0] = args := by
      apply Vector.ext
      intro i hi
      obtain rfl : i = 0 := by omega
      exact Vector.getElem_singleton _
    simpa only [single, received] using result args[0]
  have continuation := cctx_incl_cons E k L out received memK convert (cctx_incl_nil E C)
  have copy : OwnershipCopy (functionOwnership fp) := by
    intro tid vs
    unfold functionOwnership
    infer_instance
  have dup := copy_elem_of_tctx_incl E L T p (functionOwnership fp) copy memFn
  have arguments : TypeCtxIncl E L T (.hasty p (functionOwnership fp) :: (callPathInputs (fp x) ps ++ rest)) :=
    tctx_extract_ctx_hasty E L p (functionOwnership fp) dup extract
  exact .trans (type_call'_paths E L lent rest p ps fp k x alive env)
    (typed_body_mono E L continuation arguments _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing
