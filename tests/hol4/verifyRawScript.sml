open HolKernel Parse boolLib bossLib groveTheory vineTheory

val _ = new_theory "verifyRaw"

(* These accepted declarations have regular edges. The source Grove
   sends 'a to 'a list, and Vine changes both widths and arguments. *)
fun scheme thy name expected =
  let val actual = type_of (prim_mk_const {Thy=thy, Name=name})
      fun check x y = type_subst (match_type x y) x = y
  in if check actual expected andalso check expected actual then ()
     else raise Fail (thy ^ "$" ^ name) end

val _ = scheme "vine" "Leaf" ``:'a -> ('a,'b) vine$vine``
val _ = scheme "vine" "Rise" ``:'a # ('a,'b) vine$knot -> ('a,'b) vine$vine``
val _ = scheme "vine" "Load" ``:'b -> ('a,'b) vine$knot``
val _ = scheme "vine" "Back" ``:('a,'b) vine$vine list -> ('a,'b) vine$knot``
val _ = scheme "grove" "Tip" ``:'a -> 'a grove$tree``
val _ = scheme "grove" "Fork" ``:('a # 'a grove$branch) list -> 'a grove$tree``
val _ = scheme "grove" "Bud" ``:'a grove$branch``
val _ = scheme "grove" "Link" ``:'a grove$tree -> 'a grove$branch``

(* In particular, the requested closed Fork instance is impossible. *)
val forkTy = type_of (prim_mk_const {Thy="grove", Name="Fork"})
val _ = if can (match_type forkTy) ``:(bool # bool list grove$branch) list -> bool grove$tree``
        then raise Fail "unexpected type-changing edge" else ()
(* Pairing the two parameter positions works for the closed Boolean
   cycle. At another instance the reset in Back is lost. *)
val backTy = type_of (prim_mk_const {Thy="vine", Name="Back"})
val _ = match_type backTy ``:(bool, bool # bool) vine$vine list -> (bool, bool # bool) vine$knot``
val _ = if can (match_type backTy) ``:(bool, bool # bool) vine$vine list -> (num, bool # num) vine$knot``
        then raise Fail "unexpected constant reset" else ()
val _ = export_theory()
