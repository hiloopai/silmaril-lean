(* Specialize the emitted theorem. Abstract its free argument on both
   sides and eta-contract only the left side. *)
val curry_poly = SPEC_ALL lem_functionTheory.curry_def
fun specialize ty =
  let val scheme = type_of (rator (lhs (concl curry_poly)))
      val th = INST_TYPE (match_type scheme ty) curry_poly
  in CONV_RULE (LAND_CONV ETA_CONV) (ABS (rand (lhs (concl th))) th) end
val _ = definitions [specialize ``:(bool # bool -> bool) -> bool -> bool -> bool``,
                     specialize ``:(bool # bool list -> num) -> bool -> bool list -> num``,
                     matches_def]
val lem_assertion = assertion [matches_def, curry_poly]
