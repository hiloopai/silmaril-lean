(* Check the imported equations at arbitrary arguments. Keep the
   generated ordering_cases distinct from the datatype eliminator. *)
val branches =
  [``combin$I (x:bool) = x``,
   ``option$option_CASE (NONE:bool option) (d:bool) f = d``,
   ``option$option_CASE (SOME (x:bool)) (d:bool) f = f x``,
   ``option$IS_SOME (NONE:bool option) = F``,
   ``option$IS_SOME (SOME (x:bool)) = T``,
   ``option$IS_NONE (NONE:bool option) = T``,
   ``option$IS_NONE (SOME (x:bool)) = F``,
   ``option$OPTION_MAP (f:bool -> bool) NONE = NONE``,
   ``option$OPTION_MAP (f:bool -> bool) (SOME x) = SOME (f x)``,
   ``option$OPTION_BIND NONE (f:bool -> bool option) = NONE``,
   ``option$OPTION_BIND (SOME x) (f:bool -> bool option) = f x``,
   ``ternaryComparisons$ordering_CASE LESS (l:bool) m g = l``,
   ``ternaryComparisons$ordering_CASE EQUAL (l:bool) m g = m``,
   ``ternaryComparisons$ordering_CASE GREATER (l:bool) m g = g``,
   ``lem_basic_classes$ordering_cases LESS (l:bool) m g = l``,
   ``lem_basic_classes$ordering_cases EQUAL (l:bool) m g = m``,
   ``lem_basic_classes$ordering_cases GREATER (l:bool) m g = g``]

val _ = List.app (fn tm =>
  let val th = prove (tm, simp [ordering_cases_def, orderingIsLess_def, orderingIsEqual_def])
  in if aconv tm (proposition th) then () else raise Fail "different branch equation" end) branches
