(
  (ordp-natural t ordp (27))
  (ordp-symbol nil ordp (x))
  (ordp-omega t ordp (#1=((1 . 1) . 0)))
  (ordp-omega-plus-one t ordp (#2=((1 . 1) . 1)))
  (ordp-two-omega t ordp (#3=((1 . 2) . 0)))
  (ordp-nested-exponent t ordp (#4=((#1# . 1) . 0)))
  (ordp-descending-exponents t ordp (((2 . 1) . #3#)))
  (ordp-equal-exponents nil ordp (((1 . 1) . #1#)))
  (ordp-reversed-exponents nil ordp (((1 . 1) . ((2 . 1) . 0))))
  (ordp-zero-exponent nil ordp (((0 . 1) . 0)))
  (ordp-zero-coefficient nil ordp (((1 . 0) . 0)))
  (ordp-symbol-coefficient nil ordp (((1 . x) . 0)))
  (ordp-symbol-remainder nil ordp (((1 . 1) . x)))
  (ordp-atomic-head nil ordp ((1 . 0)))
  (ord-less-naturals t ord< (9 27))
  (ord-less-before-omega t ord< (27 #1#))
  (ord-less-after-omega nil ord< (#1# 27))
  (ord-less-exponent t ord< (#3# #4#))
  (ord-less-coefficient t ord< (#2# #3#))
  (ord-less-remainder t ord< (#1# #2#))
  (ord-less-reflexive nil ord< (#4# #4#))
  (ord-less-totalized-atoms t ord< (x 1))
  (ord-less-totalized-head t ord< ((x . 0) #1#))

  (induction-empty-cases t
    (induction-context #5=(pequal* (ordp '#4#) 't))
    (induction #6=(pequal* x x) ((axiom #5#) (axiom #6#)) ('#4# () ())))

  (induction-no-substitutions t
    (induction-context #5# #7=(por* #6# (pequal* y y)) #8=(por* #6# (pnot* (pequal* y y))))
    (induction #6# ((axiom #7#) (axiom #8#) (axiom #5#)) ('#4# ((pequal* y y)) (()))))

  (induction-one-substitution t
    (induction-context
      #10=(por* #6# #9=(pnot* (pequal* #11=(if (natp x) x '0) '0)))
      #12=(por* #6# (por* (pnot* #9#) (pnot* (pequal* '0 '0))))
      #13=(pequal* (ordp #11#) 't)
      #14=(por* (pnot* #9#) (pequal* (ord< (if (natp '0) '0 '0) #11#) 't)))
    (induction #6# ((axiom #10#) (axiom #13#) (axiom #12#) (axiom #14#))
      (#11# (#9#) ((((x . '0)))))))

  (induction-two-ordered-substitutions t
    #15=(induction-context #10# #13# #14#
      #16=(por* #6# (por* (pnot* #9#) (por* (pnot* (pequal* '0 '0))
                                             (pnot* (pequal* #17=(if 'nil x '0) #17#)))))
      #18=(por* (pnot* #9#) (pequal* (ord< (if (natp #17#) #17# '0) #11#) 't)))
    (induction #6# #19=((axiom #10#) (axiom #13#) (axiom #16#) (axiom #14#) (axiom #18#))
      #20=(#11# (#9#) ((((x . '0)) ((x . #17#)))))))

  (induction-reordered-and-extra-premises t #15#
    (induction #6# ((axiom #18#) (axiom #6#) (axiom #16#) (axiom #13#)
                    (axiom #14#) (axiom #10#) (axiom #10#)) #20#))
  (induction-first-duplicate-binding t
    (induction-context #10# #12# #13# #14#)
    (induction #6# ((axiom #10#) (axiom #13#) (axiom #12#) (axiom #14#))
      (#11# (#9#) ((((x . '0) (x . y)))))))

  (induction-missing-basis nil #15#
    (induction #6# ((axiom #13#) (axiom #16#) (axiom #14#) (axiom #18#)) #20#))
  (induction-missing-ordinal nil #15#
    (induction #6# ((axiom #10#) (axiom #16#) (axiom #14#) (axiom #18#)) #20#))
  (induction-missing-case nil #15#
    (induction #6# ((axiom #10#) (axiom #13#) (axiom #14#) (axiom #18#)) #20#))
  (induction-missing-decrease nil #15#
    (induction #6# ((axiom #10#) (axiom #13#) (axiom #16#) (axiom #14#)) #20#))
  (induction-reordered-hypotheses nil #15#
    (induction #6# #19# (#11# (#9#) ((((x . #17#)) ((x . '0)))))))
  (induction-unproved-extra-premise nil #15#
    (induction #6# ((theorem #6#) (axiom #10#) (axiom #13#) (axiom #16#) (axiom #14#)
                    (axiom #18#)) #20#))
  (induction-decrease-reversed nil
    (induction-context #10# #12# #13#
      #21=(por* (pnot* #9#) (pequal* (ord< #11# (if (natp '0) '0 '0)) 't)))
    (induction #6# ((axiom #10#) (axiom #12#) (axiom #13#) (axiom #21#))
      (#11# (#9#) ((((x . '0)))))))

  (induction-unequal-case-count nil #15#
    (induction #6# #19# (#11# (#9# #9#) ((((x . '0)) ((x . #17#)))))))
  (induction-invalid-measure nil #15#
    (induction #6# #19# (t (#9#) ((((x . '0)) ((x . #17#)))))))
  (induction-measure-active-arity nil
    (induction-context #31=(pequal* (ordp (car)) 't))
    (induction #6# ((axiom #31#) (axiom #6#)) ((car) () ())))
  (induction-invalid-case nil #15#
    (induction #6# #19# (#11# (x) ((((x . '0)) ((x . #17#)))))))
  (induction-invalid-sigma-key nil #15#
    (induction #6# #19# (#11# (#9#) ((((t . '0)) ((x . #17#)))))))
  (induction-invalid-sigma-value nil #15#
    (induction #6# #19# (#11# (#9#) ((((x . t)) ((x . #17#)))))))
  (induction-improper-extras nil #15#
    (induction #6# #19# (#11# (#9#) ((((x . '0)) ((x . #17#)))) . atom)))
  (induction-missing-extras nil #15#
    (induction #6# #19#))
  (induction-atomic-cases outside-profile (induction-context #5#)
    (induction #6# ((axiom #5#) (axiom #6#)) ('#4# atom ())))
  (induction-atomic-substitutions outside-profile (induction-context #5# #7# #8#)
    (induction #6# ((axiom #7#) (axiom #8#) (axiom #5#))
      ('#4# ((pequal* y y)) (atom))))
  (induction-improper-sigma outside-profile (induction-context #10# #12# #13# #14#)
    (induction #6# ((axiom #10#) (axiom #13#) (axiom #12#) (axiom #14#))
      (#11# (#9#) ((((x . '0) . atom))))))

  (induction-inactive-identity t
    (induction-context #13#
      #22=(por* #6# (pnot* #6#))
      #23=(por* #6# (por* (pnot* (pnot* #6#)) (pnot* #6#)))
      #24=(por* (pnot* (pnot* #6#)) (pequal* (ord< #11# #11#) 't)))
    (induction #6# ((axiom #22#) (axiom #23#) (axiom #13#) (axiom #24#))
      (#11# ((pnot* #6#)) ((())))))
  (induction-active-identity-missing-decrease nil
    (induction-context #13# #25=(por* #6# #6#) #26=(por* #6# (por* (pnot* #6#) (pnot* #6#))))
    (induction #6# ((axiom #25#) (axiom #26#) (axiom #13#) (axiom #24#))
      (#11# (#6#) ((())))))
  (induction-active-identity-inconsistent-context t
    (induction-context #13# #25# #26# #27=(por* (pnot* #6#) (pequal* (ord< #11# #11#) 't)))
    (induction #6# ((axiom #25#) (axiom #26#) (axiom #13#) (axiom #27#))
      (#11# (#6#) ((())))))

  (induction-two-cases t
    #28=(induction-context #29=(por* #6# (por* #9# (pnot* #6#))) #12# #23# #13# #14# #24#)
    (induction #6# #30=((axiom #29#) (axiom #12#) (axiom #23#) (axiom #13#) (axiom #14#) (axiom #24#))
      (#11# (#9# (pnot* #6#)) ((((x . '0))) (())))))
  (induction-reordered-basis nil #28#
    (induction #6# #30# (#11# ((pnot* #6#) #9#) ((()) (((x . '0)))))))
  (induction-mismatched-case-substitutions nil #28#
    (induction #6# #30# (#11# (#9# (pnot* #6#)) ((()) (((x . '0)))))))
)
