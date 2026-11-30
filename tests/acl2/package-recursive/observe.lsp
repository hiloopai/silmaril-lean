(include-book "copy-spine")

(assert-event
 (let* ((fn 'silmaril-recursive::|copySpine|)
        (justification (getpropc fn 'justification nil (w state))))
   (and
    (equal (getpropc fn 'formals nil (w state))
           '(silmaril-recursive::xs silmaril-recursive::keep))
    (eq 'silmaril-recursive::consp 'common-lisp:consp)
    (eq 'silmaril-recursive::cdr 'common-lisp:cdr)
    (eq 'silmaril-recursive::car 'common-lisp:car)
    (eq 'silmaril-recursive::cons 'common-lisp:cons)
    (equal (getpropc fn 'unnormalized-body nil (w state))
           '(common-lisp:if (common-lisp:consp silmaril-recursive::xs)
             (common-lisp:if silmaril-recursive::keep
               (common-lisp:cons (common-lisp:car silmaril-recursive::xs)
                 (silmaril-recursive::|copySpine| (common-lisp:cdr silmaril-recursive::xs)
                                                  silmaril-recursive::keep))
               (silmaril-recursive::|copySpine| (common-lisp:cdr silmaril-recursive::xs)
                                                silmaril-recursive::keep))
             'nil))
    (equal (access justification justification :measure) '(acl2-count silmaril-recursive::xs))
    (eq (access justification justification :mp) 'o-p)
    (eq (access justification justification :rel) 'o<)
    (equal (silmaril-recursive::|copySpine| '(4 7 . 9) t) '(4 7))
    (equal (silmaril-recursive::|copySpine| '(4 7 . 9) nil) nil))))

(value-triple :silmaril-recursive-package-check-passed)
(quit)
