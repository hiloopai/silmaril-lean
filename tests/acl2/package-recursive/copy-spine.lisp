(in-package "SILMARIL-RECURSIVE")

(defun |copySpine| (xs keep)
  (if (consp xs)
      (if keep
          (cons (car xs) (|copySpine| (cdr xs) keep))
        (silmaril-recursive::|copySpine| (cdr silmaril-recursive::xs)
                                        silmaril-recursive::keep))
    nil))
