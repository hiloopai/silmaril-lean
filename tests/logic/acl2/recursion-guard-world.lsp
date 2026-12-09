;;; Read the recursive samples' measures, guards, translated bodies, guard status and guard
;;; obligations, the outcome of the failed guard verification, and the callees' guards.
(in-package "ACL2")

(defun export-recursion-guards (source output)
  (let* ((state *the-live-state*)
         (world (w state)))
    (multiple-value-bind (expansions pre post live)
        (c1-certificate-evidence source state)
      (declare (ignore expansions))
      (dolist (entry (append pre post live))
        (let* ((book (if (eq (car entry) 'local) (cadr entry) entry))
               (annotations (fourth book)))
          (dolist (key '(:skipped-proofsp :axiomsp :ttags))
            (when (cdr (assoc key annotations))
              (error "Unexpected ~s annotation in ~s" key (car book)))))))
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list
        (loop for fn in '(sil-copy sil-copy-weak)
              for body = (getpropc fn 'unnormalized-body nil world)
              for justification = (getpropc fn 'justification nil world)
              collect (progn
                        (unless (and body justification (function-symbolp fn world) (logicp fn world))
                          (error "Missing recursive logical definition for ~s" fn))
                        (multiple-value-bind (erp value)
                            (guard-obligation fn nil nil :limited 'top-level state)
                          (when erp (error "No guard obligation for ~s" fn))
                          ;; Name, formals, measure, guard, translated body, guard status, and
                          ;; the clauses of ACL2's guard conjecture after :limited simplification.
                          (list fn (formals fn world) (access justification justification :measure)
                                (guard fn nil world) body (getpropc fn 'symbol-class nil world)
                                (cadr value)))))
        (list
         (f-get-global 'recursion-guard-attempts state)
         (f-get-global 'recursion-guard-classes state)
         ;; Guards and logical bodies of the callees.
         (loop for fn in '(endp car cdr true-listp listp)
               collect (list fn (formals fn world) (guard fn nil world)
                             (getpropc fn 'unnormalized-body nil world)))))
       out)
      (terpri out))))
