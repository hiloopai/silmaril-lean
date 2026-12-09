;;; Read ACL2's guards, translated bodies, guard status and guard obligations.
(in-package "ACL2")

(defun export-guards (source output)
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
        (loop for fn in '(silmaril-guard-add silmaril-guard-cond silmaril-guard-let
                          silmaril-guard-list silmaril-guard-bad)
              for body = (getpropc fn 'unnormalized-body nil world)
              collect (progn
                        (unless (and body (function-symbolp fn world) (logicp fn world))
                          (error "Missing logical definition for ~s" fn))
                        (multiple-value-bind (erp value)
                            (guard-obligation fn nil nil :limited 'top-level state)
                          (when erp (error "No guard obligation for ~s" fn))
                          ;; Name, formals, guard, translated body, guard status, and the
                          ;; clauses of ACL2's guard conjecture after :limited simplification.
                          (list fn (formals fn world) (guard fn nil world) body
                                (getpropc fn 'symbol-class nil world) (cadr value)))))
        ;; The guards ACL2 records for every function the examples call.
        (loop for fn in '(binary-+ cons equal acl2-numberp consp car not)
              collect (list fn (formals fn world) (guard fn nil world))))
       out)
      (terpri out))))
