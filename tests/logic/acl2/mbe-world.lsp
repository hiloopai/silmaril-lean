;;; Read ACL2's mbe bodies, their logical elaboration, guards and guard obligations.
(in-package "ACL2")

(defun export-mbe (source output)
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
        (loop for fn in '(silmaril-mbe-car silmaril-mbe-fix silmaril-mbe-logic silmaril-mbe-bad)
              for body = (getpropc fn 'unnormalized-body nil world)
              collect (progn
                        (unless (and body (function-symbolp fn world) (logicp fn world))
                          (error "Missing logical definition for ~s" fn))
                        (multiple-value-bind (erp value)
                            (guard-obligation fn nil nil :limited 'top-level state)
                          (when erp (error "No guard obligation for ~s" fn))
                          ;; Name, formals, guard, translated body, the body with guard holders
                          ;; removed (the :logic code), guard status, and guard-conjecture clauses.
                          (list fn (formals fn world) (guard fn nil world) body
                                (remove-guard-holders body world)
                                (getpropc fn 'symbol-class nil world) (cadr value)))))
        ;; Guards of every callee, and the logical definitions of RETURN-LAST and IFIX.
        (list
         (loop for fn in '(return-last car consp equal integerp ifix acl2-numberp binary-+ not)
               collect (list fn (formals fn world) (guard fn nil world)))
         (loop for fn in '(return-last ifix)
               collect (list fn (formals fn world) (getpropc fn 'unnormalized-body nil world)))))
       out)
      (terpri out))))
