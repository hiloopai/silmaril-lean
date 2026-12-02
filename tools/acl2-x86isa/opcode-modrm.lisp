;;; Export logical metadata lookups and small array-read observations.
(in-package "ACL2")

(load (merge-pathnames "logical-schema.lisp" *load-truename*))

(defun c3-export-opcode-modrm (source output)
  (let* ((state *the-live-state*)
         (world (w state))
         (query 'x86isa::one-byte-opcode-modr/m-p$inline)
         (aref 'aref1)
         (names (list query 'x86isa::64-bit-mode-one-byte-opcode-modr/m-p$inline
                      'x86isa::32-bit-mode-one-byte-opcode-modr/m-p$inline
                      aref 'default 'header 'assoc-equal 'assoc-keyword
                      'eq 'null 'not 'endp 'atom)))
    (c3-logical-certificate source state)
    (with-open-file (out output :direction :output :if-exists :error :external-format :utf-8)
      (c3-json-term
       (list (loop for name in names
                   collect (list (c3-schema-signature name world) (c3-schema-body name world)))
             (loop for mode in '(0 1) collect
                   (loop for opcode below 256
                         collect (c3-schema-logical-call query (list mode opcode) world)))
             (loop for args in
                   '((0 -1) (0 256) (0 257) (0 :header) (0 nil) (0 t)
                     (0 1/2) (0 #c(1 1)) (0 #\A) (0 "byte") (0 (1 . 2))
                     (1 -1) (1 256) (1 :header) (1 nil) (1 1/2)
                     (0 98) (1 98) (2 98) (-1 98) (1/2 98) (nil 98)
                     (:bad 98) ((0 . 0) 98) (#c(0 1) 98) ("0" 98))
                   collect (append args (list (c3-schema-logical-call query args world))))
             (loop for (array index) in
                   '((((:header :dimensions (1) :default :missing) (0 . t) (0 . 3)) 0)
                     (((:header :dimensions (1) :default :missing) (0 . nil)) 0)
                     (((:header :dimensions (1) :default :missing) (0 . t)) :header)
                     (((:header :dimensions (1) :default :missing) (0 . t)) 1)
                     (((:header :default 0) (1/2 . t) (-1 . :negative)) 1/2)
                     (((:header :default 0) (1/2 . t) (-1 . :negative)) -1)
                     (((2 . t) . :bad-tail) 1)
                     (((2 . t) . :bad-tail) 2)
                     ((:bad-element (nil . t)) nil)
                     (((:header :default . :bad-tail)) 0)
                     (:bad 0))
                   collect (list array index
                                 (c3-schema-logical-call aref (list :ignored array index) world))))
       out)
      (terpri out))))
