;; Transform the serialized Scheme stream between Hopc and Bigloo. Work on
;; Hopc's typed lexical bindings, before Bigloo expands the runtime macros.
(module hop-optimize (main main))

(define (id sym)
  (and (symbol? sym)
       (let* ((s (symbol->string sym)) (i (string-contains s "::")))
         (if i (string->symbol (substring s 0 i)) sym))))

(define (typed? sym ty)
  (and (symbol? sym)
       (eq? sym (symbol-append (id sym) ':: ty))))

(define (note kind)
  (when (getenv "HOP_FAST_TRACE") (fprint (current-error-port) "hop-fast " kind)))

;; Convert a pure two-edge recurrence to bottom-up evaluation. Both
;; dependencies must be strictly smaller and nonnegative on the recursive
;; path. Reuse the original overflow and floating-point operations.
(define (recurrence form)
  (match-case form
    ((define (?fn ?param)
       (if (<u32 ?n ?limit) ?base
           (let* ((?l (?f (-u32 ?a ?k))) (?r (?g (-u32 ?b ?j))))
             (if (fixnums? ?x ?y) (?op ?u ?v) (?slow ?p ?q)))))
     (and (typed? param 'uint32) (eq? n (id param))
          (eq? f (id fn)) (eq? g f) (eq? a n) (eq? b n)
          (fixnum? base) (uint32? limit) (uint32? k) (uint32? j)
          (>u32 k #u32:0) (>u32 j #u32:0) (<=u32 k limit) (<=u32 j limit)
          (eq? (id l) x) (eq? x u) (eq? x p)
          (eq? (id r) y) (eq? y v) (eq? y q)
          (memq op '(+fx/overflow -fx/overflow *fx/overflow))
          (memq slow '(+/overflow -/overflow */overflow))
          (let ((tab (gensym 'values)) (loop (gensym 'fill)) (i (gensym 'index)))
            (note 'recurrence)
            `(define (,fn ,param)
                (cond ((<u32 ,n ,limit) ,base)
                      ((>u32 ,n #u32:65535) ,(caddr form))
                      (else
                       (let ((,tab (make-vector (+fx 1 (uint32->fixnum ,n)) ,base)))
                         (let ,loop ((,i ,limit))
                           (let* ((,l (vector-ref ,tab (uint32->fixnum (-u32 ,i ,k))))
                                  (,r (vector-ref ,tab (uint32->fixnum (-u32 ,i ,j)))))
                             (vector-set! ,tab (uint32->fixnum ,i)
                               (if (fixnums? ,x ,y) (,op ,x ,y) (,slow ,x ,y)))
                             (if (=u32 ,i ,n)
                                 (vector-ref ,tab (uint32->fixnum ,i))
                                 (,loop (+u32 ,i #u32:1))))))))))))
    (else #f)))

(define (increment? form counter)
  (match-case form
    ((let ((?prev (uint32->int32 ?from)))
       (begin (set! ?to (int32->uint32 (+s32 ?old ?one))) ?result))
     (and (eq? counter from) (eq? from to) (eq? prev old) (eq? old result)
          (int32? one) (=s32 one #s32:1)))
    ((let ((?prev ?from)) (begin (set! ?to (+u32 ?old ?one)) ?result))
     (and (eq? counter from) (eq? from to) (eq? prev old) (eq? old result)
          (uint32? one) (=u32 one #u32:1)))
    (else #f)))

;; Extract a canonical counted loop. No effects except its body and step.
(define (counted form accept)
  (match-case form
    ((let ((?counter ?start))
       (letrec* ((?vec (js-array-vec ?arr)) (?len (js-array-ilen ?other)))
         (let ?loop () (if ?test (begin ?body ?step (?next)) (js-undefined)))))
     (and (typed? counter 'uint32) (uint32? start) (=u32 start #u32:0)
          (symbol? arr) (eq? arr other) (eq? loop next)
          (increment? step (id counter))
          (accept (id counter) arr vec len test body)))
    (else #f)))

(define (length-test? test index arr)
  (match-case test
    ((let* ((?lhs ?i) (?rhs (js-array-length ?a))) (<u32 ?l ?r))
     (and (eq? i index) (eq? a arr) (eq? (id lhs) l) (eq? (id rhs) r)))
    (else #f)))

(define (convert? expr x)
  (equal? expr
    `(cond ((flonum? ,x) ,x) ((fixnum? ,x) (fixnum->flonum ,x))
           (else (exact->inexact (js-tonumber ,x %this))))))

(define (map-op rhs sum x)
  (cond
    ((equal? rhs `(js+ ,sum ,x %this)) 0)
    (else
     (match-case rhs
       ((let* ((?lhs ?s)
               (?product (if (fixnum? ?a) (*fx/overflow ?b ?c)
                             (if (flonum? ?d) (*fl ?left ?right) (*js ?e ?f %this)))))
          (if (flonum? ?y) (+fl ?l ?r) (js-toflonum (+/overflow ?u ?v))))
        (and (eq? s sum) (eq? (id lhs) l) (eq? l u)
             (eq? (id product) y) (eq? y r) (eq? r v)
             (every (lambda (z) (eq? z x)) (list a b c d e f))
             (convert? left x) (convert? right x) 1))
       (else #f)))))

(define (fold-body body index arr vec len sum)
  (match-case body
    ((let ((?local (JS-ARRAY-INDEX-FAST-REF ?a ?i ?v ?n ?deps %this)))
       (set! ?out ?rhs) ?result)
     (and (eq? arr a) (eq? index i) (eq? v vec) (eq? len n)
          (eq? out sum) (eq? result sum)
          (map-op rhs sum (id local))))
    (else #f)))

(define (dense-fold form)
  (match-case form
    ((define (?fn ?array ?rounds) (let ((?acc ?zero)) ?outer ?sum))
     (and (typed? array 'JsArray) (typed? rounds 'uint32)
          (eq? sum (id acc)) (flonum? zero) (=fl zero 0.0) (not (pragma::bool "signbit(REAL_TO_DOUBLE($1))" zero))
          (counted outer
            (lambda (r arr v n test inner)
              (and (eq? (id array) arr)
                   (equal? test `(<u32 ,r ,(id rounds)))
                   (counted inner
                     (lambda (i a vec len bound body)
                       (and (eq? arr a) (length-test? bound i a)
                            (let ((op (fold-body body i a vec len sum))
                                  (tmp (gensym 'result)))
                              (and op
                                   (begin
                                     (note 'dense-fold)
                                     `(define (,fn ,array ,rounds)
                                        (let ((,tmp
                                                (pragma::obj "fast_fold($1,$2,$3,$4,$5)"
                                                  (js-array-vec ,arr) (js-array-ilen ,arr)
                                                  (js-array-length ,arr) ,(id rounds) (fixnum->uint32 ,op))))
                                          (if ,tmp ,tmp ,(caddr form)))))))))))))))
    (else #f)))

;; Inspect descriptors without invoking getters. If the iterator is
;; overridden, keep the entire original loop including all JS callbacks.
(define (guarded-sum arr)
  `(with-access::JsGlobalObject %this (js-symbol-iterator js-array-prototype)
    (and (eq? (js-object-proto ,arr) js-array-prototype)
         (eq? (js-get-own-property ,arr js-symbol-iterator %this) (js-undefined))
         (let ((desc (js-get-own-property js-array-prototype js-symbol-iterator %this)))
           (and (isa? desc JsValueDescriptor)
                (with-access::JsValueDescriptor desc (value)
                  (and (js-function? value)
                       (with-access::JsFunction value (info)
                         (string=? (vector-ref info 0) "@@iterator"))))))
         (pragma::obj "fast_int_sum($1,$2,$3)"
           (js-array-vec ,arr) (js-array-ilen ,arr) (js-array-length ,arr)))))

(define (iterator-fold form emit?)
  (match-case form
    ((define (?fn ?param)
       (let ((?acc 0))
         (js-array-for-of ?a
           (lambda (?arg %this) ?noop
             (let ((?local ?input))
               (set! ?s (if (fixnums? ?u ?v) (+fx/overflow ?l ?r) (js+ ?x ?y %this)))
               ?ret))
           #f %this)
         ?sum))
     (and (typed? param 'JsArray) (eq? a (id param)) (eq? arg input)
          (eq? noop #unspecified)
          (every (lambda (z) (eq? z (id acc))) (list s u l x ret sum))
          (every (lambda (z) (eq? z (id local))) (list v r y))
          (let ((tmp (gensym 'total)))
            (when emit? (note 'iterator-fold))
            `(define (,fn ,param)
               (let ((,tmp ,(guarded-sum a)))
                 (if ,tmp ,tmp ,(caddr form)))))))
    (else #f)))

;; Only inspect direct calls to sibling definitions. Hopc alpha-renames
;; lexical variables. The loop's sole write must target a distinct local.
(define (invariant-fold form folds locals)
  (match-case form
    ((let ((?index 0))
       (let ?loop ()
         (if (if (fixnum? ?n) (<fx ?i ?bound) (<js ?j ?end %this))
             (begin (begin (set! ?dst (?fn ?arr)) ?ret)
                    (let ((?prev ?k)) (begin (set! ?idx (+fx ?old 1)) ?val))
                    (?next))
             (js-undefined))))
     (and (memq fn folds) (typed? index 'long) (eq? next loop)
          (symbol? n) (eq? n bound) (eq? n end)
          (every (lambda (x) (eq? x (id index))) (list i j k idx))
          (eq? prev old) (eq? prev val) (eq? dst ret)
          (not (memq dst (list n arr i))) (not (memq i (list n arr)))
          (any (lambda (b) (and (typed? (car b) 'obj) (eq? (id (car b)) dst))) locals)
          (any (lambda (b) (and (typed? (car b) 'JsArray) (eq? (id (car b)) arr))) locals)
          (let ((tmp (gensym 'total)))
            (note 'invariant-fold)
            ;; Descriptor inspection must never run a getter. Require the
            ;; ordinary Array prototype and Hop's native iterator metadata.
            `(let ((,tmp
                    (and (fixnum? ,n) (>fx ,n 0)
                          ,(guarded-sum arr))))
               (if ,tmp (begin (set! ,dst ,tmp) (js-undefined)) ,form)))))
    (else #f)))

(define (hoist! block)
  (let ((folds (filter-map
                  (lambda (f) (and (iterator-fold f #f) (id (caadr f))))
                  block)))
    (when (pair? folds)
      (for-each
        (lambda (f)
          (match-case f
            ((define (?fn ?param) (let* ?bindings . ?body))
             (let loop ((p (cddr (caddr f))))
               (when (pair? p)
                 (let ((replacement (invariant-fold (car p) folds bindings)))
                   (when replacement (set-car! p replacement)))
                 (loop (cdr p)))))
            (else #f)))
        block))))

;; A typed expression may be discarded only if it is total and cannot read
;; the previous accumulator. Keep the whitelist small: no JS calls, object
;; reads, division, unknown procedures or assignments.
(define (pure-word? x dst)
  (cond
    ((symbol? x) (not (eq? x dst)))
    ((not (pair? x)) (or (uint32? x) (int32? x) (fixnum? x)))
    ((memq (car x) '(let let*))
     (and (list? (cadr x))
          (every (lambda (b) (pure-word? (cadr b) dst)) (cadr x))
          (every (lambda (e) (pure-word? e dst)) (cddr x))))
    (else
     (and (memq (car x) '(+u32 -u32 *u32 int32->uint32 uint32->int32
                         bit-ands32 bit-ors32 bit-xors32 bit-lshs32 bit-rshs32))
          (every (lambda (e) (pure-word? e dst)) (cdr x))))))

(define (last-value form)
  (match-case form
    ((define (?fn ?n)
       (let ((?acc ?init))
         (let ((?index ?start))
           (?binding ?lifted
             (let ?loop ()
               (if (?cmp ?lhs ?limit)
                   (begin (begin (set! ?dst ?expr) ?out) ?step (?next))
                   (js-undefined)))))
         ?result))
     (and (memq binding '(letrec letrec*)) (eq? (id n) limit)
          (typed? index 'uint32)
          (or (and (typed? n 'uint32) (eq? cmp '<u32) (eq? lhs (id index)))
              (and (typed? n 'int32) (eq? cmp '<s32)
                   (equal? lhs `(uint32->int32 ,(id index)))))
          (uint32? start) (=u32 start #u32:0)
          (or (typed? acc 'int32) (typed? acc 'uint32))
          (eq? dst (id acc)) (eq? dst out) (eq? dst result)
          (eq? loop next) (increment? step (id index))
          (pure-word? expr dst)
          (every (lambda (b) (pure-word? (cadr b) dst)) lifted)
          (begin
            (note 'last-value)
            `(define (,fn ,n)
               (let ((,acc ,init))
                 (let ((,index ,start))
                   (,binding ,lifted
                     (when (,cmp ,lhs ,limit)
                       (set! ,(id index)
                         (-u32 ,(if (eq? cmp '<s32) `(int32->uint32 ,limit) limit) #u32:1))
                       (set! ,dst ,expr))))
                 ,dst)))))
    (else #f)))

;; Match both data-slot arms of Hop's property cache. The miss arm may
;; execute arbitrary JS and stays in the original loop.
(define (slot-step form target)
  (match-case form
    ((let ((?obj ?source))
       (with-access::JsObject ?owner (cmap elements)
         (cond ((eq? cmap (js-pcache-imap (js-pcache-ref %pcache ?cache)))
                (let* ((?i (js-pcache-iindex (js-pcache-ref %pcache ?ci))))
                  (let ((?v (js-object-inline-ref ?a ?index)))
                    (js-object-inline-set! ?b ?idx
                      (if (fixnum? ?x) (?op ?arg) ?fallback))
                    ?result)))
               ((eq? cmap (js-pcache-cmap (js-pcache-ref %pcache ?cc)))
                (let* ((?els elements) (?j (js-pcache-cindex (js-pcache-ref %pcache ?cj))))
                  (let ((?w (vector-ref ?vec ?slot)))
                    (vector-set! ?vector ?offset
                      (if (fixnum? ?y) (?other ?rhs) ?slow))
                    ?out)))
               (else ?miss))))
     (and (eq? source target) (eq? obj owner) (eq? a obj) (eq? b obj)
          (fixnum? cache) (=fx cache ci) (=fx cache cc) (=fx cache cj)
          (eq? index i) (eq? idx i) (eq? slot j) (eq? offset j)
          (eq? els vec) (eq? els vector)
          (eq? v x) (eq? v arg) (eq? v result)
          (eq? w y) (eq? w rhs) (eq? w out)
          (eq? op other) (memq op '(js-int53-inc js-int53-dec))
          (cons cache (if (eq? op 'js-int53-inc) 1 -1))))
    (else #f)))

;; Combine one or two updates of the same unboxed property. A map hit
;; proves the slot is ordinary writable data. Bound every intermediate
;; value by 2^51 + 2 * UINT32_MAX, well inside the JS safe integer range.
(define (slot-arm steps obj n inline?)
  (let* ((mapping (if inline? 'js-pcache-imap 'js-pcache-cmap))
         (offset (if inline? 'js-pcache-iindex 'js-pcache-cindex))
         (slot (lambda (s) `(,offset (js-pcache-ref %pcache ,(car s)))))
         (index (slot (car steps)))
         (delta (apply + (map cdr steps)))
         (v (gensym 'value))
         (updated `(+fx ,v (*fx ,delta (uint32->fixnum ,n)))))
    `(and ,@(map (lambda (s) `(eq? cmap (,mapping (js-pcache-ref %pcache ,(car s))))) steps)
          ,@(map (lambda (s) `(=fx ,index ,(slot s))) (cdr steps))
          (let ((,v ,(if inline?
                         `(js-object-inline-ref ,obj ,index)
                         `(vector-ref elements ,index))))
            (and (fixnum? ,v) (<fx ,v 2251799813685248) (>fx ,v -2251799813685248)
                 (begin
                   ,(cond ((=fx delta 0) #unspecified)
                          (inline? `(js-object-inline-set! ,obj ,index ,updated))
                          (else `(vector-set! elements ,index ,updated)))
                   #t))))))

(define (slot-steps body target)
  (match-case body
    ((begin ?a ?b (js-undefined))
     (list (slot-step a target) (slot-step b target)))
    ((begin ?a (js-undefined)) (list (slot-step a target)))
    (else (list (slot-step body target)))))

(define (slot-loop form)
  (match-case form
    ((define (?fn ?param)
       (let ((?obj ?make))
         (let ((?counter ?start))
           (let ?loop ()
             (if (<u32 ?i ?n) (begin ?body ?step (?next)) (js-undefined))))
         ?result))
     (and (typed? obj 'JsObject) (eq? result (id obj))
          (typed? param 'uint32) (eq? n (id param))
          (typed? counter 'uint32) (eq? i (id counter))
          (uint32? start) (=u32 start #u32:0)
          (eq? next loop) (increment? step i)
          (let ((steps (slot-steps body result)))
            (and (every pair? steps)
                 (begin
                   (note 'slot-loop)
                   `(define (,fn ,param)
                      (let ((,obj ,make))
                        (unless (or (=u32 ,n #u32:0)
                                    (with-access::JsObject ,result (cmap elements)
                                      (or ,(slot-arm steps result n #t)
                                          ,(slot-arm steps result n #f))))
                          ,(caddr (caddr form)))
                        ,result)))))))
    (else #f)))

;; The optional source pass supplies a scalar loop over packed doubles.
;; Match the original typed call site before introducing any speculative load.
(define plans '())

(define (packed-loop loop arr rounds size fields writes code)
  (let ((width (length fields)))
    `(if (and (>u32 ,rounds #u32:0)
              (=fx (uint32->fixnum (js-array-length ,arr)) ,size)
              (=fx (uint32->fixnum (js-array-ilen ,arr)) ,size))
         (let ((rows (js-array-vec ,arr))
               (packed (make-vector ,(*fx size width) #f))
               (keys (vector ,@(map (lambda (k) `(js-string->jsstring ,k)) fields))))
           (if (let check ((i 0))
                 (or (=fx i ,size)
                     (let ((row (vector-ref rows i)))
                       (and (object? row) (eq? (object-class row) JsObject)
                            (let distinct ((j 0))
                              (or (=fx j i)
                                  (and (not (eq? row (vector-ref rows j)))
                                       (distinct (+fx j 1)))))
                            (let load ((j 0))
                              (or (=fx j ,width)
                                  (let ((desc (js-get-own-property row (vector-ref keys j) %this)))
                                    (and (isa? desc JsValueDescriptor)
                                         (with-access::JsValueDescriptor desc (writable value)
                                           (and writable (or (flonum? value) (fixnum? value))
                                                (begin
                                                  (vector-set! packed (+fx (*fx i ,width) j) value)
                                                  (load (+fx j 1)))))))))
                            (check (+fx i 1))))))
               (begin
                 (pragma::obj ,code packed ,rounds)
                 (let store ((i 0))
                   (when (<fx i ,size)
                     (let ((row (vector-ref rows i)))
                       ,@(map (lambda (j)
                                `(js-put! row (vector-ref keys ,j)
                                   (vector-ref packed (+fx (*fx i ,width) ,j)) #t %this))
                              writes))
                     (store (+fx i 1))))
                 (js-undefined))
               ,loop))
         ,loop)))

(define (uses? tree sym)
  (and (pair? tree)
       (or (eq? (car tree) sym) (uses? (car tree) sym) (uses? (cdr tree) sym))))

(define (numeric-loops! block)
  (for-each
    (lambda (plan)
      (match-case plan
        ((?caller ?callee ?pos ?size ?dt ?fields ?writes ?sqrt? ?code)
         (when (any (lambda (f)
                      (match-case f
                        ((define (?fn ?xs ?delta) ?body)
                         (and (eq? (id fn) callee) (typed? xs 'JsArray)
                              (typed? delta 'double)
                              (or (not sqrt?) (uses? body 'js-math-sqrtfl))))
                        (else #f))) block)
           (for-each
             (lambda (f)
               (match-case f
                 ((define (?fn ?n)
                    (let ((?a (js-vector->jsarray (vector . ?items) %this))) . ?body))
                  (when (and (eq? (id fn) caller) (typed? n 'uint32) (typed? a 'JsArray)
                             (=fx (length items) size))
                    (let walk ((p (cddr (caddr f))))
                      (when (pair? p)
                        (match-case (car p)
                          ((let ((?idx ?zero))
                             (let ?label ()
                               (if (<u32 ?i ?limit)
                                   (begin (?proc ?arr ?step) ?inc (?next))
                                   (js-undefined))))
                           (when (and (uint32? zero) (=u32 zero #u32:0)
                                      (typed? idx 'uint32) (eq? i (id idx))
                                      (eq? limit (id n)) (eq? label next)
                                      (string-suffix? (string-append ":" (number->string pos))
                                                      (symbol->string label))
                                      (eq? proc callee) (eq? arr (id a))
                                      (flonum? step) (= step dt) (increment? inc i))
                             (note 'packed-loop)
                             (set-car! p (packed-loop (car p) arr limit size fields writes code))))
                          (else #f))
                        (walk (cdr p))))))
                 (else #f))) block)))))
    plans))

(define (visit! x)
  (when (pair? x)
    (unless (memq (car x) '(quote quasiquote))
      (when (and (eq? (car x) 'let) (null? (cadr x))) (hoist! (cddr x)) (numeric-loops! (cddr x)))
      (let ((replacement (and (eq? (car x) 'define)
                              (or (slot-loop x) (last-value x) (recurrence x) (dense-fold x) (iterator-fold x #t)))))
        (if replacement
            (set-cdr! x (cdr replacement))
            (let loop ((p x))
              (when (pair? p) (visit! (car p)) (loop (cdr p)))))))))

(define (main args)
  (when (getenv "HOP_NUMERIC_PLANS")
    (call-with-input-file (getenv "HOP_NUMERIC_PLANS")
      (lambda (in)
        (let read-plan ((plan (read in)))
          (unless (eof-object? plan)
            (set! plans (cons plan plans))
            (read-plan (read in)))))))
  (let loop ()
    (let ((s (read)))
      (unless (eof-object? s)
        (let ((x (string->obj s)))
          (when (and (pair? x) (eq? (car x) 'module))
            (set-cdr! x (cons (cadr x)
                              (cons '(extern (include "fast.h")) (cddr x)))))
          (visit! x)
          (write (obj->string x))
          (loop))))))
