#import "common.typ": *

= The logic #fltl4 <sec-fltl4>

FLTL interprets LTL formulae over finite traces.
That is the right reading for a _completed_ run of a program that terminated and where no more new events are expected. However, it is a wrong approach for runtime verification, where the trace in hand is a _prefix_ of a run still being produced, i.e. the next event has not arrived yet.
Two failures follow:
- the strong next $bold(X) phi$ has to infer;
- and a two-valued verdict can never be provisional.

The second aspect shows that with only $top$ and $bot$ available, every verdict is final.
A two-valued semantics must commit after each event even when the run could still go either way.
Take the request/acknowledge property $φ ≡ bold(G) (r -> bold(F) a)$ of @fig-futures. If the prefix
ends on a request $r$, FLTL evaluates $phi$ to $bot$, but it is too early to say that. $bot$ reads as
_the property is violated_, whereas here we are simply still waiting for the acknowledgement $a$,
which may well arrive later. The honest answer is not a definitive false but something weaker:
_false so far_, or _possibly true_.

This is what #fltl4 provides. It keeps the operators of FLTL and its complementation, and changes
one thing only: instead of two truth values it uses four, the domain $bb(B)_4$. Each of $top$ and
$bot$ is split in two, a definitive verdict and a presumable one, so that a monitor can answer
_true (or false) for now_ while leaving room for the rest of the run.


#figure(
  placement: top,
  diagram(
    spacing: (3.4em, 2.1em),
    node-outset: 0pt,

    // ── an observed run of φ ≡ G(r → F a) ───────────────────
    tdot((0, 0), name: <f0>),
    tdot((1, 0), name: <f1>),
    tdot((2, 0), name: <f2>),
    edge(<f0>, <f1>, stroke: cgray + 1pt),
    edge(<f1>, <f2>, stroke: cgray + 1pt),
    node((0, -.55), dtext(size: .82em, $r$)),
    node((1, -.55), dtext(size: .82em, $a$)),
    node((2, -.55), dtext(size: .82em, $r$)),

    // ── the verdict FLTL emits after each event ─────────────
    node((-1, .55), dtext(fill: caxis, size: .74em)[FLTL verdict]),
    node((0, .55), text(fill: credD, size: .95em, $bot$)),
    node((1, .55), text(fill: ctealD, size: .95em, $top$)),
    node((2, .55), text(fill: credD, size: .95em, $bot$)),

    // ── two continuations of the same prefix ────────────────
    vpill((4, -.9), $top$, cteal, [request served], name: <fu>),
    vpill((4, .9), $bot$, cred, [never served], name: <fd>),
    edge(
      <f2>,
      <fu>,
      "-->",
      elbl($dots a dots$, caxis),
      label-side: left,
      stroke: (paint: caxis, dash: "dashed", thickness: .8pt),
    ),
    edge(
      <f2>,
      <fd>,
      "-->",
      elbl($r^ω$, caxis),
      label-side: right,
      stroke: (paint: caxis, dash: "dashed", thickness: .8pt),
    ),
  ),
  caption: [
    $φ ≡ bold(G) (r -> bold(F) a)$ on a run that keeps requesting. The two continuations of the same prefix disagree, so no final verdict is warranted.
  ],
) <fig-futures>

== Maxims for Runtime Verification

The four maxims below say precisely what we expect from such a semantics.

+ *Existential next.* Saying "$φ$ holds at the next step" presupposes that a next
  step exists — and on a finite trace we may have run out of events. The
  logic therefore needs a _strong_ next $bold(X)$, which refuses to hold when the
  trace stops here, alongside the _weak_ next $overline(bold(X))$, which accepts
  it.

+ *Complementation by negation.* Negating a formula must really flip its verdict:
  $not φ$ evaluates to the complement of $φ$'s verdict, and that complement is
  always a _different_ value. No verdict may be its own complement — which is why
  a single "don't know" value will not do, and why the presumable verdicts come in the pair `potentially` $⊤$ / `potentially` $⊥$.

+ *Impartiality.* A monitor must not jump to conclusions. As long as some
  infinite continuation of what we have seen so far would lead to a different
  answer, the trace must not be given a final $⊤$ or $⊥$; the most it may say is
  "true (false) so far".

+ *Anticipation.* Conversely, a monitor must not sit on a conclusion it can
  already draw. The moment every infinite continuation agrees on one verdict, the
  finite trace must already be evaluated to that verdict.

== Syntax and Semantics


#let b4-def = $ bb(B)_4 = { top, top^p, bot^p, bot } $
#let b4-order = $ bot subset.sq bot^p subset.sq top^p subset.sq top $

#let b4-compl = $
  overline(top) = bot quad overline(top^p) = bot^p quad overline(bot^p) = top^p quad overline(bot) = top
$

#definition([Truth domain $bb(B)_4$], label: <def:b4>)[
  The truth domain of #fltl4 is the four valued set
  #b4-def
  where $top$ (resp. $bot$) denotes the definitive verdict _true_ (resp. _false_) and
  $top^p$ (resp. $bot^p$) the presumable verdict _presumably true_ (resp.
  _presumably false_). It is a finite distributive de Morgan lattice
  $(bb(B)_4, subset.sq.eq)$, hence a truth domain in the sense of @def:truth-dom[-], along the order:
  #b4-order
  with $inter.sq$ and $union.sq$ the meet and join of that order, and with
  complementation defined as:
  #b4-compl
]

#let b4-not-boolean-top = $top^p union.sq overline(top^p) = top^p union.sq bot^p = top^p != top$
#let b4-not-boolean-bot = $bot^p inter.sq overline(bot^p) = bot^p != bot$

#proposition()[
  The $bb(B)_4$ is _not_ a Boolean lattice: the presumable verdicts satisfy
  #b4-not-boolean-top, and dually
  #b4-not-boolean-bot. This is precisely what lets a monitor
  report a verdict that is not yet final.
]

#let fltl4-syntax = $
  φ, ψ ::= "true" | "false" | p | ¬ φ | φ and ψ | φ or ψ | bold(X) φ | overline(bold(X)) φ
  | φ until ψ | φ release ψ | bold(F) φ | bold(G) φ
$

#definition([Syntax of #fltl4 formulae], label: <def:fltl4-syntax>)[
  Let $Σ = 2^bold("AP")$ be the finite alphabet built over a finite set of atomic
  propositions $bold("AP")$, with $p ∈ bold("AP")$ an atomic proposition and
  $a ∈ Σ$ a letter. The set of #fltl4 formulae is inductively defined by the following
  grammar:
  #fltl4-syntax
  In contrast to LTL (@def:ltl-syntax[-]), the constants range over the whole of
  $bb(B)_4$, which is often considered in the context of multi-valued logics , and $bold(F)$ and $bold(G)$ are taken as primitive operators rather than
  as abbreviations.
]

#let fltl4-sem = align(center)[
  #grid(
    columns: (auto, auto),
    column-gutter: 2.2em,
    row-gutter: 1.4em,
    align: left,
    [
      #fgrp[Boolean constants]
      $
         sem(w tack.rr "true") & = top \
        sem(w tack.rr "false") & = bot
      $
    ],
    [
      #fgrp[Boolean combinations]
      $
             sem(w tack.rr ¬φ) & = overline(sem(w tack.rr φ)) \
         sem(w tack.rr φ or ψ) & = sem(w tack.rr φ) union.sq sem(w tack.rr ψ) \
        sem(w tack.rr φ and ψ) & = sem(w tack.rr φ) inter.sq sem(w tack.rr ψ)
      $
    ],

    [
      #fgrp[atomic propositions]
      $
         sem(w tack.rr p) & = cases(
                              top & "if " p in w_1,
                              bot & "if " p in.not w_1
                            ) \
        sem(w tack.rr ¬p) & = cases(
                              top & "if " p in.not w_1,
                              bot & "if " p in w_1
                            )
      $
    ],
    [
      #fgrp[(weak) next]
      $
                  sem(w tack.rr bold(X) φ) & = cases(
                                               sem(w^2 tack.rr φ) & "if " abs(w) > 1,
                                               text(fill: cteal, bot^p) & "else"
                                             ) \
        sem(w tack.rr overline(bold(X)) φ) & = cases(
                                               sem(w^2 tack.rr φ) & "if " abs(w) > 1,
                                               text(fill: cteal, top^p) & "else"
                                             )
      $
    ],
  )

  #block(width: 100%)[
    #align(left, fgrp[until/release])
    $
        sem(w tack.rr φ until ψ) & = union.sq.big_(1 <= i <= abs(w)) (
                                     sem(w^i tack.rr ψ) inter.sq inter.sq.big_(1 <= j < i) sem(w^j tack.rr φ)
                                   )
                                   union.sq (
                                     text(fill: cteal, bot^p) inter.sq inter.sq.big_(1 <= i <= abs(w)) sem(w^i tack.rr φ)
                                   ) \
                                 \
      sem(w tack.rr φ release ψ) & = inter.sq.big_(1 <= i <= abs(w)) (
                                     sem(w^i tack.rr ψ) union.sq union.sq.big_(1 <= j < i) sem(w^j tack.rr φ)
                                   )
                                   inter.sq (
                                     text(fill: cteal, top^p) union.sq union.sq.big_(1 <= i <= abs(w)) sem(w^i tack.rr φ)
                                   )
    $

    #align(left, fgrp[finally/globally])
    $
      sem(w tack.rr bold(F) φ) & = text(fill: cteal, bot^p) union.sq union.sq.big_(1 <= i <= abs(w)) sem(w^i tack.rr φ) \
      sem(w tack.rr bold(G) φ) & = text(fill: cteal, top^p) inter.sq inter.sq.big_(1 <= i <= abs(w)) sem(w^i tack.rr φ)
    $
  ]
]

#figure(
  placement: top,
  fltl4-sem,
  caption: [Semantics of #fltl4 formulae over a non-empty finite trace $w = w_1 dots w_(abs(w)) ∈ Σ^+$],
) <fig-fltl4-sem>

#todo(position: "inline")[Semantics equivalence between F, G and U, R ??]


#let fltl4-sem-sig = $
  sem(- tack.rr -) : Σ^+ × #fltl4 -> bb(B)_4
$

#definition([Semantics of #fltl4], label: <def:fltl4-sem>)[
  The truth value of an #fltl4 formula $φ$, denoted with $sem(w tack.rr φ)$, is given by the function
  #fltl4-sem-sig
  which is defined inductively as shown in @fig-fltl4-sem.
]

Where FLTL falls back on $bot$ and $top$ when the trace runs out (@fig-fltl4-sem, cases
$abs(w) = 1$ for the next operators, and the second disjunct of until/release), #fltl4
falls back on the presumable verdicts $bot^p$ and $top^p$ instead. A definitive verdict
is therefore emitted only when the observed prefix alone already settles the formula,
which is what impartiality asks for.

== Monitor as a Mealy machine

A _state machine_ is a procedure that consumes the input letter by letter and outputs the semantics of the trace read so far with respect to the formula the monitor was built for.
For each temporal formula registered to the `monitor` it is then compiled into a Mealy machine, also called #acr("FSM").

#let mealy-tuple = $cal(M) = (S, s_0, Σ, Γ, δ)$
#let mealy-delta = $delta : Sigma times S -> Gamma times S$

#definition("Mealy machine", label: <def:mealy>)[
  A Mealy machine is a tuple  #mealy-tuple:
  - $S$ a finite set of states,
  - a start state $s_0 ∈ S$,
  - Σ is a finite set called the input alphabet,
  - Γ is the output alphabet and,
  - #mealy-delta is the transition function.
]

we are now ready to define the monitor  #acr("FSM") #M4 computing the #fltl4 semantics in @def:fltl4-sem[-].

#let m4-tuple = $cal(M)_4^phi = (S, s_0, Σ, bb(B)_4, delta_4)$

#let m4-delta = grid(
  columns: (1fr, 1fr),
  column-gutter: 1.5em,
  $
         delta_4 (a, "true") & = (top, "true") \
        delta_4 (a, "false") & = (bot, "false") \
              delta_4 (a, p) & = cases(
                                 (top, "true") & "if " p in a,
                                 (bot, "false") & "else"
                               ) \
          delta_4 (a, not p) & = cases(
                                 (bot, "false") & "if " p in a,
                                 (top, "true") & "else"
                               ) \
     delta_4 (a, phi or psi) & = (v_phi union.sq v_psi, "nrm" (phi' or psi')) \
    delta_4 (a, phi and psi) & = (v_phi inter.sq v_psi, "nrm" (phi' and psi'))
  $,
  $
              delta_4 (a, X phi) & = (bot^p, phi) \
    delta_4 (a, overline(X) phi) & = (top^p, phi) \
          delta_4 (a, phi U psi) & = delta_4 (a, psi or (phi and X (phi U psi))) \
          delta_4 (a, phi R psi) & = delta_4 (a, psi and (phi or overline(X) (phi R psi))) \
              delta_4 (a, F phi) & = delta_4 (a, phi or X F phi) \
              delta_4 (a, G phi) & = delta_4 (a, phi and overline(X) G phi)
  $,
)

#definition([#acr("FSM") #M4], label: <def:m4>)[
  A `monitor` for #fltl4 is defined by the tuple #m4-tuple with the following transition function:

  #m4-delta
  where _nrm_ is a normalisation function, let unspecified yet, of a formula $phi$ that eliminate any redundancy present in the formula.
]

#example("Mealy construction", label: <ex:m4-req-ack>)[
  Take the request/acknowledge property of @fig-futures over $bold("AP") = {r, a}$, with the
  two-letter alphabet $Σ = {r, a}$ writing $r := {r}$ for a request and $a := {a}$ for an
  acknowledgement. Reading $r -> bold(F) a$ as $¬ r or bold(F) a$, @def:m4[-] unfolds
  $bold(G)(r -> bold(F) a) = (¬ r or bold(F) a) and overline(bold(X)) bold(G)(r -> bold(F) a)$,
  and yields the four transitions
  $
                  delta_4(a, bold(G)(r -> bold(F) a)) & = (top^p, bold(G)(r -> bold(F) a)) \
                  delta_4(r, bold(G)(r -> bold(F) a)) & = (bot^p, bold(F) a and bold(G)(r -> bold(F) a)) \
    delta_4(a, bold(F) a and bold(G)(r -> bold(F) a)) & = (top^p, bold(G)(r -> bold(F) a)) \
    delta_4(r, bold(F) a and bold(G)(r -> bold(F) a)) & = (bot^p, bold(F) a and bold(G)(r -> bold(F) a))
  $
  The pending $bold(F) a$ is the memory of a request awaiting its acknowledgement, and $"nrm"$
  closes the state space by collapsing a second request onto that same obligation. The $top^p$
  of each output and the $bold(G)(r -> bold(F) a)$ carried into each successor both come from
  the $overline(bold(X)) bold(G)(r -> bold(F) a)$ of the unfolding, which is why the globally
  never expires and never commits.

  #v(.3em)
  #align(center, diagram(
    spacing: (7.6em, 2.4em),
    node-outset: 2pt,
    sbox((0, 0), $bold(G)(r -> bold(F) a)$, cteal, name: <q0>),
    sbox((1, 0), $bold(F) a and bold(G)(r -> bold(F) a)$, cpurpD, name: <q1>),
    edge(<q0>, <q1>, "->", elbl($r | bot^p$, credD), bend: 32deg, stroke: cgray + .7pt),
    edge(<q1>, <q0>, "->", elbl($a | top^p$, ctealD), bend: 32deg, stroke: cgray + .7pt),
    edge(<q0>, <q0>, "->", elbl($a | top^p$, ctealD), bend: 130deg, stroke: cgray + .7pt),
    edge(<q1>, <q1>, "->", elbl($r | bot^p$, credD), bend: -130deg, stroke: cgray + .7pt),
  ))
  #v(.3em)

  No state emits $top$ or $bot$: no finite prefix settles this property, and the machine only
  ever reports _presumably_ true or false, as impartiality demands.
]

Following the characterization of #fltl4, we can etablish a correspondance between #fltl4 semantics and #acr("FSM") $cal(M)$.

#let empty-verdict = $
  v_ϵ ("true") & = top, & quad v_ϵ (bold(X) phi) & = bot^p, & quad v_ϵ (overline(bold(X)) phi) & = top^p, \
  v_ϵ ("false") & = bot, & quad v_ϵ (phi until psi) & = bot^p, & quad v_ϵ (phi release psi) & = top^p, \
  v_ϵ (p) & = bot, & quad v_ϵ (bold(F) phi) & = bot^p, & quad v_ϵ (bold(G) phi) & = top^p, \
  v_ϵ (¬ phi) & = overline(v_ϵ (phi)), & quad v_ϵ (phi or psi) & = v_ϵ (phi) union.sq v_ϵ (psi), & quad v_ϵ (phi and psi) & = v_ϵ (phi) inter.sq v_ϵ (psi).
$

#definition([Verdict on the empty trace], label: <def:empty-verdict>)[
  The verdict of an #fltl4 formula on the empty trace is given by the map $v_ϵ : #fltl4 -> bb(B)_4$, defined by
  induction on the formula:
  #empty-verdict
  We extend @def:fltl4-sem[-] to the empty trace by setting $sem(ϵ tack.rr phi) = v_ϵ (phi)$.
]

These are the values the clauses of @fig-fltl4-sem give when $abs(w) = 0$, reading $p ∈ w_1$ as false: an empty
join is $bot$, an empty meet is $top$, and the next operators fall back on $bot^p$ and $top^p$. In particular
$v_ϵ (¬ p) = top$.

#let m4-run = $
  delta_4^* (ϵ, phi) = (v_ϵ (phi), phi) quad quad
  delta_4^* (a, phi) = delta_4 (a, phi) quad quad
  delta_4^* (a rho, phi) = delta_4^* (rho, delta_4 (a, phi)_s)
$

#definition([Run of #M4], label: <def:m4-run>)[
  Write $(-)_o$ and $(-)_s$ for the projections of $bb(B)_4 times S$ on the output and on the
  state. The _run_ of #M4 is the map $delta_4^* : Σ^* times S -> bb(B)_4 times S$ defined by
  induction on the word, for $a ∈ Σ$ and $rho ∈ Σ^+$:
  #m4-run
  so $delta_4^* (rho, phi)_o$ is the verdict emitted on the last letter of $rho$, and
  $delta_4^* (rho, phi)_s$ the residual reached after it. On the empty trace, no letter is read and the verdict is
  $v_ϵ (phi)$ (@def:empty-verdict[-]).
]

#let m4-correct = $
  delta_4^* (rho, phi)_o = sem(rho tack.rr phi)
$

// the justification of a step in a chain of equalities
#let why = body => text(size: .85em, fill: cgray)[(#body)]

// a case of an induction, boxed
#let icase = body => box(
  stroke: .6pt + caxis,
  inset: (x: .4em, y: .25em),
  outset: (y: .1em),
  radius: 2pt,
  body,
)

The correctness of #M4 rests on four facts: every formula can be put in negation normal form, the normalisation
preserves the semantics, the temporal operators unfold on a trace, and reading one letter turns a formula into its
residual.

#let nnf-equiv = $
  forall w ∈ Σ^*. #h(.2em) sem(w tack.rr "nnf"(phi)) = sem(w tack.rr phi)
$

#lemma([Negation normal form], label: <lem:nnf>)[
  A formula is in _negation normal form_ (NNF) when negation is only applied to atomic propositions. Let $"nnf"$ be the
  map that pushes negations towards the atoms, using $¬ ¬ phi equiv phi$, the De Morgan laws, and the dualities
  between $"true"$ and $"false"$, $bold(X)$ and $overline(bold(X))$, $until$ and $release$, $bold(F)$ and
  $bold(G)$. Then, for every #fltl4 formula $phi$,
  #nnf-equiv
]

#let nrm-equiv = $
  forall w ∈ Σ^*. #h(.2em) sem(w tack.rr "nrm"(chi)) = sem(w tack.rr chi)
$

#lemma([Normalisation], label: <lem:nrm>)[
  The normalisation function $"nrm"$ of @def:m4[-] keeps formulae in negation normal form and preserves their
  semantics: for every #fltl4 formula $chi$ in negation normal form,
  #nrm-equiv
]

#let fltl4-expansion = $
  sem(w tack.rr phi until psi) & = sem(w tack.rr psi or (phi and bold(X) (phi until psi))), & quad
  sem(w tack.rr bold(F) phi) & = sem(w tack.rr phi or bold(X) bold(F) phi), \
  sem(w tack.rr phi release psi) & = sem(w tack.rr psi and (phi or overline(bold(X)) (phi release psi))), & quad
  sem(w tack.rr bold(G) phi) & = sem(w tack.rr phi and overline(bold(X)) bold(G) phi).
$

#lemma([Expansion laws], label: <lem:expansion>)[
  For all #fltl4 formulae $phi, psi$ and every non-empty trace $w ∈ Σ^+$,
  #fltl4-expansion
]
#proof[
  Let $n = abs(w)$, and write $x_i = sem(w^i tack.rr phi)$ and $y_i = sem(w^i tack.rr psi)$ for $1 <= i <= n$.
  By @fig-fltl4-sem, when $n = 1$ we have $sem(w tack.rr bold(X) chi) = bot^p$ and
  $sem(w tack.rr overline(bold(X)) chi) = top^p$ for every $chi$; when $n > 1$ we have
  $sem(w tack.rr bold(X) chi) = sem(w tack.rr overline(bold(X)) chi) = sem(w^2 tack.rr chi)$, and
  $(w^2)^i = w^(i + 1)$ for $1 <= i < n$.
  - #icase($phi until psi$) #h(.4em) By @fig-fltl4-sem,
    $
      sem(w tack.rr phi until psi) = union.sq.big_(1 <= i <= n) (
        y_i inter.sq inter.sq.big_(1 <= j < i) x_j
      ) union.sq (bot^p inter.sq inter.sq.big_(1 <= i <= n) x_i).
    $
    If $n = 1$, the meet over ${j | 1 <= j < 1} = emptyset$ is $top$, hence
    $
      sem(w tack.rr phi until psi) & = (y_1 inter.sq top) union.sq (bot^p inter.sq x_1) \
      & = y_1 union.sq (x_1 inter.sq bot^p) && quad #why[by commutativity of $inter.sq$] \
      & = sem(w tack.rr psi) union.sq (
        sem(w tack.rr phi) inter.sq sem(w tack.rr bold(X) (phi until psi))
      ) && quad #why[as $n = 1$] \
      & = sem(w tack.rr psi or (phi and bold(X) (phi until psi))).
    $
    If $n > 1$, we isolate the term $i = 1$ of the join and factor $x_1$ out of the other terms, by distributivity
    of $bb(B)_4$:
    $
      sem(w tack.rr phi until psi) & = y_1 union.sq (
        x_1 inter.sq (
          union.sq.big_(2 <= i <= n) (y_i inter.sq inter.sq.big_(2 <= j < i) x_j)
          union.sq (bot^p inter.sq inter.sq.big_(2 <= i <= n) x_i)
        )
      ) \
      & = y_1 union.sq (x_1 inter.sq sem(w^2 tack.rr phi until psi)) && quad #why[as $(w^2)^i = w^(i + 1)$] \
      & = sem(w tack.rr psi or (phi and bold(X) (phi until psi))) && quad #why[as $n > 1$]
    $
  - #icase($phi release psi$) #h(.4em) Dual to the previous case: exchange $union.sq$ and $inter.sq$, $bot^p$ and
    $top^p$, $bold(X)$ and $overline(bold(X))$.
  - #icase($bold(F) phi$) #h(.4em) By @fig-fltl4-sem, $sem(w tack.rr bold(F) phi) = bot^p union.sq union.sq.big_(1 <= i <= n) x_i$.
    If $n = 1$, this is $x_1 union.sq bot^p = sem(w tack.rr phi or bold(X) bold(F) phi)$. If $n > 1$, it is
    $
      x_1 union.sq (bot^p union.sq union.sq.big_(2 <= i <= n) x_i) = x_1 union.sq sem(w^2 tack.rr bold(F) phi)
      = sem(w tack.rr phi or bold(X) bold(F) phi).
    $
  - #icase($bold(G) phi$) #h(.4em) Dual to the previous case.
]

#let progression-lemma = $
  sem(a w tack.rr phi) = sem(w tack.rr delta_4 (a, phi)_s)
$

#lemma([Progression], label: <lem:progression>)[
  Let $phi$ be an #fltl4 formula in negation normal form and $a ∈ Σ$. Then $delta_4 (a, phi)_s$ is in negation
  normal form, and for every non-empty trace $w ∈ Σ^+$,
  #progression-lemma
]
#proof[
  For any formula $chi$, write $(v_chi, chi') = delta_4 (a, chi)$, as in @def:m4[-]. That $phi'$ is in negation
  normal form follows from @def:m4[-] by induction on $phi$: a residual is $"true"$, $"false"$, the operand of a
  next operator, or the normalisation of a disjunction or a conjunction of residuals of subformulae and of $phi$
  itself, and $"nrm"$ keeps negation normal form (@lem:nrm[-]).

  For the equation, since $w$ is non-empty, $abs(a w) > 1$, the first letter of $a w$ is $a$, and $(a w)^2 = w$.
  Hence, by @fig-fltl4-sem, for every formula $chi$,
  $
    sem(a w tack.rr bold(X) chi) = sem(a w tack.rr overline(bold(X)) chi) = sem(w tack.rr chi). quad (star.filled)
  $
  We proceed by induction on $phi$.
  - #icase($phi ∈ {"true", "false"}$) #h(.4em) Then $phi' = phi$, and $sem(a w tack.rr phi) = sem(w tack.rr phi)$, as
    the value of a constant does not depend on the trace.
  - #icase($phi = p$) #h(.4em) If $p ∈ a$, then $phi' = "true"$ and $sem(a w tack.rr p) = top = sem(w tack.rr "true")$;
    otherwise $phi' = "false"$ and $sem(a w tack.rr p) = bot = sem(w tack.rr "false")$.
  - #icase($phi = ¬ p$) #h(.4em) If $p ∈ a$, then $phi' = "false"$ and $sem(a w tack.rr ¬ p) = bot = sem(w tack.rr "false")$;
    otherwise $phi' = "true"$ and $sem(a w tack.rr ¬ p) = top = sem(w tack.rr "true")$.
  - #icase($phi = psi_1 or psi_2$) #h(.4em) Here $phi' = "nrm"(psi'_1 or psi'_2)$, and
    $
      sem(a w tack.rr psi_1 or psi_2) & = sem(a w tack.rr psi_1) union.sq sem(a w tack.rr psi_2) && quad #why[by @fig-fltl4-sem] \
      & = sem(w tack.rr psi'_1) union.sq sem(w tack.rr psi'_2) && quad #why[by IH] \
      & = sem(w tack.rr "nrm"(psi'_1 or psi'_2)) && quad #why[by @fig-fltl4-sem and @lem:nrm[-]]
    $
  - #icase($phi = psi_1 and psi_2$) #h(.4em) Same as the previous case, with $inter.sq$ in place of $union.sq$.
  - #icase[$phi = bold(X) psi$ or $phi = overline(bold(X)) psi$] #h(.4em) Then $phi' = psi$, and the claim is
    $(star.filled)$.
  - #icase($phi = psi_1 until psi_2$) #h(.4em) By @def:m4[-],
    $delta_4 (a, psi_1 until psi_2) = delta_4 (a, psi_2 or (psi_1 and bold(X) (psi_1 until psi_2)))$. Since
    $delta_4 (a, bold(X) (psi_1 until psi_2))_s = psi_1 until psi_2$, unfolding the rules for $or$ and $and$ gives
    $phi' = "nrm"(psi'_2 or "nrm"(psi'_1 and (psi_1 until psi_2)))$. Then
    $
      sem(a w tack.rr psi_1 until psi_2) & = sem(a w tack.rr psi_2 or (psi_1 and bold(X) (psi_1 until psi_2))) && quad #why[by @lem:expansion[-]] \
      & = sem(a w tack.rr psi_2) union.sq (sem(a w tack.rr psi_1) inter.sq sem(w tack.rr psi_1 until psi_2)) && quad #why[by @fig-fltl4-sem and $(star.filled)$] \
      & = sem(w tack.rr psi'_2) union.sq (sem(w tack.rr psi'_1) inter.sq sem(w tack.rr psi_1 until psi_2)) && quad #why[by IH] \
      & = sem(w tack.rr "nrm"(psi'_2 or "nrm"(psi'_1 and (psi_1 until psi_2)))) && quad #why[by @fig-fltl4-sem and @lem:nrm[-]]
    $
  - #icase[$phi = psi_1 release psi_2$, $phi = bold(F) psi$ or $phi = bold(G) psi$] #h(.4em) Same as the previous
    case, with the corresponding law of @lem:expansion[-]. The residuals are, respectively,
    $"nrm"(psi'_2 and "nrm"(psi'_1 or (psi_1 release psi_2)))$, $"nrm"(psi' or bold(F) psi)$ and
    $"nrm"(psi' and bold(G) psi)$.
]

#theorem([Correctness of #M4], label: <thm:m4-correct>)[
  Let $phi$ be an #fltl4 formula in negation normal form. Then there is an effective procedure constructing an FSM #m4-tuple with $s_0 = phi$ such that for all $rho ∈ Σ^*$ the following holds:
  #m4-correct
]
#proof[
  We treat the empty trace first, then the non-empty traces by induction on $rho ∈ Σ^+$. The claim is proved for all
  formulae in negation normal form at once, because the induction hypothesis is applied to a residual, not to
  $phi$ itself.
  - #icase($rho = ϵ$) #h(.4em) By @def:m4-run[-], $delta_4^* (ϵ, phi)_o = v_ϵ (phi)$, which is
    $sem(ϵ tack.rr phi)$ by @def:empty-verdict[-].
  - #icase($rho = a$) #h(.4em) By @def:m4-run[-], $delta_4^* (a, phi) = delta_4 (a, phi)$, so we have to show that
    $delta_4 (a, phi)_o = sem(a tack.rr phi)$. We proceed by induction on $phi$. As $abs(a) = 1$, @fig-fltl4-sem gives
    $sem(a tack.rr bold(X) chi) = bot^p$ and $sem(a tack.rr overline(bold(X)) chi) = top^p$ for every $chi$.
    - #icase($phi = "true"$) #h(.4em)
      $
        delta_4 (a, "true")_o & = (top, "true")_o       && quad #why[by @def:m4[-]] \
                              & = top                   && quad #why[by $beta$] \
                              & = sem(a tack.rr "true") && quad #why[by @fig-fltl4-sem]
      $
    - #icase($phi = "false"$) #h(.4em) Same reasoning as the case $phi = "true"$.
    - #icase($phi = p$) #h(.4em) If $p ∈ a$, then $delta_4 (a, p)_o = (top, "true")_o = top = sem(a tack.rr p)$;
      otherwise $delta_4 (a, p)_o = (bot, "false")_o = bot = sem(a tack.rr p)$.
    - #icase($phi = ¬ p$) #h(.4em) As $phi$ is in negation normal form, negation is only applied to atoms. If
      $p ∈ a$, then $delta_4 (a, ¬ p)_o = (bot, "false")_o = bot = sem(a tack.rr ¬ p)$; otherwise
      $delta_4 (a, ¬ p)_o = (top, "true")_o = top = sem(a tack.rr ¬ p)$.
    - #icase($phi = psi_1 or psi_2$) #h(.4em) IH on $psi_1, psi_2$: $delta_4 (a, psi_i)_o = sem(a tack.rr psi_i)$
      for $i = 1, 2$. The normalisation only acts on the residual, so it plays no role here:
      $
        delta_4 (a, psi_1 or psi_2)_o & = delta_4 (a, psi_1)_o union.sq delta_4 (a, psi_2)_o && quad #why[by @def:m4[-]] \
                                      & = sem(a tack.rr psi_1) union.sq sem(a tack.rr psi_2) && quad #why[by IH] \
                                      & = sem(a tack.rr psi_1 or psi_2)                      && quad #why[by @fig-fltl4-sem]
      $
    - #icase($phi = psi_1 and psi_2$) #h(.4em) Same as the previous case, with $inter.sq$ in place of $union.sq$.
    - #icase($phi = bold(X) psi$) #h(.4em) $delta_4 (a, bold(X) psi)_o = (bot^p, psi)_o = bot^p = sem(a tack.rr bold(X) psi)$.
    - #icase($phi = overline(bold(X)) psi$) #h(.4em)
      $delta_4 (a, overline(bold(X)) psi)_o = (top^p, psi)_o = top^p = sem(a tack.rr overline(bold(X)) psi)$.
    - #icase($phi = psi_1 until psi_2$) #h(.4em) IH on $psi_1, psi_2$: $delta_4 (a, psi_i)_o = sem(a tack.rr psi_i)$
      for $i = 1, 2$.
      $
        delta_4 (a, psi_1 until psi_2)_o & = delta_4 (a, psi_2 or (psi_1 and bold(X) (psi_1 until psi_2)))_o && quad #why[by @def:m4[-]] \
        & = delta_4 (a, psi_2)_o union.sq (
          delta_4 (a, psi_1)_o inter.sq delta_4 (a, bold(X) (psi_1 until psi_2))_o
        ) && quad #why[by @def:m4[-]] \
        & = sem(a tack.rr psi_2) union.sq (
          sem(a tack.rr psi_1) inter.sq sem(a tack.rr bold(X) (psi_1 until psi_2))
        ) && quad #why[by IH and the case $bold(X)$] \
        & = sem(a tack.rr psi_2 or (psi_1 and bold(X) (psi_1 until psi_2))) && quad #why[by @fig-fltl4-sem] \
        & = sem(a tack.rr psi_1 until psi_2) && quad #why[by @lem:expansion[-]]
      $
    - #icase[$phi = psi_1 release psi_2$, $phi = bold(F) psi$ or $phi = bold(G) psi$] #h(.4em) Same reasoning as the
      case $phi = psi_1 until psi_2$, with the corresponding unfolding of @def:m4[-] and law of @lem:expansion[-].
  - #icase[$rho = a rho'$ with $rho' ∈ Σ^+$] #h(.4em) IH on $rho'$: $delta_4^* (rho', psi)_o = sem(rho' tack.rr psi)$
    for every $psi$ in negation normal form. Let $psi = delta_4 (a, phi)_s$, which is in negation normal form by
    @lem:progression[-]. Then
    $
      delta_4^* (a rho', phi)_o & = delta_4^* (rho', psi)_o && quad #why[by @def:m4-run[-]] \
                                & = sem(rho' tack.rr psi)   && quad #why[by IH] \
                                & = sem(a rho' tack.rr phi) && quad #why[by @lem:progression[-]]
    $
]
