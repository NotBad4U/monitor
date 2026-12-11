#import "common.typ": *

#let mfltl4 = `MFLTL₄`
#let tfptl4 = `TFPTL₄`

= Timed RV-LTL <sec-timed-rvttl>

We extend the #fltl4 logic with time constraints to obtain two timed logics: #mfltl4 and #tfptl4. The first one is a metric extension of #fltl4 where time constraints are specified as intervals on temporal connectors, while the second one is a timed extension of #fltl4 with explicit references to time in the formula.

We first introduce the notion of timed traces and of timed residual monitors, which we will use to define the semantics of the two timed logics.

#let timed-word = $
  rho = (σ_1, tau_1) dots (σ_(abs(rho)), tau_(abs(rho))) ∈ (Σ times RR_(>= 0))
$

#let timed-word-mono = $tau_k <= tau_(k+1)$

#definition([Timed word], label: <def:timed-word>)[
  A _timed word_ over $Σ$ is a sequence
  #timed-word
  of letters $σ_k ∈ Σ$ paired with timestamps $tau_k ∈ RR_(>= 0)$, whose timestamps are
  non-decreasing: #timed-word-mono. We write $rho^j$ for the suffix $(sigma_j, tau_j) dots (sigma_(abs(rho)), tau_(abs(rho)))$
  ,and write $rho(i) = (σ_i, tau_i)$.
]

#let trm-tuple = $cal(M) = (C, Q, q_0, c_0, I, O, delta)$
#let trm-delta = $delta : (I times RR_(>= 0)) times Q times C -> O times Q times C$
#let trm-run = $
  delta^* ((i, tau), (q, c)) = delta ((i, tau), q, c) quad quad
  delta^* ((i, tau) rho, (q, c)) = delta^* (rho, delta ((i, tau), q, c)_s)
$
#let trm-out = $
  ⟦cal(M)⟧ : (I times RR_(>= 0))^+ -> O quad quad
  ⟦cal(M)⟧ (rho) = delta^* (rho, (q_0, c_0))_o
$

#definition([Timed residual monitor], label: <def:timed-residual-monitor>)[
  A _timed residual monitor_ is a tuple #trm-tuple :
  - $C$ is a set of _internal_ contexts,
  - $Q$ is a set of states,
  - $q_0 ∈ Q$ is the initial state and $c_0 ∈ C$ the first context,
  - $I$ is the input alphabet of timed words,
  - $O$ is the output alphabet and,
  - #trm-delta is the transition function.
]

The context $C$ is an internal state of the machine and $delta$ reads or updates it.


== Metric RV-LTL

#let mfltl4 = `MFLTL₄`
#import mannot: annot, mark, markhl

The #mfltl4 is an extension of #fltl4 in which temporal operators are replaced by time-constrained versions like until $(bold(U)_I)$, next $(bold(X)_I)$ operators.
It is a linear-time logic that assumes both the interleaving and fictitious-clock abstractions.
It is defined over a point-based weakly monotonic discrete non-negative time semantics.

#let mfltl4-syntax = $
  φ, ψ ::= top | bot | p | ¬ φ | φ and ψ | φ until_I ψ | φ release_I ψ | bold(X)_I φ | bold(overline(X))_I φ
$

#definition([Syntax of #mfltl4], label: <def:metric-fltl4-syntax>)[
  Let $Σ = 2^bold("AP")$ be the finite alphabet built over a finite set of atomic
  propositions $bold("AP")$, with $p ∈ bold("AP")$ an atomic proposition. Let
  $overline(RR)_(>= 0) = RR_(>= 0) ∪ {∞}$ be the extended non-negative reals, and let
  $a ∈ RR_(>= 0)$ and $b ∈ overline(RR)_(>= 0)$ with $a <= b$ be the bounds of a time interval $I = [a, b]$.
  The set of #mfltl4 formulae is inductively defined by the following grammar:
  #mfltl4-syntax
  We denote the subscript $-_(I)$, with $I = [a, b]$, when it is not necessary to specify the endpoints $a$ and $b$.
]

#let mfltl4-sem = align(center)[
  #grid(
    columns: (auto, auto),
    column-gutter: 2.2em,
    row-gutter: 1.4em,
    align: left,
    [
      #fgrp[Boolean constants]
      $
        sem(rho comma i tack.rr top) & = top \
        sem(rho comma i tack.rr bot) & = bot
      $
    ],
    [
      #fgrp[Boolean combinations]
      $
             sem(rho comma i tack.rr ¬φ) & = overline(sem(rho comma i tack.rr φ)) \
        sem(rho comma i tack.rr φ and ψ) & = sem(rho comma i tack.rr φ) inter.sq sem(rho comma i tack.rr ψ)
      $
    ],
  )
  #block(width: 100%)[
    #align(left, fgrp[atomic propositions])
    $
      sem(rho comma i tack.rr p) & = cases(
                                     top & "if " p in σ_i,
                                     bot & "if " p in.not σ_i
                                   )
                                   quad quad
                                   sem(rho comma i tack.rr ¬p) & = cases(
                                                                   top & "if " p in.not σ_i,
                                                                   bot & "if " p in σ_i
                                                                 )
    $
  ]
  #block(width: 100%)[
    #align(left, fgrp[(weak) next])
    $
                sem(rho comma i tack.rr bold(X)_(I) φ) & = cases(
                                                           sem2(tau_(i+1) - tau_i ∈ I) inter.sq sem(rho comma i+1 tack.rr φ) & "if " i < abs(rho),
                                                           bot^p & "if " i = abs(rho)
                                                         ) \
      sem(rho comma i tack.rr overline(bold(X))_(I) φ) & = cases(
                                                           sem2(tau_(i+1) - tau_i ∈ I) inter.sq sem(rho comma i+1 tack.rr φ) & "if " i < abs(rho),
                                                           top^p & "if " i = abs(rho)
                                                         )
    $
  ]
  #block(width: 100%)[
    #align(left, fgrp[until/release])
    $
        sem(rho comma i tack.rr φ until_(I) ψ) & = union.sq.big_(i <= j <= abs(rho)) (
                                                   sem2(tau_j - tau_i ∈ I)
                                                   inter.sq sem(rho comma j tack.rr ψ)
                                                   inter.sq inter.sq.big_(i <= k < j) sem(rho comma k tack.rr φ)
                                                 ) \
                                               & quad union.sq (
                                                   bot^p
                                                   inter.sq sem2(tau_(abs(rho)) <= tau_i + b)
                                                   inter.sq inter.sq.big_(i <= k <= abs(rho)) sem(rho comma k tack.rr φ)
                                                 ) \
                                               \
      sem(rho comma i tack.rr φ release_(I) ψ) & = inter.sq.big_(i <= j <= abs(rho)) (
                                                   sem2(tau_j - tau_i in.not I)
                                                   union.sq sem(rho comma j tack.rr ψ)
                                                   union.sq union.sq.big_(i <= k < j) sem(rho comma k tack.rr φ)
                                                 ) \
                                               & quad inter.sq (
                                                   top^p
                                                   union.sq sem2(tau_(abs(rho)) > tau_i + b)
                                                   union.sq union.sq.big_(i <= k <= abs(rho)) sem(rho comma k tack.rr φ)
                                                 )
    $
  ]
]

#figure(
  placement: top,
  mfltl4-sem,
  caption: [Semantics of #mfltl4 formulae over a timed word $rho$ at position $i$.],
) <fig-mfltl4-sem>

#let mfltl4-sem-sig = $sem(rho comma i tack.rr phi) : (Σ × RR_(>= 0))^+ × NN × #mfltl4 -> bb(B)_4$

#definition([Valuation of #mfltl4], label: <def:mfltl4-sem>)[
  An #mfltl4 formula $φ$ hold at time $t$ with a timed word $rho$ and
  $1 <= i <= abs(rho)$. The _valuation_ #mfltl4-sem-sig
  is defined inductively on $φ$ in @fig-mfltl4-sem. Its until clause reads
  #v(1.6em)
  $
    sem(rho comma i tack.rr φ until_(I) ψ)
    & = union.sq.big_(i <= j <= abs(rho)) (
      mark(sem2(tau_j - tau_i ∈ I), #<g-observed>, #cteal)
      inter.sq sem(rho comma j tack.rr ψ)
      inter.sq inter.sq.big_(i < k < j) sem(rho comma k tack.rr φ)
    ) \
    & quad union.sq (
      bot^p
      inter.sq mark(sem2(tau_(abs(rho)) <= tau_i + b), #<g-pending>, #cpurpD)
      inter.sq inter.sq.big_(i <= k <= abs(rho)) sem(rho comma k tack.rr φ)
    )
    #annot(<g-observed>, pos: top, dx: 3em, dy: -1em, leader-connect: "elbow")[events for $I$ observed]
    #annot(<g-pending>, pos: bottom, dx: 3em, dy: 0.5em, leader-connect: "elbow")[pending on missing events]
  $
]

#let mfltl4-abbrev = [
  - $φ or ψ := ¬(¬φ and ¬ψ)$
  - $bold(F)_(I) φ := top until_(I) φ$
  - $bold(G)_(I) φ := ¬ bold(F)_(I) ¬φ$
]

#remark[
  The remaining operators are abbreviations:
  #mfltl4-abbrev
]

#let m4m-tuple = $cal(M)_4^m = (C, S, s_0, c_0, Σ, bb(B)_4, delta_(4,m))$
#let m4m-delta = $delta_(4,m) : (Σ × RR_(>= 0)) × S × C -> bb(B)_4 × S × C$

#let m4m-delta-table = grid(
  columns: (1fr, 1fr),
  column-gutter: 1.5em,
  row-gutter: 1.4em,
  $
      delta_(4,m) ((sigma, tau), top) & = (top, top) \
      delta_(4,m) ((sigma, tau), bot) & = (bot, bot) \
        delta_(4,m) ((sigma, tau), p) & = cases(
                                          (top, top) & "if " p in sigma,
                                          (bot, bot) & "else"
                                        ) \
    delta_(4,m) ((sigma, tau), not p) & = cases(
                                          (bot, bot) & "if " p in sigma,
                                          (top, top) & "else"
                                        )
  $,
  $
     delta_(4,m) ((sigma, tau), phi or psi) & = (v_phi union.sq v_psi, "nrm"(phi' or psi')) \
    delta_(4,m) ((sigma, tau), phi and psi) & = (v_phi inter.sq v_psi, "nrm"(phi' and psi'))
  $,
  grid.cell(
    colspan: 2,
    $
                delta_(4,m) ((sigma, tau), bold(X)_I phi) & = cases(
                                                              (bot^p, bold(X)_I phi) & "if " Delta_t = 0,
                                                              (v_phi, phi') & "if " Delta_t > 0 " and " Delta_t in I,
                                                              (bot, bot) & "if " Delta_t > 0 " and " Delta_t in.not I,
                                                            ) \
      delta_(4,m) ((sigma, tau), overline(bold(X))_I phi) & = cases(
                                                              (top^p, overline(bold(X))_I phi) & "if " Delta_t = 0,
                                                              (v_phi, phi') & "if " Delta_t > 0 " and " Delta_t in I,
                                                              (bot, bot) & "if " Delta_t > 0 " and " Delta_t in.not I,
                                                            ) \
          delta_(4,m) ((sigma, tau), bold(F)_([a,b]) phi) & = cases(
                                                              (bot, bot) & "if " b < Delta_t,
                                                              (bot^p, bold(F)_([a - Delta_t, b - Delta_t]) phi) & "if " Delta_t < a,
                                                              (top, top) & "if " a <= Delta_t <= b " and " v_phi = top,
                                                              (v_phi union.sq bot^p, "nrm"(phi' or bold(F)_([0, b - Delta_t]) phi)) & "if " a <= Delta_t <= b " and " v_phi != top,
                                                            ) \
          delta_(4,m) ((sigma, tau), bold(G)_([a,b]) phi) & = cases(
                                                              (top, top) & "if " b < Delta_t,
                                                              (top^p, bold(G)_([a - Delta_t, b - Delta_t]) phi) & "if " Delta_t < a,
                                                              (bot, bot) & "if " a <= Delta_t <= b " and " v_phi = bot,
                                                              (v_phi inter.sq top^p, "nrm"(phi' and bold(G)_([0, b - Delta_t]) phi)) & "if " a <= Delta_t <= b " and " v_phi != bot,
                                                            ) \
        delta_(4,m) ((sigma, tau), phi until_([a,b]) psi) & = cases(
                                                              (bot, bot) & "if " b < Delta_t,
                                                              (v_phi inter.sq bot^p, "nrm"(phi' and phi until_([a - Delta_t, b - Delta_t]) psi)) & "if " Delta_t < a,
                                                              (v_psi union.sq (v_phi inter.sq bot^p), "nrm"(psi' or (phi' and phi until_([0, b - Delta_t]) psi))) & "if " a <= Delta_t <= b,
                                                            ) \
      delta_(4,m) ((sigma, tau), phi release_([a,b]) psi) & = cases(
                                                              (top, top) & "if " b < Delta_t,
                                                              (v_phi union.sq top^p, "nrm"(phi' or phi release_([a - Delta_t, b - Delta_t]) psi)) & "if " Delta_t < a,
                                                              (v_psi inter.sq (v_phi union.sq top^p), "nrm"(psi' and (phi' or phi release_([0, b - Delta_t]) psi))) & "if " a <= Delta_t <= b,
                                                            )
    $,
  ),
  grid.cell(
    colspan: 2,
    [
      where $(v_phi, phi') = delta_(4,m) ((sigma, tau), phi)$ and $(v_psi, psi') = delta_(4,m) ((sigma, tau), psi)$. In the rules of the temporal operators, these two are computed in the context $tau$ of the current letter, that is with $Delta_t = 0$. By convention $∞ - Delta_t = ∞$. The function _nrm_ is a normalisation function for #mfltl4.
    ],
  ),
)

#definition([TMR for #mfltl4], label: <def:m4m>)[
  A `monitor` for #mfltl4 is the TMR (@def:timed-residual-monitor[-]) #m4m-tuple with input alphabet $Σ$ and output alphabet $bb(B)_4$. Its states $S ⊆ #mfltl4$ are the residual formulae and its internal context is a timestamp $tau in RR_(>= 0)$ that represents the time of the last letter read, with $s_0 = phi$ and $c_0 = 0$. The transition function #m4m-delta reads a timed letter $(sigma, tau) in (Σ × RR_(>= 0))$ and uses the elapsed time $tau' - tau$ to decide the interval constraints. We denote the elapsed time as $Delta_t = tau - tau'$. The context is left implicit, the transition function is defined as follows:

  #m4m-delta-table

  Each temporal operator is defined in $delta_(4,m)$ by cases on the elapsed time $Delta_t$ and the interval $I = [a, b]$.
  In general, three cases must be considered: the deadline has passed ($Delta_t > b$); it is too early to interpret the operator ($Delta_t < a$); or the current event falls within the permitted interval ($a <= Delta_t <= b$), so information is available.
]

#theorem([Correctness of #mfltl4], label: <thm:m4m-correct>)[
  Let $phi$ be an #mfltl4 formula in negation normal form. Then there is an effective procedure constructing a timed residual monitor with $(s_0, c_0) = (phi, 0)$ such that for all $rho ∈ (Σ × RR_(>= 0))^+$ the following holds:

]
#proof[
  $ delta_(4,m)^* (rho, (phi, 0))_o = sem(rho comma 1 tack.rr phi) $
]

#proposition[
  For $a = 0$ and $b = ∞$, #mfltl4 is a conservative extension of #fltl4.
]

#place.flush()


== Timed Propositional RV-LTL

#let tfptl4 = `TFPTL₄`
#let opn = $op("open")$
#let cmp = $class("normal", ⋈)$ // a comparison among <, ≤, =, ≥, >

#tfptl4 extends #fltl4 with explicit references to time in the formula.
Variables are introduced to measure times between two events.


#let tfptl4-syntax = $
  φ, ψ ::= top | bot | p | x ⋈ c | ¬ φ | φ and ψ | x. φ | φ until ψ | φ release ψ | bold(X) φ | bold(overline(X)) φ
$

#definition([Syntax of #tfptl4], label: <def:tfptl4-syntax>)[
  Let $Σ = 2^bold("AP")$ be the finite alphabet built over a finite set of atomic
  propositions $bold("AP")$, with $p ∈ bold("AP")$ an atomic proposition. Let $cal(V)$
  be a set of _clock variables_, with $x ∈ cal(V)$, let $c ∈ RR_(>= 0)$ be a constant
  and let $cmp ∈ {<, ≤, =, ≥, >}$ be a comparison. The set of #tfptl4 formulae is
  inductively defined by the following grammar:
  #tfptl4-syntax
  A formula is name _closed_ when each of its time constraints $x ⋈ c$ occurs under a freeze quantifier $x.$ of the same variable.
]

#let tfptl4-sem = align(center)[
  #grid(
    columns: (auto, auto),
    column-gutter: 2.2em,
    row-gutter: 1.4em,
    align: left,
    [
      #fgrp[Boolean constants]
      $
        sem(rho comma i comma nu tack.rr top) & = top \
        sem(rho comma i comma nu tack.rr bot) & = bot
      $
    ],
    [
      #fgrp[Boolean combinations]
      $
        sem(rho comma i comma nu tack.rr ¬φ) & = overline(sem(rho comma i comma nu tack.rr φ)) \
        sem(rho comma i comma nu tack.rr φ and ψ) & = sem(rho comma i comma nu tack.rr φ) inter.sq sem(rho comma i comma nu tack.rr ψ)
      $
    ],
  )
  #block(width: 100%)[
    #align(left, fgrp[atomic propositions])
    $
      sem(rho comma i comma nu tack.rr p) & = cases(
                                              top & "if " p in σ_i,
                                              bot & "if " p in.not σ_i
                                            )
                                            quad quad
                                            sem(rho comma i comma nu tack.rr ¬p) & = cases(
                                                                                     top & "if " p in.not σ_i,
                                                                                     bot & "if " p in σ_i
                                                                                   )
    $
  ]
  #block(width: 100%)[
    #align(left, fgrp[time constraints and freeze])
    $
      sem(rho comma i comma nu tack.rr x ⋈ c) & = sem2(tau_i - nu(x) ⋈ c) \
       sem(rho comma i comma nu tack.rr x. φ) & = sem(rho comma i comma nu[x |-> tau_i] tack.rr φ)
    $
  ]
  #block(width: 100%)[
    #align(left, fgrp[(weak) next])
    $
                sem(rho comma i comma nu tack.rr bold(X) φ) & = cases(
                                                                sem(rho comma i+1 comma nu tack.rr φ) & "if " i < abs(rho),
                                                                bot^p & "if " i = abs(rho)
                                                              ) \
      sem(rho comma i comma nu tack.rr overline(bold(X)) φ) & = cases(
                                                                sem(rho comma i+1 comma nu tack.rr φ) & "if " i < abs(rho),
                                                                top^p & "if " i = abs(rho)
                                                              )
    $
  ]
  #block(width: 100%)[
    #align(left, fgrp[until/release])
    $
        sem(rho comma i comma nu tack.rr φ until ψ) & = union.sq.big_(i <= j <= abs(rho)) (
                                                        sem(rho comma j comma nu tack.rr ψ)
                                                        inter.sq inter.sq.big_(i <= k < j) sem(rho comma k comma nu tack.rr φ)
                                                      )
                                                      union.sq (
                                                        bot^p
                                                        inter.sq inter.sq.big_(i <= k <= abs(rho)) sem(rho comma k comma nu tack.rr φ)
                                                      ) \
                                                    \
      sem(rho comma i comma nu tack.rr φ release ψ) & = inter.sq.big_(i <= j <= abs(rho)) (
                                                        sem(rho comma j comma nu tack.rr ψ)
                                                        union.sq union.sq.big_(i <= k < j) sem(rho comma k comma nu tack.rr φ)
                                                      )
                                                      inter.sq (
                                                        top^p
                                                        union.sq union.sq.big_(i <= k <= abs(rho)) sem(rho comma k comma nu tack.rr φ)
                                                      )
    $
  ]
]

#figure(
  placement: bottom,
  tfptl4-sem,
  caption: [Semantics of #tfptl4 formulae over a timed word $rho$ and a clock valuation $nu$.],
) <fig-tfptl4-sem>

#let clock-valuation = $nu : cal(V) -> RR_(>= 0)$

#definition([clock])[
  A _clock valuation_ #clock-valuation gives, for each clock variable, the
  time instant at which it was frozen; $nu[x |-> t]$ maps $x$ to $t$ and agrees with $nu$
  on the other variables.
]

#let tfptl4-sem-sig = $sem(rho comma i comma nu tack.rr phi) : (Σ × RR_(>= 0))^+ × NN × (cal(V) -> RR_(>= 0)) × #tfptl4 -> bb(B)_4$

#definition([Semantics of #tfptl4], label: <def:tfptl4-sem>)[
  An #tfptl4 formula $φ$ holds at time $i$ on a timed word $rho$ under a clock valuation $nu$. The valuation function is written #tfptl4-sem-sig
  which is defined inductively in @fig-tfptl4-sem.
]


#proposition[
  #tfptl4 is a conservative extension of #fltl4: the two semantics coincide on formulae
  without freeze quantifiers and time constraints.
]

#let m4p-tuple = $cal(M)_4^p = (C, S, s_0, c_0, Σ, bb(B)_4, delta_(4,p))$
#let m4p-delta = $delta_(4,p) : (Σ × RR_(>= 0)) × S × C -> bb(B)_4 × S × C$

#let m4p-delta-table = grid(
  columns: (1fr, 1fr),
  column-gutter: 1.5em,
  row-gutter: 1.4em,
  $
      delta_(4,p) ((a, tau), (top, nu)) & = (top, (top, nu)) \
      delta_(4,p) ((a, tau), (bot, nu)) & = (bot, (bot, nu)) \
        delta_(4,p) ((a, tau), (p, nu)) & = cases(
                                            (top, (top, nu)) & "if " p in a,
                                            (bot, (bot, nu)) & "else"
                                          ) \
    delta_(4,p) ((a, tau), (not p, nu)) & = cases(
                                            (bot, (bot, nu)) & "if " p in a,
                                            (top, (top, nu)) & "else"
                                          )
  $,
  $
              delta_(4,p) ((a, tau), (bold(X) phi, nu)) & = (bot^p, (phi, nu)) \
    delta_(4,p) ((a, tau), (overline(bold(X)) phi, nu)) & = (top^p, (phi, nu))
  $,
  grid.cell(
    colspan: 2,
    $
      delta_(4,p) ((a, tau), (x ⋈ c, nu)) & = cases(
        (top, (top, nu)) & "if " tau - nu(x) ⋈ c,
        (bot, (bot, nu)) & "else"
      ) \
      delta_(4,p) ((a, tau), (not (x ⋈ c), nu)) & = cases(
        (bot, (bot, nu)) & "if " tau - nu(x) ⋈ c,
        (top, (top, nu)) & "else"
      ) \
      delta_(4,p) ((a, tau), (x. phi, nu)) & = delta_(4,p) ((a, tau), (phi[x_tau \/ x], nu[x_tau |-> tau])) \
      delta_(4,p) ((a, tau), (phi or psi, nu)) & = (v_phi union.sq v_psi, ("nrm"(phi' or psi'), nu_psi)) \
      delta_(4,p) ((a, tau), (phi and psi, nu)) & = (v_phi inter.sq v_psi, ("nrm"(phi' and psi'), nu_psi)) \
      delta_(4,p) ((a, tau), (phi until psi, nu)) & = delta_(4,p) ((a, tau), (psi or (phi and bold(X) (phi until psi)), nu)) \
      delta_(4,p) ((a, tau), (phi release psi, nu)) & = delta_(4,p) ((a, tau), (psi and (phi or overline(bold(X)) (phi release psi)), nu))
    $,
  ),
  grid.cell(
    colspan: 2,
    [
      where $(v_phi, (phi', nu_phi)) = delta_(4,p) ((a, tau), (phi, nu))$ and $(v_psi, (psi', nu_psi)) = delta_(4,p) ((a, tau), (psi, nu_phi))$, where $phi[x_tau \/ x]$ replaces the free occurrences of $x$ in $phi$ by $x_tau ∈ cal(V)$, the clock variable reserved for the freeze of $x$ at the instant $tau$, and where _nrm_ is a normalisation function for #tfptl4.
    ],
  ),
)

#definition([TRM for #tfptl4], label: <def:m4p>)[
  A `monitor` for #tfptl4 is the TRM (@def:timed-residual-monitor[-]) #m4p-tuple with input alphabet $Σ$ and output alphabet $bb(B)_4$. Its states $S ⊆ #tfptl4$ are the #tfptl4 formulae and its internal contexts $C = (cal(V) -> RR_(>= 0))$ are the clock valuations $nu$, with $s_0 = phi$ and $c_0 = nu_0$. The transition function #m4p-delta reads a timed letter $(a, tau)$. It is defined as follows:

  #m4p-delta-table

]

#theorem([Correctness of #tfptl4], label: <thm:m4p-correct>)[
  Let $phi$ be a closed #tfptl4 formula in negation normal form. Then there is an effective procedure constructing a timed residual monitor with $(s_0, c_0) = (phi, nu_0)$ such that for all $rho ∈ (Σ × RR_(>= 0))^+$ the following holds:

]
#proof[
  $ delta_(4,p)^* (rho, (phi, nu_0))_o = sem(rho comma 1 comma nu_0 tack.rr phi) $
]
