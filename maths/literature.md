# Literature

Prior work on the two results, by how close it is, and the fields in which the same objects appear. Notation is in [1-setting.md](1-setting.md).

## Uniqueness

**Time-change equations.** The closest work is on separable fields $f(t, x) = F(x) + G(t)$, with $G$ non-decreasing. These are the time-change equations of continuous-state branching processes ([Lamperti 1967](#lamperti1967continuous)), with immigration in [Caballero et al. 2013](#caballero2013lamperti), where $F$ may jump upward.

- [Caballero et al. 2013](#caballero2013lamperti) prove uniqueness when $G$ is strictly increasing. Solutions are then strictly increasing, and the proof compares their inverses.
- [Caballero et al. 2017](#caballero2017affine) prove uniqueness among solutions with no "spontaneous generation", by comparing one solution with a time-advanced copy of another. For continuous fields, such solutions are exactly those within the bounds. Step 2 of the proof of Result 1 is their comparison, for fields that need not be separable. [Ramírez and Uribe Bravo 2024](#ramirez2024sticky) use the same comparison for sticky Lévy processes.
- [McCrickerd 2021](#mccrickerd2021spatially) proves uniqueness for fields strictly increasing in time, with $f(\tau, \xi) > 0$. There $\zeta$ is continuous, so (Z) holds at every level.

Compared with this work, here the field need not be separable, a condition on the field alone, (Z), keeps every solution within the bounds, and (Z) is sharp. Jumps in $x$ are not allowed.

**Monotonicity in time.** [Wend 1967](#wend1967uniqueness) and [Wend 1969](#wend1969existence) start this line; [Agarwal and Lakshmikantham 1993](#agarwal1993uniqueness) reproduce it. Wend assumes that $f$ is non-decreasing in time and positive along every solution. His proof compares two solutions through a time change, which is absolutely continuous because both solutions are strictly increasing. With Lebesgue's inequality for monotone functions in place of absolute continuity, it gives Step 2. The work that followed is built on $x' = k(t) x^\alpha$ with $\alpha < 1$, which rests at zero until $k$ turns positive:

- [Bownds 1970](#bownds1970uniqueness) factors the field and asks for a positive factor along solutions; [Bownds and Diaz 1973](#bownds1973restricted) prove uniqueness among solutions that stay in a region, which is the idea of the bounds, for $\mathrm{C}^1$ fields.
- [Bernfeld et al. 1975](#bernfeld1975uniqueness) cover $x' = h(x) + k(t)$ with $k$ non-decreasing, under an integrability condition on $1/h$ that (Z) does not need.
- [Kaper and Kwong 1988](#kaper1988uniqueness) treat $x' = p(t) x^\alpha + q(t)$ among positive solutions, and allow $q$ to change sign.
- [Hanke and Porz 2020](#hanke2020unique) needed this for a cloud model and found none of these results applicable to a start at zero.

**Conditions in time, through the reciprocal problem.** Where $f(\tau, \xi) \ne 0$, the inverse of a solution solves $t'(x) = 1/f(t, x)$, so a Lipschitz condition in time gives uniqueness. [Diblík et al. 2014](#diblik2014general) trace this to [Stettner and Nowak 1989](#stettner1989eine); [Mortici 1999](#mortici1999solvability) and [Cid and López Pouso 2009](#cid2009lipschitz) found it again. [Hoag 2013](#hoag2013existence) and [Cid et al. 2022](#cid2022new) allow $f$ to vanish on the line $x = \xi$ only. [Diblík et al. 2014](#diblik2014general) match two solutions by a time change, as Step 2 does, but control it by a Lipschitz condition. All these results need solutions to be strictly monotone, at least near the start. None allows $f$ to vanish along a solution for a positive length of time, as it does here.

**Conditions in space.** Most criteria bound $f(t, x) - f(t, y)$ by a function of $x - y$: Lipschitz, Osgood, Nagumo, Kamke, Montel–Tonelli ([Agarwal and Lakshmikantham 1993](#agarwal1993uniqueness); [Cid and López Pouso 2016](#cid2016integration); [Cid et al. 2022](#cid2022new)). For autonomous fields the sharp criterion asks how fast $f$ vanishes: $\int dx / f$ must diverge into the zero set ([Fjordholm 2018](#fjordholm2018sharp)). (Z) asks only where $f$ vanishes, and $f$ may be as rough in $x$ as a Brownian path.

## Which paths are solutions

[Theorem 5](appendices/g-solution-space.md#statement) says that every non-decreasing $\mathrm{C}^1$ path is the unique solution for some time-monotone field. Without (N), there is nothing to prove: take $x' = \varphi'(t)$. We know of no earlier statement of the theorem; the search was not exhaustive. The closest results:

- [McCrickerd 2021](#mccrickerd2021spatially) (Theorem 3.4) proves it for strictly increasing paths. Those fields are strictly increasing in time, so they give no path that is constant for some time.
- For autonomous equations $x' = g(x)$ with $g$ continuous, solutions are monotone, and the sharp condition for uniqueness is known ([Binding 1979](#binding1979differential); [Fjordholm 2018](#fjordholm2018sharp)). If a path stops at a level and rises again later, it could also rise earlier, so it is never the unique solution.
- For singular limits, [McCrickerd 2021](#mccrickerd2021spatially) (Theorem 3.18) gives every strictly increasing path; [Proposition 9](appendices/g-solution-space.md#which-paths-are-singular-limits) gives every non-decreasing one. Its field comes from Minty's parametrisation of monotone graphs ([Minty 1962](#minty1962monotone)).

## Where solutions arrive

The arrival test ([Theorem 3](appendices/e-arrival-test.md#the-test)) is an instance of the method of lower and upper solutions. For the square-root diffusion, it asks when the variance gets to $0$: Feller's boundary condition ([Feller 1951](#feller1951two)).

## The singular limit

The limit of Result 2 appears in several fields under different names.

- **Singular perturbation.** Tikhonov's theorem asks that the root of $f(t, \cdot) = 0$ be an isolated, stable rest point ([Tikhonov 1952](#tikhonov1952systems)). Gradient flows with small viscosity need isolated critical points or a convexity bound ([Agostiniani and Rossi 2017](#agostiniani2017singular); [Agostiniani et al. 2026](#agostiniani2026singularly)). Here the first root attracts from below only, and nothing is differentiable.
- **Rate-independent systems.** For separable fields with a smooth loading, this is the quasistatic, or vanishing-viscosity, limit ([Mielke et al. 2012](#mielke2012bv); [Rossi and Savaré 2013](#rossi2013characterization)). There, the limit is often taken in arc length, which also fills in the jumps ([Efendiev and Mielke 2006](#efendiev2006rate)).
- **Probability and finance.** For the square-root diffusion, it is the fast-reversion limit, in which the reversion speed and the volatility grow together ([Mechkov 2015](#mechkov2015fast)). For fields strictly increasing in time, the limit and the convergence of the inverses are in [McCrickerd 2021](#mccrickerd2021spatially).
- **Physics.** The quasistatic limit of a driven domain wall ([Alessandro et al. 1990](#alessandro1990domain)) is a standard object ([Colaiori 2008](#colaiori2008exactly)). It is written as a first passage and a running maximum in [Le Doussal and Wiese 2009](#ledoussal2009driven).
- **Solution sets of inequalities.** [Molchanov 1998](#molchanov1998limit) gives the condition under which the sets $\lbrace h_n \le p \rbrace$ converge if $h_n \to h$ uniformly on compact sets: $\lbrace h \le p \rbrace$ is the closure of $\lbrace h < p \rbrace$. For a time-monotone field and $p = 0$, this is (Z) and (C) together ([Theorem 2′](3-singular-limit.md#z-and-c-are-jointly-sharp)).
- **Path spaces.** Over a compact interval of time, Hausdorff convergence of completed graphs is Skorokhod's $M_2$ convergence ([Skorokhod 1956](#skorokhod1956limit); [Whitt 2002](#whitt2002stochastic)). Attouch–Wets convergence ([Beer 1993](#beer1993topologies)) is its counterpart for whole graphs ([3-singular-limit.md](3-singular-limit.md#graphs-and-the-distance-between-them)).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="agarwal1993uniqueness" name="agarwal1993uniqueness"></a>Ravi P. Agarwal and V. Lakshmikantham (1993). *Uniqueness and Nonuniqueness Criteria for Ordinary Differential Equations*. World Scientific. [doi:10.1142/1988](https://doi.org/10.1142/1988)

<a id="agostiniani2017singular" name="agostiniani2017singular"></a>Virginia Agostiniani and Riccarda Rossi (2017). Singular vanishing-viscosity limits of gradient flows: the finite-dimensional case. *Journal of Differential Equations* 263, 7815–7855. [doi:10.1016/j.jde.2017.08.027](https://doi.org/10.1016/j.jde.2017.08.027)

<a id="agostiniani2026singularly" name="agostiniani2026singularly"></a>Virginia Agostiniani, Riccarda Rossi and Giuseppe Savaré (2026). Singularly perturbed gradient flows and evolution of critical points in infinite dimensions. [doi:10.48550/arXiv.2603.17458](https://doi.org/10.48550/arXiv.2603.17458)

<a id="alessandro1990domain" name="alessandro1990domain"></a>Bruno Alessandro, Cinzia Beatrice, Giorgio Bertotti and Arianna Montorsi (1990). Domain-wall dynamics and Barkhausen effect in metallic ferromagnetic materials. I. Theory. *Journal of Applied Physics* 68, 2901–2907. [doi:10.1063/1.346423](https://doi.org/10.1063/1.346423)

<a id="beer1993topologies" name="beer1993topologies"></a>Gerald Beer (1993). *Topologies on Closed and Closed Convex Sets*. Springer. [doi:10.1007/978-94-015-8149-3](https://doi.org/10.1007/978-94-015-8149-3)

<a id="bernfeld1975uniqueness" name="bernfeld1975uniqueness"></a>Stephen R. Bernfeld, Rodney D. Driver and V. Lakshmikantham (1975). Uniqueness for ordinary differential equations. *Mathematical Systems Theory* 9, 359–367. [doi:10.1007/BF01715361](https://doi.org/10.1007/BF01715361)

<a id="binding1979differential" name="binding1979differential"></a>Paul Binding (1979). The differential equation $\dot{x} = f i̧rc x$. *Journal of Differential Equations* 31, 183–199. [doi:10.1016/0022-0396(79)90143-8](https://doi.org/10.1016/0022-0396(79)90143-8)

<a id="bownds1970uniqueness" name="bownds1970uniqueness"></a>John M. Bownds (1970). A uniqueness theorem for $y' = f(x,y)$ using a certain factorization of $f$. *Journal of Differential Equations* 7, 227–231. [doi:10.1016/0022-0396(70)90107-5](https://doi.org/10.1016/0022-0396(70)90107-5)

<a id="bownds1973restricted" name="bownds1973restricted"></a>J. M. Bownds and J. B. Diaz (1973). On restricted uniqueness for systems of ordinary differential equations. *Proceedings of the American Mathematical Society* 37, 100–104. [doi:10.1090/S0002-9939-1973-0304739-1](https://doi.org/10.1090/S0002-9939-1973-0304739-1)

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="caballero2017affine" name="caballero2017affine"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2017). Affine processes on $\mathbb{R}_+^m \times \mathbb{R}^n$ and multiparameter time changes. *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 53, 1280–1304. [doi:10.1214/16-AIHP755](https://doi.org/10.1214/16-AIHP755)

<a id="cid2009lipschitz" name="cid2009lipschitz"></a>José Ángel Cid and Rodrigo López Pouso (2009). Does Lipschitz with respect to x imply uniqueness for the differential equation y' = f(x, y)? *The American Mathematical Monthly* 116, 61–66. [doi:10.1080/00029890.2009.11920909](https://doi.org/10.1080/00029890.2009.11920909)

<a id="cid2016integration" name="cid2016integration"></a>José Ángel Cid and Rodrigo López Pouso (2016). Integration by parts and by substitution unified with applications to Green's theorem and uniqueness for ODEs. *The American Mathematical Monthly* 123, 40–52. [doi:10.4169/amer.math.monthly.123.1.40](https://doi.org/10.4169/amer.math.monthly.123.1.40)

<a id="cid2022new" name="cid2022new"></a>José Ángel Cid, Rodrigo López Pouso and Jorge Rodríguez López (2022). New Lipschitz-type conditions for uniqueness of solutions of ordinary differential equations. *Journal of Mathematical Analysis and Applications* 514, 126349. [doi:10.1016/j.jmaa.2022.126349](https://doi.org/10.1016/j.jmaa.2022.126349)

<a id="colaiori2008exactly" name="colaiori2008exactly"></a>Francesca Colaiori (2008). Exactly solvable model of avalanches dynamics for Barkhausen crackling noise. *Advances in Physics* 57, 287–359. [doi:10.1080/00018730802420614](https://doi.org/10.1080/00018730802420614)

<a id="diblik2014general" name="diblik2014general"></a>Josef Diblík, Christine Nowak and Stefan Siegmund (2014). A general Lipschitz uniqueness criterion for scalar ordinary differential equations. *Electronic Journal of Qualitative Theory of Differential Equations* 2014, 1–6. [doi:10.14232/ejqtde.2014.1.34](https://doi.org/10.14232/ejqtde.2014.1.34)

<a id="efendiev2006rate" name="efendiev2006rate"></a>Messoud Efendiev and Alexander Mielke (2006). On the rate-independent limit of systems with dry friction and small viscosity. *Journal of Convex Analysis* 13, 151–167. [doi:10.68381/jca13010](https://doi.org/10.68381/jca13010)

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)

<a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)

<a id="hanke2020unique" name="hanke2020unique"></a>Martin Hanke and Nikolas Porz (2020). Unique solvability of a system of ordinary differential equations modeling a warm cloud parcel. *SIAM Journal on Applied Mathematics* 80, 706–724. [doi:10.1137/19M1267751](https://doi.org/10.1137/19M1267751)

<a id="hoag2013existence" name="hoag2013existence"></a>Jeffrey T. Hoag (2013). Existence and uniqueness of a local solution for $x' = f(t,x)$ using inverse functions. *Electronic Journal of Differential Equations* 2013, 1–3. <https://ejde.math.txstate.edu/Volumes/2013/124/abstr.html>

<a id="kaper1988uniqueness" name="kaper1988uniqueness"></a>Hans G. Kaper and Man Kam Kwong (1988). Uniqueness for a class of nonlinear initial value problems. *Journal of Mathematical Analysis and Applications* 130, 467–473. [doi:10.1016/0022-247X(88)90322-8](https://doi.org/10.1016/0022-247X(88)90322-8)

<a id="lamperti1967continuous" name="lamperti1967continuous"></a>John Lamperti (1967). Continuous state branching processes. *Bulletin of the American Mathematical Society* 73, 382–386. [doi:10.1090/S0002-9904-1967-11762-2](https://doi.org/10.1090/S0002-9904-1967-11762-2)

<a id="ledoussal2009driven" name="ledoussal2009driven"></a>Pierre Le Doussal and Kay Jörg Wiese (2009). Driven particle in a random landscape: disorder correlator, avalanche distribution, and extreme value statistics of records. *Physical Review E* 79, 051105. [doi:10.1103/PhysRevE.79.051105](https://doi.org/10.1103/PhysRevE.79.051105)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)

<a id="mielke2012bv" name="mielke2012bv"></a>Alexander Mielke, Riccarda Rossi and Giuseppe Savaré (2012). BV solutions and viscosity approximations of rate-independent systems. *ESAIM: Control, Optimisation and Calculus of Variations* 18, 36–80. [doi:10.1051/cocv/2010054](https://doi.org/10.1051/cocv/2010054)

<a id="minty1962monotone" name="minty1962monotone"></a>George J. Minty (1962). Monotone (nonlinear) operators in Hilbert space. *Duke Mathematical Journal* 29, 341–346. [doi:10.1215/S0012-7094-62-02933-2](https://doi.org/10.1215/S0012-7094-62-02933-2)

<a id="molchanov1998limit" name="molchanov1998limit"></a>Ilya S. Molchanov (1998). A limit theorem for solutions of inequalities. *Scandinavian Journal of Statistics* 25, 235–242. [doi:10.1111/1467-9469.00100](https://doi.org/10.1111/1467-9469.00100)

<a id="mortici1999solvability" name="mortici1999solvability"></a>Cristinel Mortici (1999). On the solvability of the Cauchy problem. *Nieuw Archief voor Wiskunde* 17, 21–23. <https://zbmath.org/?q=an:1048.34500>

<a id="ramirez2024sticky" name="ramirez2024sticky"></a>Miriam Ramírez and Gerónimo Uribe Bravo (2024). The sticky Lévy process as a solution to a time change equation. *Journal of Mathematical Analysis and Applications* 530, 127742. [doi:10.1016/j.jmaa.2023.127742](https://doi.org/10.1016/j.jmaa.2023.127742)

<a id="rossi2013characterization" name="rossi2013characterization"></a>Riccarda Rossi and Giuseppe Savaré (2013). A characterization of energetic and BV solutions to one-dimensional rate-independent systems. *Discrete and Continuous Dynamical Systems, Series S* 6, 167–191. [doi:10.3934/dcdss.2013.6.167](https://doi.org/10.3934/dcdss.2013.6.167)

<a id="skorokhod1956limit" name="skorokhod1956limit"></a>A. V. Skorokhod (1956). Limit theorems for stochastic processes. *Theory of Probability and its Applications* 1, 261–290. [doi:10.1137/1101022](https://doi.org/10.1137/1101022)

<a id="stettner1989eine" name="stettner1989eine"></a>H. Stettner and Christine Nowak (1989). Eine verallgemeinerte Lipschitzbedingung als Eindeutigkeitskriterium bei gewöhnlichen Differentialgleichungen. *Mathematische Nachrichten* 141, 33–35. [doi:10.1002/mana.19891410105](https://doi.org/10.1002/mana.19891410105)

<a id="tikhonov1952systems" name="tikhonov1952systems"></a>A. N. Tikhonov (1952). Systems of differential equations containing small parameters in the derivatives. *Matematicheskii Sbornik (N.S.)* 31(73), 575–586. <https://www.mathnet.ru/eng/sm5548>

<a id="wend1967uniqueness" name="wend1967uniqueness"></a>D. V. V. Wend (1967). Uniqueness of solutions of ordinary differential equations. *The American Mathematical Monthly* 74, 948–950. [doi:10.1080/00029890.1967.12000056](https://doi.org/10.1080/00029890.1967.12000056)

<a id="wend1969existence" name="wend1969existence"></a>D. V. V. Wend (1969). Existence and uniqueness of solutions of ordinary differential equations. *Proceedings of the American Mathematical Society* 23, 27–33. [doi:10.1090/S0002-9939-1969-0245879-4](https://doi.org/10.1090/S0002-9939-1969-0245879-4)

<a id="whitt2002stochastic" name="whitt2002stochastic"></a>Ward Whitt (2002). *Stochastic-Process Limits*. Springer. [doi:10.1007/b97479](https://doi.org/10.1007/b97479)
