# EasyCrypt formalisation of the XOR-then-MAC combiner

`XtM.ec` is a machine-checked proof, in EasyCrypt, of the IND-CCA security of
the XOR-then-MAC KEM combiner — Theorem 1 of `paper/main.tex`.  It follows the
code outline of the BSc thesis (`thesis/main.tex`, appendix B): the module,
game, oracle and lemma names are the ones used there, and every `admit` of
the outline has been discharged.

```
./check.sh          # re-verifies everything from scratch (~20 s)
```

The development contains **no `admit`** and five axioms, all of them
modelling assumptions rather than proof obligations: associativity,
commutativity and self-cancellation of the XOR (`addpA`, `addpC`, `addKp`),
and the losslessness of the two encapsulation distributions
(`dKEM1enc_ll`, `dKEM2enc_ll`).

## 1. What is proved

The final statement is `xtm_theorem1`; `xtm_lemma1` and `xtm_lemma2` are the
two halves of it (Lemma 1 and Lemma 2 of the paper).  Writing
`Adv^IND-CCA(A)` for `|Pr[IND_CCA_P(..).main(true)] - Pr[IND_CCA_P(..).main(false)]|`,
δ₁, δ₂ for `Pr[Correctness(Ki).main() : !res]`, and `Adv^MAC(B)` for
`Pr[Exp_OT_SUF_CMA_M(MACS, B).run() : res]`, the theorem reads

```
Adv^IND-CCA_XtM(A)
  <= 2·δ₁ + 2·δ₂
   + min { Adv^IND-CCA_KEM1(B1[true]) + Adv^IND-CCA_KEM1(B1[false])
             + Adv^MAC(B3[true]) + Adv^MAC(B3[false]),
           Adv^IND-CCA_KEM2(B2[true]) + Adv^IND-CCA_KEM2(B2[false])
             + Adv^MAC(B3'[true]) + Adv^MAC(B3'[false]) }
```

for *every* adversary `A` whose `distinguish` procedure terminates whenever
its oracle does (`A_ll`).  All eight reduction adversaries are explicit
modules that run `A` once, as black box, and do a constant amount of extra
work; `B1`/`B2` make one decapsulation query per query of `A`, and `B3`/`B3'`
make one verification query per query of `A`.

This is Theorem 1 **with a factor two on every term**.  The theorem as stated
in the paper is not provable by the game sequence of the paper; §4 explains
why, and what would have to change to recover the tight bound.

## 2. Modelling choices

The paper's statement quantifies over KEMs and MACs; the formalisation
quantifies over their defining data instead of over EasyCrypt modules:

| paper | here |
|---|---|
| `KEMᵢ.KeyGen` | `dKEMᵢkg : (pk * sk) distr`, lossless |
| `KEMᵢ.Encaps` | `dKEMᵢenc : pk -> (key * ctxt) distr`, lossless |
| `KEMᵢ.Decaps` | `KEMᵢdec : sk -> ctxt -> key option` |
| canonical `MAC` | `macop : key -> msg -> tag`, keys uniform, `Verify` recomputes |

`K1`, `K2` and `MACS` are the modules built from these operators, and `S =
XtMScheme(MACS, K1, K2)` is the combiner.  Three points are worth making.

* **Decapsulation is a function.**  This is exactly the paper's own reading
  of correctness (footnote to the definition of `(1-δ)`-correctness: "note
  that `Decaps` is deterministic, so for fixed input it does not encode a
  random event").  It is *needed*: the correctness hop bounds a bad event
  that the adversary may trigger at any of its queries, whereas
  `Correctness(K).main()` decapsulates once.  With a stateful or randomised
  `Decaps` the first hop is false — a scheme whose second decapsulation of
  the same ciphertext returns garbage has correctness error 0 but makes
  `G0` and `G1` differ with probability 1.
* **The MAC is canonical**, as the paper assumes, and its keys are
  distributed like the MAC half of a KEM key.  Both are used in the third
  hop: canonicity to rule out a distinguishing query that repeats both
  challenge ciphertexts, and the key distribution so that the reduction `B3`
  can identify the MAC challenger's key with the (by then uniform) key `km1`.
  An abstract `MAC` module would make that hop unprovable.
* **The adversary `A` stays an abstract module** with arbitrary state, as in
  the outline.  Nothing is assumed about it except that it is lossless.

Everything else is as in the outline: the KEM and MAC theories are the ones
shipped with EasyCrypt (`KeyEncapsulationMechanisms`, `MAC`), cloned under
the same names (`KEM1`, `KEM2`, `CKEM`, `KEM1IND`, `CKEMIND`, with `KEM2IND`
added for Lemma 2), and the challenge-key distributions of the cloned IND
theories are instantiated with the uniform distributions on the relevant key
spaces (the outline leaves `dkeym` abstract, which makes its `startinglemma`
and `hop2h2` unprovable).

## 3. Correspondence with the outline

| paper | thesis | here |
|---|---|---|
| (eq:hop0) | `startinglemma` | `startinglemma` |
| (eq:hop1) | `hop1h1`, `hop1h2`, `hop1` | same, plus `bad1_prob`, `bad2_prob` |
| (eq:hop2_real) | `hop2h1` | `hop2h1` |
| (eq:hop2_random) | `hop2h2` | `hop2h2` |
| (eq:hop2) | `hop2` | `hop2` |
| (eq:hop3) | `hop3h1`, `hop3h2`, `hop3` | `hop3h1`, `hop3h2`, `hop3` |
| (eq:hop4) | `finallemma` | **replaced** by `otp` (see §4) |
| Lemma 1 | `xtmproof` | `chain` + `xtm_lemma1` |
| Lemma 2 | — | `chainx` + `xtm_lemma2` (all names suffixed `x`) |
| Theorem 1 | — | `xtm_theorem1` |

Changes to the games and oracles of the outline:

* **The games take the challenge bit as a parameter** (`main(b : bool)`),
  mirroring `IND_CCA_P`, because the hops have to be made in both worlds.
  The reduction adversaries cannot take a parameter — their signature is
  fixed by the security experiment they play — so they read the world they
  simulate from a module `Bs : BitSel`, and the theorem instantiates that
  with `BitTrue` and `BitFalse`.
* **`Oracle_1h1` and `Oracle_1` substitute instead of aborting.**  The
  outline rejects a query when `c1 = c1*` but the decapsulated key differs
  from the encapsulated one; the games here use the encapsulated key for
  such a query instead.  Both are indistinguishable from `G0` up to a
  decapsulation failure, but the outline's version breaks `hop2h1`: the
  reduction `B1` does not know `sk1` and so cannot detect the mismatch,
  hence cannot simulate an aborting `G1`.  (This is the formal counterpart
  of the informal step "if `B1` receives `c1 ≠ c1*` … it queries its own
  oracle to get the right key" in §Pen and paper.)
* **Ghost state.**  `GhostBad.bad1`/`bad2` record whether the challenge
  ciphertexts decapsulate correctly; they are written once, before `A`
  runs, and are the "bad" events of the first hop.  `GhostM.badm` records
  that `A` submitted a forgery, and is the bad event of the third hop.  All
  three are write-only; they do not influence any game.
* **`hop3h2` replaces the outline's `hop3h1`/`hop3h2` pair.**  The outline
  phrases the reasoning "a distinguishing query must have `c1 = c1*` and
  `c2 ≠ c2*`" as two lemmas about the query list `qs`.  Here that reasoning
  is in the definition of `GhostM.badm`, which is set exactly when a query
  is a forgery, i.e. when it verifies under `km1` and differs from the
  challenge message/tag pair.  `hop3h1` then shows that `G2` and `G3` agree
  until that happens, and `hop3h2` turns it into a forgery.
* **`O_KEM1` and the second `O_MAC`.**  The outline declares an abstract
  decapsulation oracle `O_KEM1` and uses it in the final statement; that
  makes the statement false, since the reduction only simulates `G1`
  correctly when the oracle is the standard CCA2 one.  It is replaced by
  `KEM1.O_CCA2_Default` (resp. `KEM2.O_CCA2_Default`).  The outline also
  declares a module `O_MAC` inside the section that shadows the concrete
  `O_MAC` used by `Exp_OT_SUF_CMA_M` and is never used; it is dropped.

## 4. The gap in the paper's proof

Equation (eq:hop4) of the paper claims

> `Pr[G3] = Pr[IND-CCA_1(KEM, A) = 1]`

and `finallemma` in the outline is its EasyCrypt rendering.  **This is not
true**, and no choice of invariants will make EasyCrypt accept it.  `G3`
differs from the ideal game in two further ways besides the challenge key:

1. the first tag `t1*` of the challenge ciphertext is computed under the
   *resampled* key `km1` (the change made in `G2`), not under the key that
   `KEM1.Encaps` actually produced;
2. the decapsulation oracle of `G3` rejects every query that reuses `c1*`.

A counterexample to the lemma as stated (it quantifies over all `KEM1`,
`KEM2`, `MAC` and `A`, with no security assumption): let `KEM1.Encaps`
return a fixed key `(s₀, m₀)` and ciphertext, and let `macop` be injective
in its key argument.  Then `A`, which knows the scheme, can recompute
`macop m₀ (c1*‖c2*)` and compare it with `t1*`; it outputs 1 with
probability 1 in `IND-CCA_1` and with negligible probability in `G3`.

What the paper's argument does establish is that **in `G3` the challenge key
is uniform and independent of the adversary's view**: `ks1` is uniform,
every query that could expose it is rejected, and the remaining uses of the
resampled key only involve its MAC half.  That is lemma `otp` here:

```
Pr[Game_3(..).main(true)] = Pr[Game_3(..).main(false)]
```

i.e. `G3` does not depend on the challenge bit at all.  The chain of hops is
therefore run **in both worlds** and joined at `G3`:

```
|Pr[IND_1] - Pr[IND_0]| <= |Pr[IND_1] - Pr[G3(1)]|      (chain, b = true)
                         + |Pr[G3(1)] - Pr[G3(0)]|      ( = 0, by otp )
                         + |Pr[G3(0)] - Pr[IND_0]|      (chain, b = false)
```

which is where the factor two and the second reduction adversary per
assumption come from.  The loss is not an artefact of the formalisation:

* each of the two chains pays the correctness error once, and the two bad
  events are different events (the adversary behaves differently in the two
  worlds), so they cannot be shared;
* the MAC hop cannot be made before the KEM hop — `B3` can only embed its
  challenge key once `km1` has become uniform — so the ideal side needs its
  own KEM hop before its own MAC hop.

A single reduction adversary per assumption can be recovered by letting it
sample the world itself, at the price of an explicit factor two in front of
that term; the bound above is the slightly sharper version, with the two
worlds separated.  Either way the paper's Theorem 1 holds only up to a
factor two, unless its proof is restructured (or the advantage of the
combined KEM is defined as `|Pr[b' = b] - 1/2|` while those of the
components keep the two-world definition, in which case the factors cancel
— a convention mismatch that is worth stating explicitly in the paper).

## 5. Layout of `XtM.ec`

```
types, distributions, XOR                     (§ Types … § Imported theories)
K1, K2, MACS                                  the schemes as modules
Exp_OT_SUF_CMA_M                              OT-SUF-CMA-M experiment (outline)
XtMScheme                                     Listing 3 of the paper
GhostBad, GhostM, Oracle_0/1h1/1/3, Game_0/2  the game sequence for Lemma 1
Oracle_1x, Oracle_3x, Game_2x                 the game sequence for Lemma 2
BitSel, BitTrue, BitFalse                     the world a reduction simulates
B1_Adv, B3_Adv, B2_Adv, B3x_Adv               the reduction adversaries
section Proof                                 all hops, `chain` and `chainx`
section Theorem                                xtm_lemma1, xtm_lemma2, xtm_theorem1
```
