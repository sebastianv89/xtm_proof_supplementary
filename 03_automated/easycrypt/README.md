# EasyCrypt proof of Theorem 1

`XtM.ec` formalises Theorem 1 of `paper/main.tex` (hybrid IND-CCA security
of the XOR-then-MAC combiner `XtM[KEM1, KEM2, MAC]`), following the game
sequence G0 .. G7 of Lemma 1 and deriving Lemma 2 from Lemma 1 by the
symmetry of the construction.

Check it with

```
easycrypt compile easycrypt/XtM.ec
```

(tested with EasyCrypt `r2026.09-68-g26b6596`, provers Alt-Ergo 2.6.0,
CVC5 1.0.8, Z3 4.12.6; takes a few seconds).  There are no `admit`s.

## Layout

| Part | Content |
|------|---------|
| key material | `key` (the secret part k^s, an XOR group), `mkey` (MAC key), uniform distributions `dkey`, `dmkey` |
| canonical MAC | `mac`, the Verify oracle `OVer`, experiment `OTSUFCMAM` (Listing 2) |
| `KEM` (abstract theory) | `Scheme`, `CorrectnessError` (Pr = delta), `OCCA`, `INDCCA` with provided bit (Listing 1) |
| `XtMProof` (abstract theory) | the combiner `XtM` (Listing 3), games `G1`, `G2`, `G3`, wrapper `RandK`, reductions `B1`, `B4`, the hops and `lemma1` |
| instantiation | clones `P` (XtM[KEM1, KEM2]) and `PM` (the mirror XtM[KEM2, KEM1]), wrapper `Swap`, `lemma2`, `theorem1` |

## Statement

`theorem1` says: for any `K1`, `K2` (with lossless key generation and
encapsulation) and any lossless adversary `A`,

```
|Pr[INDCCA(XtM(K1,K2), A).main(false)] - Pr[INDCCA(XtM(K1,K2), A).main(true)]|
  <= 2 * ( delta_1 + delta_2
         + min { max {Adv_KEM1(B1'), Adv_KEM1(B1'')},
                 max {Adv_KEM2(B2'), Adv_KEM2(B2'')} }
         + max { Adv_MAC(B4'), Adv_MAC(B4''), Adv_MAC(B5'), Adv_MAC(B5'') } )
```

where `delta_i = Pr[CorrectnessError(Ki).main()]`, and the reductions are
explicit modules: `B1' = P.B1(K2, A)`, `B1'' = P.B1(K2, P.RandK(A))`,
`B4' = P.B4(K1, K2, A)`, `B4'' = P.B4(K1, K2, P.RandK(A))`, and the
`B2`/`B5` ones are the same modules of the mirror clone run on `Swap(A)`.
The paper's `argmax` over two adversaries is rendered as the maximum of
their advantages, and its `B3` as the maximum over the four MAC reductions.

## Modelling choices

* Decapsulation is a deterministic operator (`decaps1`, `decaps2`,
  `xtm_decaps`); key generation and encapsulation are procedures.  The
  paper notes that Decaps is deterministic.
* KEM keys are pairs `(k^s, k^m)`; the IND-CCA key distribution of the
  component KEMs is `dkey `*` dmkey`, that of XtM is `dkey`.
* The MAC is canonical: `Verify(k, m, t) = (mac k m = t)`; the MAC key is
  sampled from `dmkey`, the distribution of the MAC part of a KEM key.
* The MAC message `c1 || c2` is `encode c1 c2` for an injective `encode`
  (the paper assumes fixed-size components, which gives injectivity).
* The games with uniform `k*` (G4 .. G7) are not separate modules: they
  are the games with real `k*` run against `RandK(A)`, which discards the
  key it is given and runs `A` on a fresh uniform key.  This is why every
  reduction appears twice (on `A` and on `RandK(A)`), exactly as `B1'`,
  `B1''` and `B4'`, `B4''` in the paper.
* Hypotheses: `keygen`/`encaps` of both KEMs and `A` are lossless, and
  `A`, `K1`, `K2` do not share state with each other or with the games.

## Deviation from the paper

In Listing 4, G1 rejects a query with `c_i = c_i*` whenever
`Decaps(sk_i, c_i*) <> k_i*`.  The reduction `B1'` cannot perform that
check for `i = 1`: it does not know `sk_1`, cannot query its oracle on
`c_1*`, and does not know whether `k_1*` is the real key.  The formal G1
therefore uses `k_i*` directly as the decapsulation of `c_i*`.  G0 and G1
still differ only when a challenge encapsulation fails to decapsulate,
so the bound `delta_1 + delta_2` of equation (hop1) is unchanged and the
rest of the proof is as in the paper.

Not formalised: running-time claims and the count of verification
queries made by the MAC adversary.
