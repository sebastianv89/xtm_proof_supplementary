# XOR-then-MAC is robust: Theorem 1 of ePrint 2018/903 in EasyCrypt

`XtM.ec` formalizes Theorem 1 of

> N. Bindel, J. Brendel, M. Fischlin, B. Goncalves, D. Stebila.
> *Hybrid Key Encapsulation Mechanisms and Authenticated Key Exchange.*
> PQCrypto 2019; full version IACR ePrint 2018/903 (`2018-903.pdf`).

The theorem states that the XOR-then-MAC combiner `XtM[K1, K2, M]`
(Figure 6) is IND-CCA (resp. IND-CPA) secure as soon as one of the two
input KEMs is, provided the two-key MAC `M` is one-time strongly unforgeable
with multiple verification queries (Figure 7):

```
Adv^{ind-atk}_{XtM}(A) <= 2 min{Adv_{K1}(B1), Adv_{K2}(B2)} + Adv^{OT-sEUF}_M(B3)
```

## Checking

```
easycrypt compile XtM.ec
```

Checked with EasyCrypt `r2026.09` (git `26b6596`), provers Alt-Ergo 2.6,
CVC5 1.0.8, Z3 4.12.6. No `admit`.

## Layout of `XtM.ec`

| Part | Contents |
|---|---|
| `KEM` (abstract theory) | KEM syntax, the two-stage IND-CCA experiment of Figure 3 (`IND_CCA`) and the single-stage IND-CPA experiment of Figure 2 (`IND_CPA`), each with a fixed-bit variant, and the lemma relating the advantage to the difference of the two fixed-bit games (`IND_CCA_split`, `IND_CPA_split`). |
| `MAC` (abstract theory) | Two-key MACs and the `XyZ-OT-sEUF` experiment of Figure 7 (`OT_sEUF`), where the adversary chooses one of the two keys. |
| top level | The ingredients: `kkem` (the XOR-able `k_kem` halves), the key halves `kmac1`, `kmac2`, the operators of `K1`, `K2`, `M`, the instantiated notions `K1`, `K2`, `M`, `XK`, and the combiner `XtM` of Figure 6. |
| `Case1` | The proof of the paper for the case where `K1` is the secure KEM: Games 1-3 of the paper, an extra Game 4, the reductions `B1` (to K1) and `B3` (to the MAC), and `Theorem1_K1`. `B3_queries` is the query-count claim. |
| `Case2` | The same for `K2` ("the proof holds analogously for K2"): `B2`, `B3`, `Theorem1_K2`. |
| `Theorem1` | The statement with the `min`, obtained from the two cases. |
| `CPA1`, `CPA2`, `Theorem1_cpa` | The ind-cpa case, with the better bound `2 min{...}` (no MAC term) and no correctness assumption. |

The game sequence of `Case1` follows the paper's proof:

* **Game 0 -> Game 1** (`G0_B1`, `G1_B1`): the K1 key of the challenge is
  replaced by a random `(r_kem, r_mac)`, also in the decapsulation of
  ciphertexts starting with `c1*`. `B1` simulates Game 0 when its challenge
  key is real and Game 1 when it is random, and outputs whether `A` guessed
  the bit `B1` drew for it; the factor 2 comes from `IND_CCA_split`.
* **Game 1 -> Game 2** (`G1_G2`): `r_kem` is replaced by `r_kem ⊕ k*_kem,2`
  (a bijection on the uniform key space).
* **Game 2 -> Game 3** (`G2_G3`): the oracle rejects every `(c1*, _, _)`;
  the games are identical until a fresh valid tag is submitted (`bad`).
* **Game 3 -> Game 4** (`G3_G4_equiv`): the challenge key is uniform in both
  branches, so the bit can be drawn after `A` is done. Game 4 is where the
  bit is visibly hidden (`G4_half`) and where `bad` is a MAC forgery of `B3`
  (`G4_B3`).

## Modelling choices and where they show up

* EasyCrypt only models classical adversaries, so the paper's two-stage
  `XyZ` notions collapse to the `CcC` case. The two-stage *structure*
  (a first stage with oracle access, a second stage without) is kept
  (`Adv` in `KEM` and `MAC`), so the reductions are visibly of the same
  type as the adversary.
* Advantages are `|Pr[Expt => 1] - 1/2|` with a sampled bit, as in the
  paper.
* Algorithms are operators: distributions for `KeyGen`, `Encaps`, `MAC`,
  functions for `Decaps` and `MVf`. Session keys are pairs
  `k_kem || k_mac`; the `k_kem` half is uniform over an XOR group
  (`kkem`, axiomatised like `BitWord`: associative, commutative, `x ⊕ x = 0`,
  lossless full uniform distribution).
* The paper's Game 1 implicitly uses that `Decaps_1(sk1, c1*)` returns the
  key encapsulated by `c1*`, so the ind-cca bound for the K1 case assumes K1
  perfectly correct (hypothesis of `Theorem1_K1`), and symmetrically for
  K2. (With an ε-correct KEM, an additive ε would appear in the bound.) The
  ind-cpa case needs no correctness.
* The MAC adversary differs between the two cases of the `min` (it must
  supply the MAC key half derived from the *insecure* KEM), so the combined
  `Theorem1` carries the `max` of the two MAC advantages; the per-case
  statements `Theorem1_K1` / `Theorem1_K2` are the precise ones.
* All adversaries are assumed terminating (`islossless`), as usual.
