(* ------------------------------------------------------------------------ *)
(* XOR-then-MAC KEM combiner: formalization of Theorem 1 of                 *)
(*                                                                          *)
(*   N. Bindel, J. Brendel, M. Fischlin, B. Goncalves, D. Stebila.          *)
(*   Hybrid Key Encapsulation Mechanisms and Authenticated Key Exchange.    *)
(*   PQCrypto 2019; full version: IACR ePrint 2018/903.                     *)
(*                                                                          *)
(* Theorem 1 (XOR-then-MAC is robust). For any adversary A against          *)
(* XtM[K1, K2, M] there are B1, B2, B3 with                                 *)
(*                                                                          *)
(*   Adv^{ind-atk}_{XtM}(A)                                                 *)
(*     <= 2 min{Adv^{ind-atk}_{K1}(B1), Adv^{ind-atk}_{K2}(B2)}             *)
(*        + Adv^{OT-sEUF}_{M}(B3),                                          *)
(*                                                                          *)
(* and B3 makes at most as many verification queries as A makes             *)
(* decapsulation queries. The main results of this file are                 *)
(*                                                                          *)
(*   Case1.Theorem1_K1, Case2.Theorem1_K2, Theorem1   (ind-cca)             *)
(*   Case1.B3_queries,  Case2.B3_queries              (query count)         *)
(*   CPA1.Theorem1_K1_cpa, CPA2.Theorem1_K2_cpa, Theorem1_cpa  (ind-cpa)    *)
(*                                                                          *)
(* Modelling choices:                                                       *)
(*                                                                          *)
(* - EasyCrypt only models classical adversaries, so the two-stage XyZ      *)
(*   notions of the paper collapse to the CcC case. The game structure of   *)
(*   Figures 3 and 7 (a first stage with oracle access, a second stage      *)
(*   without) is nevertheless kept, so that the reductions B1, B2 and B3    *)
(*   are visibly "of the same type" as the adversary A they run.            *)
(* - Advantages are |Pr[Expt => 1] - 1/2| with a sampled challenge bit, as   *)
(*   in the paper; the factor 2 comes from passing to the difference of the *)
(*   two fixed-bit games (KEM.IND_CCA_split).                               *)
(* - The algorithms of K1, K2 and M are operators: distributions for the    *)
(*   probabilistic ones (KeyGen, Encaps, MAC), functions for the            *)
(*   deterministic ones (Decaps, MVf). Session keys are pairs               *)
(*   k_kem || k_mac, and the key spaces are uniform over the k_kem half,    *)
(*   which carries the XOR.                                                 *)
(* - The paper's Game 1 silently uses that Decaps_1(sk1, c1* ) returns the   *)
(*   key encapsulated by c1*: the ind-cca bound for the K1 case therefore   *)
(*   assumes K1 (perfectly) correct, and symmetrically for K2. The ind-cpa  *)
(*   case needs no such assumption.                                         *)
(* - The MAC adversary differs between the two cases of the min (it must    *)
(*   supply the key half derived from the insecure KEM), so the combined    *)
(*   statement Theorem1 carries the max of the two MAC advantages.          *)
(* - All adversaries are assumed terminating (lossless), as usual.          *)
(*                                                                          *)
(* Checked with EasyCrypt r2026.09 (git 26b6596): `easycrypt compile XtM.ec`*)
(* ------------------------------------------------------------------------ *)
require import AllCore Distr DBool DProd List.
require SampleBool.

(* ======================================================================== *)
(* Section 2: KEMs and two-stage IND-CCA security (Figure 3)                *)
(* ======================================================================== *)
abstract theory KEM.

type pkey, skey, ctxt, key.

(* the key space K, as the distribution the random challenge key is drawn from *)
op dkey : key distr.

module type Scheme = {
  proc keygen() : pkey * skey
  proc encaps(pk : pkey) : ctxt * key
  proc decaps(sk : skey, c : ctxt) : key option
}.

module type DecOracle = {
  proc decaps(c : ctxt) : key option
}.

(* two-stage adversary A = (A1, A2): A1 gets the decapsulation oracle, A2 does not *)
module type Adv (O : DecOracle) = {
  proc a1(pk : pkey, c : ctxt, k : key) : unit { O.decaps }
  proc a2() : bool { }
}.

(* Decaps_bot of Figure 3: the decapsulation oracle, rejecting the challenge *)
module Decaps_bot (S : Scheme) = {
  var sk : skey
  var cs : ctxt

  proc init(sk0 : skey, c0 : ctxt) : unit = {
    sk <- sk0;
    cs <- c0;
  }

  proc decaps(c : ctxt) : key option = {
    var r : key option;

    if (c = cs) {
      r <- None;
    } else {
      r <@ S.decaps(sk, c);
    }
    return r;
  }
}.

(* Expt^{ind-cca} of Figure 3 (b = false: real key, b = true: random key) *)
module IND_CCA (S : Scheme) (A : Adv) = {
  proc main() : bool = {
    var pk : pkey;
    var sk : skey;
    var c : ctxt;
    var k0, k1 : key;
    var b, b' : bool;

    (pk, sk) <@ S.keygen();
    (c, k0) <@ S.encaps(pk);
    k1 <$ dkey;
    b <$ {0,1};
    Decaps_bot(S).init(sk, c);
    A(Decaps_bot(S)).a1(pk, c, if b then k1 else k0);
    b' <@ A(Decaps_bot(S)).a2();
    return b' = b;
  }
}.

(* the same experiment with the bit provided as input, returning A's guess *)
module IND_CCA_P (S : Scheme) (A : Adv) = {
  proc main(b : bool) : bool = {
    var pk : pkey;
    var sk : skey;
    var c : ctxt;
    var k0, k1 : key;
    var b' : bool;

    (pk, sk) <@ S.keygen();
    (c, k0) <@ S.encaps(pk);
    k1 <$ dkey;
    Decaps_bot(S).init(sk, c);
    A(Decaps_bot(S)).a1(pk, c, if b then k1 else k0);
    b' <@ A(Decaps_bot(S)).a2();
    return b';
  }
}.

(* ---- Adv^{ind-cca}(A) = |Pr[IND_CCA ⇒ 1] - 1/2| as the difference of the two
        fixed-bit games: the source of the factor 2 in Theorem 1               ---- *)
module W (S : Scheme) (A : Adv) = {
  proc work(b : bool) : bool = {
    var r;
    r <@ IND_CCA_P(S, A).main(b);
    return r;
  }
}.

lemma IND_CCA_Rand (S <: Scheme {-Decaps_bot}) (A <: Adv {-S, -Decaps_bot}) &m :
  Pr[IND_CCA(S, A).main() @ &m : res]
  = Pr[SampleBool.MB.M.Rand(W(S, A)).main() @ &m : res.`1 = res.`2].
proof.
byequiv => //.
proc; inline *.
swap{1} 4 -3.
wp; call (: ={glob S, glob Decaps_bot}).
call (: ={glob S, glob Decaps_bot}).
+ by proc; if; [smt() | auto | call (: true); auto].
wp; rnd; call (: true); call (: true); wp; rnd; auto.
qed.

lemma W_P (S <: Scheme {-Decaps_bot}) (A <: Adv {-S, -Decaps_bot}) &m b (P : bool -> bool) :
  Pr[W(S, A).work(b) @ &m : P res] = Pr[IND_CCA_P(S, A).main(b) @ &m : P res].
proof.
byequiv (: ={glob S, glob A, arg} ==> ={res}) => //.
by proc; inline{1} 1; wp; sim.
qed.

lemma IND_CCA_split (S <: Scheme {-Decaps_bot}) (A <: Adv {-S, -Decaps_bot}) &m :
  Pr[IND_CCA_P(S, A).main(false) @ &m : true] = 1%r =>
  Pr[IND_CCA(S, A).main() @ &m : res] - 1%r/2%r
  = 1%r/2%r * (  Pr[IND_CCA_P(S, A).main(true) @ &m : res]
               - Pr[IND_CCA_P(S, A).main(false) @ &m : res]).
proof.
move=> ll.
rewrite (IND_CCA_Rand S A &m).
rewrite (SampleBool.Sample_bool_lossless (W(S, A)) &m).
+ by rewrite (W_P S A &m false (fun _ => true)).
by rewrite (W_P S A &m true (fun b => b)) (W_P S A &m false (fun b => b)).
qed.

lemma IND_CCA_P_ll (S <: Scheme {-Decaps_bot}) (A <: Adv {-S, -Decaps_bot}) b &m :
  islossless S.keygen => islossless S.encaps => islossless S.decaps => is_lossless dkey =>
  (forall (O <: DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: DecOracle {-A}), islossless A(O).a2) =>
  Pr[IND_CCA_P(S, A).main(b) @ &m : true] = 1%r.
proof.
move=> kg_ll enc_ll dec_ll dkey_ll a1_ll a2_ll.
byphoare => //; proc.
call (a2_ll (Decaps_bot(S))).
call (a1_ll (Decaps_bot(S)) _).
+ by proc; if; [auto | call dec_ll; auto].
by inline *; auto; call enc_ll; call kg_ll; auto.
qed.

(* ---- IND-CPA (Figure 2, without the random oracle): a single-stage
        adversary without decapsulation oracle                             ---- *)
module type AdvCPA = {
  proc distinguish(pk : pkey, c : ctxt, k : key) : bool
}.

module IND_CPA (S : Scheme) (A : AdvCPA) = {
  proc main() : bool = {
    var pk : pkey;
    var sk : skey;
    var c : ctxt;
    var k0, k1 : key;
    var b, b' : bool;

    (pk, sk) <@ S.keygen();
    (c, k0) <@ S.encaps(pk);
    k1 <$ dkey;
    b <$ {0,1};
    b' <@ A.distinguish(pk, c, if b then k1 else k0);
    return b' = b;
  }
}.

module IND_CPA_P (S : Scheme) (A : AdvCPA) = {
  proc main(b : bool) : bool = {
    var pk : pkey;
    var sk : skey;
    var c : ctxt;
    var k0, k1 : key;
    var b' : bool;

    (pk, sk) <@ S.keygen();
    (c, k0) <@ S.encaps(pk);
    k1 <$ dkey;
    b' <@ A.distinguish(pk, c, if b then k1 else k0);
    return b';
  }
}.

module WCPA (S : Scheme) (A : AdvCPA) = {
  proc work(b : bool) : bool = {
    var r;
    r <@ IND_CPA_P(S, A).main(b);
    return r;
  }
}.

lemma IND_CPA_Rand (S <: Scheme) (A <: AdvCPA {-S}) &m :
  Pr[IND_CPA(S, A).main() @ &m : res]
  = Pr[SampleBool.MB.M.Rand(WCPA(S, A)).main() @ &m : res.`1 = res.`2].
proof.
byequiv => //.
proc; inline *.
swap{1} 4 -3.
wp; call (: true); wp; rnd; call (: true); call (: true); wp; rnd; auto.
qed.

lemma WCPA_P (S <: Scheme) (A <: AdvCPA {-S}) &m b (P : bool -> bool) :
  Pr[WCPA(S, A).work(b) @ &m : P res] = Pr[IND_CPA_P(S, A).main(b) @ &m : P res].
proof.
byequiv (: ={glob S, glob A, arg} ==> ={res}) => //.
by proc; inline{1} 1; wp; sim.
qed.

lemma IND_CPA_split (S <: Scheme) (A <: AdvCPA {-S}) &m :
  Pr[IND_CPA_P(S, A).main(false) @ &m : true] = 1%r =>
  Pr[IND_CPA(S, A).main() @ &m : res] - 1%r/2%r
  = 1%r/2%r * (  Pr[IND_CPA_P(S, A).main(true) @ &m : res]
               - Pr[IND_CPA_P(S, A).main(false) @ &m : res]).
proof.
move=> ll.
rewrite (IND_CPA_Rand S A &m).
rewrite (SampleBool.Sample_bool_lossless (WCPA(S, A)) &m).
+ by rewrite (WCPA_P S A &m false (fun _ => true)).
by rewrite (WCPA_P S A &m true (fun b => b)) (WCPA_P S A &m false (fun b => b)).
qed.

lemma IND_CPA_P_ll (S <: Scheme) (A <: AdvCPA {-S}) b &m :
  islossless S.keygen => islossless S.encaps => is_lossless dkey =>
  islossless A.distinguish =>
  Pr[IND_CPA_P(S, A).main(b) @ &m : true] = 1%r.
proof.
move=> kg_ll enc_ll dkey_ll a_ll.
byphoare => //; proc.
by call a_ll; auto; call enc_ll; call kg_ll; auto.
qed.

end KEM.

(* ======================================================================== *)
(* Section 3.1.2: two-key MACs and one-time strong unforgeability with       *)
(* multiple verifications, against an adversary choosing one of the two     *)
(* keys (Figure 7)                                                          *)
(* ======================================================================== *)
abstract theory MAC.

type key1, key2, msg, tag.

op dkey1 : key1 distr.
op dkey2 : key2 distr.

op mac : key1 * key2 -> msg -> tag distr.
op mvf : key1 * key2 -> msg -> tag -> bool.

(* the key used in the experiment: b = true means the adversary supplies the
   first key (k* = (k*_1, k_2)), b = false the second (k* = (k_1, k*_2))     *)
op mkkey (b : bool) (k1 : key1) (k2 : key2) (ka : key1 * key2) : key1 * key2 =
  if b then (ka.`1, k2) else (k1, ka.`2).

module type VfOracle = {
  proc verify(m : msg, t : tag, ka : key1 * key2) : bool
}.

(* A1 is split into the choice of the message (and key) and the stage with the
   verification oracle; A2 outputs the forgery without oracle access           *)
module type Adv (O : VfOracle) = {
  proc choose() : msg * bool * (key1 * key2) { }
  proc a1(t : tag) : unit { O.verify }
  proc a2() : msg * tag * (key1 * key2) { }
}.

module OT_sEUF (A : Adv) = {
  var k1 : key1
  var k2 : key2
  var b  : bool
  var qV : int

  module O = {
    proc verify(m : msg, t : tag, ka : key1 * key2) : bool = {
      qV <- qV + 1;
      return mvf (mkkey b k1 k2 ka) m t;
    }
  }

  proc main() : bool = {
    var m, m' : msg;
    var t, t' : tag;
    var ka, ka' : key1 * key2;

    qV <- 0;
    k1 <$ dkey1;
    k2 <$ dkey2;
    (m, b, ka) <@ A(O).choose();
    t <$ mac (mkkey b k1 k2 ka) m;
    A(O).a1(t);
    (m', t', ka') <@ A(O).a2();
    return mvf (mkkey b k1 k2 ka') m' t' /\ (m', t') <> (m, t);
  }
}.

end MAC.

(* ======================================================================== *)
(* The ingredients of XtM[K1, K2, M]                                        *)
(* ======================================================================== *)

(* ---- session keys: k = k_kem || k_mac. The k_kem halves are bit strings of
        a fixed length, i.e. an XOR group carrying the uniform distribution ---- *)
type kkem.

op zero : kkem.
op (+^) : kkem -> kkem -> kkem.

axiom xorA : associative (+^).
axiom xorC : commutative (+^).
axiom xorK : forall x, x +^ x = zero.
axiom xor0 : forall x, x +^ zero = x.

lemma xorKr (x k : kkem) : (x +^ k) +^ k = x.
proof. by rewrite -xorA xorK xor0. qed.

lemma xorKl (x k : kkem) : k +^ (x +^ k) = x.
proof. by rewrite xorC xorKr. qed.

op dkkem : kkem distr.

axiom dkkem_ll   : is_lossless dkkem.
axiom dkkem_fu   : is_full dkkem.
axiom dkkem_funi : is_funiform dkkem.

(* the k_mac halves of the keys of K1 and K2 *)
type kmac1, kmac2.

op dkmac1 : kmac1 distr.
op dkmac2 : kmac2 distr.

axiom dkmac1_ll : is_lossless dkmac1.
axiom dkmac2_ll : is_lossless dkmac2.

(* ---- the input KEMs K1 and K2, with key spaces kkem * kmac1 and kkem * kmac2 ---- *)
type pkey1, skey1, ctxt1.

op keygen1 : (pkey1 * skey1) distr.
op encaps1 : pkey1 -> (ctxt1 * (kkem * kmac1)) distr.
op decaps1 : skey1 -> ctxt1 -> (kkem * kmac1) option.

axiom keygen1_ll : is_lossless keygen1.
axiom encaps1_ll : forall pk, is_lossless (encaps1 pk).

type pkey2, skey2, ctxt2.

op keygen2 : (pkey2 * skey2) distr.
op encaps2 : pkey2 -> (ctxt2 * (kkem * kmac2)) distr.
op decaps2 : skey2 -> ctxt2 -> (kkem * kmac2) option.

axiom keygen2_ll : is_lossless keygen2.
axiom encaps2_ll : forall pk, is_lossless (encaps2 pk).

(* ---- the two-key MAC M = (MKG, MAC, MVf), over the pair of ciphertexts ---- *)
type tag.

op mac : kmac1 * kmac2 -> ctxt1 * ctxt2 -> tag distr.
op mvf : kmac1 * kmac2 -> ctxt1 * ctxt2 -> tag -> bool.

axiom mac_ll : forall k m, is_lossless (mac k m).

(* ---- the security notions, instantiated ---- *)
clone KEM as K1 with
  type pkey <- pkey1,
  type skey <- skey1,
  type ctxt <- ctxt1,
  type key  <- kkem * kmac1,
  op   dkey <- dkkem `*` dkmac1.

clone KEM as K2 with
  type pkey <- pkey2,
  type skey <- skey2,
  type ctxt <- ctxt2,
  type key  <- kkem * kmac2,
  op   dkey <- dkkem `*` dkmac2.

clone MAC as M with
  type key1 <- kmac1,
  type key2 <- kmac2,
  type msg  <- ctxt1 * ctxt2,
  type tag  <- tag,
  op   dkey1 <- dkmac1,
  op   dkey2 <- dkmac2,
  op   mac   <- mac,
  op   mvf   <- mvf.

(* the combined KEM has key space kkem *)
clone KEM as XK with
  type pkey <- pkey1 * pkey2,
  type skey <- skey1 * skey2,
  type ctxt <- (ctxt1 * ctxt2) * tag,
  type key  <- kkem,
  op   dkey <- dkkem.

module K1S : K1.Scheme = {
  proc keygen() : pkey1 * skey1 = {
    var r;
    r <$ keygen1;
    return r;
  }

  proc encaps(pk : pkey1) : ctxt1 * (kkem * kmac1) = {
    var r;
    r <$ encaps1 pk;
    return r;
  }

  proc decaps(sk : skey1, c : ctxt1) : (kkem * kmac1) option = {
    return decaps1 sk c;
  }
}.

module K2S : K2.Scheme = {
  proc keygen() : pkey2 * skey2 = {
    var r;
    r <$ keygen2;
    return r;
  }

  proc encaps(pk : pkey2) : ctxt2 * (kkem * kmac2) = {
    var r;
    r <$ encaps2 pk;
    return r;
  }

  proc decaps(sk : skey2, c : ctxt2) : (kkem * kmac2) option = {
    return decaps2 sk c;
  }
}.

(* ======================================================================== *)
(* Section 3.1.1: the XOR-then-MAC combiner XtM[K1, K2, M] (Figure 6)        *)
(* ======================================================================== *)

(* lines 3-6 of Decaps_XtM, given the two decapsulated keys *)
op xtm_dec (k1 : (kkem * kmac1) option) (k2 : (kkem * kmac2) option)
           (c : ctxt1 * ctxt2) (t : tag) : kkem option =
  if k1 <> None /\ k2 <> None /\ mvf ((oget k1).`2, (oget k2).`2) c t
  then Some ((oget k1).`1 +^ (oget k2).`1)
  else None.

module XtM : XK.Scheme = {
  proc keygen() : (pkey1 * pkey2) * (skey1 * skey2) = {
    var pk1, sk1, pk2, sk2;

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    return ((pk1, pk2), (sk1, sk2));
  }

  proc encaps(pk : pkey1 * pkey2) : ((ctxt1 * ctxt2) * tag) * kkem = {
    var c1, c2, k1, k2, t;

    (c1, k1) <$ encaps1 pk.`1;
    (c2, k2) <$ encaps2 pk.`2;
    t <$ mac (k1.`2, k2.`2) (c1, c2);
    return (((c1, c2), t), k1.`1 +^ k2.`1);
  }

  proc decaps(sk : skey1 * skey2, c : (ctxt1 * ctxt2) * tag) : kkem option = {
    return xtm_dec (decaps1 sk.`1 c.`1.`1) (decaps2 sk.`2 c.`1.`2) c.`1 c.`2;
  }
}.

(* ======================================================================== *)
(* Section 3.1.3, Theorem 1: the proof for the case where K1 is the secure  *)
(* KEM                                                                      *)
(* ======================================================================== *)
theory Case1.

(* --- Game 1: the K1 key of the challenge is replaced by a uniformly random
       r1 = (r_kem, r_mac), consistently in the challenge and in the
       decapsulation of every ciphertext with first component c1*          --- *)
module G1 (A : XK.Adv) = {
  var sk1 : skey1
  var sk2 : skey2
  var c1s : ctxt1
  var cs  : (ctxt1 * ctxt2) * tag
  var r1  : kkem * kmac1

  module O = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k1, r;

      if (c = cs) {
        r <- None;
      } else {
        k1 <- if c.`1.`1 = c1s then Some r1 else decaps1 sk1 c.`1.`1;
        r <- xtm_dec k1 (decaps2 sk2 c.`1.`2) c.`1 c.`2;
      }
      return r;
    }
  }

  proc main() : bool = {
    var pk1, pk2, k1s, c2s, k2s, rkem, rmac, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c1s, k1s) <$ encaps1 pk1;
    rkem <$ dkkem;
    rmac <$ dkmac1;
    r1 <- (rkem, rmac);
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (r1.`2, k2s.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k0 <- r1.`1 +^ k2s.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    A(O).a1((pk1, pk2), cs, if b then k1 else k0);
    b' <@ A(O).a2();
    return b' = b;
  }
}.

(* --- Game 2: r_kem is replaced by r_kem ⊕ k*_kem,2 everywhere, so that the
       real challenge key becomes (r_kem ⊕ k*_kem,2) ⊕ k*_kem,2 = r_kem    --- *)
module G2 (A : XK.Adv) = {
  var sk1 : skey1
  var sk2 : skey2
  var c1s : ctxt1
  var cs  : (ctxt1 * ctxt2) * tag
  var r1  : kkem * kmac1
  var k2s : kkem * kmac2

  module O = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k1, r;

      if (c = cs) {
        r <- None;
      } else {
        k1 <- if c.`1.`1 = c1s then Some (r1.`1 +^ k2s.`1, r1.`2)
              else decaps1 sk1 c.`1.`1;
        r <- xtm_dec k1 (decaps2 sk2 c.`1.`2) c.`1 c.`2;
      }
      return r;
    }
  }

  proc main() : bool = {
    var pk1, pk2, k1s, c2s, rkem, rmac, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c1s, k1s) <$ encaps1 pk1;
    rkem <$ dkkem;
    rmac <$ dkmac1;
    r1 <- (rkem, rmac);
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (r1.`2, k2s.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k0 <- r1.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    A(O).a1((pk1, pk2), cs, if b then k1 else k0);
    b' <@ A(O).a2();
    return b' = b;
  }
}.

(* --- Game 3: the decapsulation oracle rejects every ciphertext of the form
       (c1*, _, _); bad records that a fresh such ciphertext carried a valid
       tag, i.e. a forgery                                                  --- *)
module G3 (A : XK.Adv) = {
  var sk1 : skey1
  var sk2 : skey2
  var c1s : ctxt1
  var cs  : (ctxt1 * ctxt2) * tag
  var r1  : kkem * kmac1
  var bad : bool

  module O = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k2, r;

      if (c = cs) {
        r <- None;
      } else {
        if (c.`1.`1 = c1s) {
          k2 <- decaps2 sk2 c.`1.`2;
          bad <- bad \/ (k2 <> None /\ mvf (r1.`2, (oget k2).`2) c.`1 c.`2);
          r <- None;
        } else {
          r <- xtm_dec (decaps1 sk1 c.`1.`1) (decaps2 sk2 c.`1.`2) c.`1 c.`2;
        }
      }
      return r;
    }
  }

  proc main() : bool = {
    var pk1, pk2, k1s, c2s, k2s, rkem, rmac, t, k0, k1, b, b';

    bad <- false;
    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c1s, k1s) <$ encaps1 pk1;
    rkem <$ dkkem;
    rmac <$ dkmac1;
    r1 <- (rkem, rmac);
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (r1.`2, k2s.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k0 <- r1.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    A(O).a1((pk1, pk2), cs, if b then k1 else k0);
    b' <@ A(O).a2();
    return b' = b;
  }
}.

(* --- Game 4: in Game 3 the challenge key is uniform whatever the bit is,
       and nothing else depends on the bit: the bit may as well be drawn
       after A has produced its guess                                       --- *)
module G4 (A : XK.Adv) = {
  var sk1 : skey1
  var sk2 : skey2
  var c1s : ctxt1
  var cs  : (ctxt1 * ctxt2) * tag
  var rmac : kmac1
  var bad : bool

  module O = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k2, r;

      if (c = cs) {
        r <- None;
      } else {
        if (c.`1.`1 = c1s) {
          k2 <- decaps2 sk2 c.`1.`2;
          bad <- bad \/ (k2 <> None /\ mvf (rmac, (oget k2).`2) c.`1 c.`2);
          r <- None;
        } else {
          r <- xtm_dec (decaps1 sk1 c.`1.`1) (decaps2 sk2 c.`1.`2) c.`1 c.`2;
        }
      }
      return r;
    }
  }

  proc main() : bool = {
    var pk1, pk2, k1s, c2s, k2s, t, k, b, b';

    bad <- false;
    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c1s, k1s) <$ encaps1 pk1;
    rmac <$ dkmac1;
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (rmac, k2s.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k <$ dkkem;
    A(O).a1((pk1, pk2), cs, k);
    b' <@ A(O).a2();
    b <$ {0,1};
    return b' = b;
  }
}.

(* --- B1: the reduction to the IND-CCA security of K1, running A in Game 0
       or Game 1 depending on whether its challenge key is real or random.
       It outputs whether A guessed the bit it drew for A.                  --- *)
module (B1 (A : XK.Adv) : K1.Adv) (O : K1.DecOracle) = {
  var sk2 : skey2
  var c1s : ctxt1
  var cs  : (ctxt1 * ctxt2) * tag
  var k1b : kkem * kmac1
  var b   : bool

  module OS = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k1, r;

      if (c = cs) {
        r <- None;
      } else {
        if (c.`1.`1 = c1s) {
          k1 <- Some k1b;
        } else {
          k1 <@ O.decaps(c.`1.`1);
        }
        r <- xtm_dec k1 (decaps2 sk2 c.`1.`2) c.`1 c.`2;
      }
      return r;
    }
  }

  proc a1(pk1 : pkey1, c1 : ctxt1, k : kkem * kmac1) : unit = {
    var pk2, c2s, k2s, t, k0, k1;

    c1s <- c1;
    k1b <- k;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (k1b.`2, k2s.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k0 <- k1b.`1 +^ k2s.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    A(OS).a1((pk1, pk2), cs, if b then k1 else k0);
  }

  proc a2() : bool = {
    var b';
    b' <@ A(OS).a2();
    return b' = b;
  }
}.

(* --- B3: the reduction to the OT-sEUF security of M. It lets the MAC
       experiment pick the first key, supplies the second one itself (from
       its own K2 encapsulations), and answers ⊥ to all queries (c1*, _, _),
       after having checked them with its verification oracle; the first
       one that verifies is its forgery.                                    --- *)
module (B3 (A : XK.Adv) : M.Adv) (O : M.VfOracle) = {
  var pk1 : pkey1
  var sk1 : skey1
  var pk2 : pkey2
  var sk2 : skey2
  var c1s : ctxt1
  var c2s : ctxt2
  var k2s : kkem * kmac2
  var cs  : (ctxt1 * ctxt2) * tag
  var forgery : ((ctxt1 * ctxt2) * tag * (kmac1 * kmac2)) option
  var qD : int   (* the number of decapsulation queries made by A *)

  module OS = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k2, v, r;

      qD <- qD + 1;
      if (c = cs) {
        r <- None;
      } else {
        if (c.`1.`1 = c1s) {
          k2 <- decaps2 sk2 c.`1.`2;
          if (k2 <> None) {
            v <@ O.verify(c.`1, c.`2, (witness, (oget k2).`2));
            if (v /\ forgery = None) {
              forgery <- Some (c.`1, c.`2, (witness, (oget k2).`2));
            }
          }
          r <- None;
        } else {
          r <- xtm_dec (decaps1 sk1 c.`1.`1) (decaps2 sk2 c.`1.`2) c.`1 c.`2;
        }
      }
      return r;
    }
  }

  proc choose() : (ctxt1 * ctxt2) * bool * (kmac1 * kmac2) = {
    var k1s;

    qD <- 0;
    forgery <- None;
    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c1s, k1s) <$ encaps1 pk1;
    (c2s, k2s) <$ encaps2 pk2;
    return ((c1s, c2s), false, (witness, k2s.`2));
  }

  proc a1(t : tag) : unit = {
    var k;

    cs <- ((c1s, c2s), t);
    k <$ dkkem;
    A(OS).a1((pk1, pk2), cs, k);
  }

  proc a2() : (ctxt1 * ctxt2) * tag * (kmac1 * kmac2) = {
    var b';
    b' <@ A(OS).a2();
    return oget forgery;
  }
}.

(* ------------------------------------------------------------------------ *)
(* The game hops                                                            *)
(* ------------------------------------------------------------------------ *)

(* Game 0 -> Game 1, via B1. With a real challenge key, B1 runs A exactly in
   Game 0 (this uses the correctness of K1: Decaps_1(sk1, c1* ) is the key
   encapsulated by c1* ; with a random one, exactly in Game 1.              *)
lemma G0_B1 (A <: XK.Adv {-XK.Decaps_bot, -K1.Decaps_bot, -B1}) &m :
  (forall pk sk c k, (pk, sk) \in keygen1 => (c, k) \in encaps1 pk => decaps1 sk c = Some k) =>
  Pr[XK.IND_CCA(XtM, A).main() @ &m : res]
  = Pr[K1.IND_CCA_P(K1S, B1(A)).main(false) @ &m : res].
proof.
move=> correct1.
byequiv => //.
proc; inline *.
wp; call (: XK.Decaps_bot.cs{1} = B1.cs{2}
          /\ XK.Decaps_bot.sk{1} = (K1.Decaps_bot.sk{2}, B1.sk2{2})
          /\ B1.c1s{2} = K1.Decaps_bot.cs{2}
          /\ decaps1 K1.Decaps_bot.sk{2} B1.c1s{2} = Some B1.k1b{2}).
call (: XK.Decaps_bot.cs{1} = B1.cs{2}
          /\ XK.Decaps_bot.sk{1} = (K1.Decaps_bot.sk{2}, B1.sk2{2})
          /\ B1.c1s{2} = K1.Decaps_bot.cs{2}
          /\ decaps1 K1.Decaps_bot.sk{2} B1.c1s{2} = Some B1.k1b{2}).
+ proc; inline *.
  if => //; first by auto.
  if{2}; first by auto => /> /#.
  by rcondf{2} 2; auto => /> /#.
swap{2} 16 -14.
wp; rnd; rnd; wp; rnd; rnd; wp; rnd{2}; wp; rnd; wp; rnd; rnd; skip.
move=> &1 &2 /> r1 r1_in r2 r2_in r3 r3_in; split.
+ by rewrite dprod_ll dkkem_ll dkmac1_ll.
move=> _ k11 _ r4 r4_in t _ k _ b _.
by apply: (correct1 r1.`1 r1.`2 r3.`1 r3.`2); smt().
qed.

(* sampling r_kem and r_mac separately is sampling (r_kem, r_mac) from the
   product distribution, i.e. from the key space of K1                      *)
clone DProd.ProdSampling as PS1 with type t1 <- kkem, type t2 <- kmac1.

lemma sample2_sample : equiv [PS1.S.sample2 ~ PS1.S.sample : ={d1, d2} ==> ={res}].
proof. by symmetry; conseq PS1.sample_sample2 => /#. qed.

lemma G1_B1 (A <: XK.Adv {-XK.Decaps_bot, -K1.Decaps_bot, -B1, -G1}) &m :
  Pr[G1(A).main() @ &m : res] = Pr[K1.IND_CCA_P(K1S, B1(A)).main(true) @ &m : res].
proof.
byequiv => //.
proc; inline *.
wp; call (: G1.cs{1} = B1.cs{2} /\ G1.sk1{1} = K1.Decaps_bot.sk{2} /\ G1.sk2{1} = B1.sk2{2}
         /\ G1.c1s{1} = B1.c1s{2} /\ B1.c1s{2} = K1.Decaps_bot.cs{2} /\ G1.r1{1} = B1.k1b{2}).
call (: G1.cs{1} = B1.cs{2} /\ G1.sk1{1} = K1.Decaps_bot.sk{2} /\ G1.sk2{1} = B1.sk2{2}
         /\ G1.c1s{1} = B1.c1s{2} /\ B1.c1s{2} = K1.Decaps_bot.cs{2} /\ G1.r1{1} = B1.k1b{2}).
+ proc; inline *.
  if => //; first by auto.
  if{2}; first by auto => /> /#.
  by rcondf{2} 2; auto => /> /#.
swap{2} 16 -14.
seq 5 7 : (={glob A} /\ pk1{1} = pk{2} /\ G1.sk1{1} = sk{2} /\ pk2{1} = pk2{2} /\ G1.sk2{1} = B1.sk2{2}
           /\ G1.c1s{1} = c{2} /\ (rkem, rmac){1} = k1{2} /\ b{2} = true).
+ outline{1} [4 .. 5] by { (rkem, rmac) <@ PS1.S.sample2(dkkem, dkmac1); }.
  outline{2} 7 by { k1 <@ PS1.S.sample(dkkem, dkmac1); }.
  call sample2_sample.
  by auto => /> r1 _ r2 _ r3 _ r; case: r.
by wp; rnd; rnd; wp; rnd; rnd; auto.
qed.

(* Game 1 -> Game 2: r_kem and r_kem ⊕ k*_kem,2 are identically distributed *)

lemma G1_G2 (A <: XK.Adv {-G1, -G2}) &m :
  Pr[G1(A).main() @ &m : res] = Pr[G2(A).main() @ &m : res].
proof.
byequiv => //.
proc.
call (: G1.cs{1} = G2.cs{2} /\ G1.sk1{1} = G2.sk1{2} /\ G1.sk2{1} = G2.sk2{2} /\ G1.c1s{1} = G2.c1s{2}
        /\ G1.r1{1} = (G2.r1{2}.`1 +^ G2.k2s{2}.`1, G2.r1{2}.`2)).
call (: G1.cs{1} = G2.cs{2} /\ G1.sk1{1} = G2.sk1{2} /\ G1.sk2{1} = G2.sk2{2} /\ G1.c1s{1} = G2.c1s{2}
        /\ G1.r1{1} = (G2.r1{2}.`1 +^ G2.k2s{2}.`1, G2.r1{2}.`2)).
+ by proc; if => //; auto.
swap{1} 7 -3; swap{2} 7 -3.
rnd; rnd; wp; rnd; wp; rnd.
rnd (fun r => r +^ G2.k2s{2}.`1) (fun r => r +^ G2.k2s{2}.`1).
auto => /> r1 _ r2 _ r3 _ r4 _; split; first by move=> r _; rewrite xorKr.
move=> _; split; first by move=> r _; apply dkkem_funi.
by move=> _ r _; rewrite dkkem_fu xorKr.
qed.

(* Game 2 -> Game 3: identical until a forgery is submitted *)
lemma G2_G3_equiv (A <: XK.Adv {-G2, -G3}) :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  equiv [G2(A).main ~ G3(A).main : ={glob A} ==> !G3.bad{2} => ={res}].
proof.
move=> a1_ll a2_ll.
proc.
call (: G3.bad, G2.cs{1} = G3.cs{2} /\ G2.sk1{1} = G3.sk1{2} /\ G2.sk2{1} = G3.sk2{2}
                /\ G2.c1s{1} = G3.c1s{2} /\ G2.r1{1} = G3.r1{2}).
call (: G3.bad, G2.cs{1} = G3.cs{2} /\ G2.sk1{1} = G3.sk1{2} /\ G2.sk2{1} = G3.sk2{2}
                /\ G2.c1s{1} = G3.c1s{2} /\ G2.r1{1} = G3.r1{2}).
+ proc; if => //; first by auto.
  if{2}; first by auto => /> &1 &2; rewrite /xtm_dec /#.
  by auto => /> /#.
+ by move=> &2 _; proc; auto.
+ by move=> &1; proc; auto => /> /#.
auto => />.
smt().
qed.

lemma G2_G3 (A <: XK.Adv {-G2, -G3}) &m :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  `| Pr[G2(A).main() @ &m : res] - Pr[G3(A).main() @ &m : res] |
  <= Pr[G3(A).main() @ &m : G3.bad].
proof.
move=> a1_ll a2_ll.
have E := G2_G3_equiv A a1_ll a2_ll.
have le1 : Pr[G2(A).main() @ &m : res] <= Pr[G3(A).main() @ &m : res] + Pr[G3(A).main() @ &m : G3.bad].
+ have : Pr[G2(A).main() @ &m : res] <= Pr[G3(A).main() @ &m : res \/ G3.bad].
  + by byequiv E => // /#.
  by rewrite Pr[mu_or]; smt(mu_bounded).
have le2 : Pr[G3(A).main() @ &m : res] <= Pr[G2(A).main() @ &m : res] + Pr[G3(A).main() @ &m : G3.bad].
+ have -> : Pr[G3(A).main() @ &m : res]
            = Pr[G3(A).main() @ &m : res /\ !G3.bad] + Pr[G3(A).main() @ &m : res /\ G3.bad].
  + by rewrite Pr[mu_split G3.bad] /#.
  have : Pr[G3(A).main() @ &m : res /\ !G3.bad] <= Pr[G2(A).main() @ &m : res].
  + by byequiv => //; symmetry; conseq E => // /#.
  move=> h1; have h2 : Pr[G3(A).main() @ &m : res /\ G3.bad] <= Pr[G3(A).main() @ &m : G3.bad].
  + by rewrite Pr[mu_sub].
  smt().
smt().
qed.

(* Game 3 -> Game 4 *)
lemma G3_G4_equiv (A <: XK.Adv {-G3, -G4}) :
  equiv [G3(A).main ~ G4(A).main : ={glob A} ==> ={res} /\ G3.bad{1} = G4.bad{2}].
proof.
proc.
swap{1} 13 -12; swap{2} 12 -11.
seq 1 1 : (={b, glob A}); first by rnd.
call (: G3.cs{1} = G4.cs{2} /\ G3.sk1{1} = G4.sk1{2} /\ G3.sk2{1} = G4.sk2{2}
        /\ G3.c1s{1} = G4.c1s{2} /\ G3.r1{1}.`2 = G4.rmac{2} /\ G3.bad{1} = G4.bad{2}).
call (: G3.cs{1} = G4.cs{2} /\ G3.sk1{1} = G4.sk1{2} /\ G3.sk2{1} = G4.sk2{2}
        /\ G3.c1s{1} = G4.c1s{2} /\ G3.r1{1}.`2 = G4.rmac{2} /\ G3.bad{1} = G4.bad{2}).
+ by proc; if => //; [auto | if => //; auto].
case (b{1}).
+ rnd; wp; rnd; rnd; wp; rnd; rnd{1}; rnd; rnd; rnd; auto => />.
  smt(dkkem_ll).
swap{2} 9 -4.
rnd{1}; wp; rnd; rnd; wp; rnd; rnd; rnd; rnd; rnd; auto => />.
smt(dkkem_ll).
qed.

lemma G3_G4_res (A <: XK.Adv {-G3, -G4}) &m :
  Pr[G3(A).main() @ &m : res] = Pr[G4(A).main() @ &m : res].
proof. by byequiv (G3_G4_equiv A). qed.

lemma G3_G4_bad (A <: XK.Adv {-G3, -G4}) &m :
  Pr[G3(A).main() @ &m : G3.bad] = Pr[G4(A).main() @ &m : G4.bad].
proof. by byequiv (G3_G4_equiv A). qed.

(* in Game 4 the bit is perfectly hidden *)
lemma G4_half (A <: XK.Adv {-G4}) &m :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  Pr[G4(A).main() @ &m : res] = 1%r/2%r.
proof.
move=> a1_ll a2_ll.
byphoare => //; proc.
rnd (pred1 b'); conseq (: _ ==> true) => //.
+ by move=> /> b; rewrite dbool1E /pred1 /#.
call (a2_ll (<:G4(A).O)).
call (a1_ll (<:G4(A).O) _); first by proc; auto.
auto => />; smt(keygen1_ll keygen2_ll encaps1_ll encaps2_ll dkkem_ll dkmac1_ll mac_ll).
qed.

(* a forgery in Game 4 is a forgery of B3 against M *)
lemma G4_B3 (A <: XK.Adv {-G4, -B3, -M.OT_sEUF}) &m :
  Pr[G4(A).main() @ &m : G4.bad] <= Pr[M.OT_sEUF(B3(A)).main() @ &m : res].
proof.
byequiv => //.
proc; inline *.
rnd{1}; wp.
call (: G4.cs{1} = B3.cs{2} /\ G4.sk1{1} = B3.sk1{2} /\ G4.sk2{1} = B3.sk2{2}
            /\ G4.c1s{1} = B3.c1s{2} /\ G4.rmac{1} = M.OT_sEUF.k1{2} /\ !M.OT_sEUF.b{2}
            /\ (G4.bad{1} <=> B3.forgery{2} <> None)
            /\ (B3.forgery{2} <> None =>
                  mvf (M.OT_sEUF.k1{2}, (oget B3.forgery{2}).`3.`2) (oget B3.forgery{2}).`1 (oget B3.forgery{2}).`2
                  /\ ((oget B3.forgery{2}).`1, (oget B3.forgery{2}).`2) <> (B3.cs{2}.`1, B3.cs{2}.`2))).
call (: G4.cs{1} = B3.cs{2} /\ G4.sk1{1} = B3.sk1{2} /\ G4.sk2{1} = B3.sk2{2}
            /\ G4.c1s{1} = B3.c1s{2} /\ G4.rmac{1} = M.OT_sEUF.k1{2} /\ !M.OT_sEUF.b{2}
            /\ (G4.bad{1} <=> B3.forgery{2} <> None)
            /\ (B3.forgery{2} <> None =>
                  mvf (M.OT_sEUF.k1{2}, (oget B3.forgery{2}).`3.`2) (oget B3.forgery{2}).`1 (oget B3.forgery{2}).`2
                  /\ ((oget B3.forgery{2}).`1, (oget B3.forgery{2}).`2) <> (B3.cs{2}.`1, B3.cs{2}.`2))).
+ proc; inline *.
  sp 0 1; if => //; first by auto.
  if => //; last by auto.
  sp 1 1; if{2}; last by auto => /> /#.
  sp 0 5; if{2}; by auto => /> /#.
swap{2} 2 6.
rnd; wp; rnd; wp; rnd; rnd; rnd; rnd; rnd; wp; rnd{2}; wp; skip => />.
smt(dkmac2_ll).
qed.

(* B3 makes at most as many verification queries as A makes decapsulation queries *)
lemma B3_queries (A <: XK.Adv {-B3, -M.OT_sEUF}) :
  hoare [M.OT_sEUF(B3(A)).main : true ==> M.OT_sEUF.qV <= B3.qD].
proof.
proc; inline *.
wp; call (: M.OT_sEUF.qV <= B3.qD).
wp; call (: M.OT_sEUF.qV <= B3.qD).
+ by proc; inline *; auto => /> /#.
by auto => /> /#.
qed.

(* ------------------------------------------------------------------------ *)
(* Theorem 1, for K1 the secure KEM                                         *)
(* ------------------------------------------------------------------------ *)

(* B1 is as lossless as A *)
lemma B1_a1_ll (A <: XK.Adv {-B1}) (O <: K1.DecOracle {-B1, -A}) :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  islossless O.decaps => islossless B1(A, O).a1.
proof.
move=> a1_ll O_ll; proc.
call (a1_ll (<:B1(A, O).OS) _).
+ by proc; if; [auto | wp; if; [auto | call O_ll; auto]].
islossless; smt(keygen2_ll encaps2_ll mac_ll dkkem_ll).
qed.

lemma B1_a2_ll (A <: XK.Adv {-B1}) (O <: K1.DecOracle {-B1, -A}) :
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  islossless B1(A, O).a2.
proof. by move=> a2_ll; proc; wp; call (a2_ll (<:B1(A, O).OS)). qed.

lemma K1_B1_ll (A <: XK.Adv {-K1.Decaps_bot, -B1}) b &m :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  Pr[K1.IND_CCA_P(K1S, B1(A)).main(b) @ &m : true] = 1%r.
proof.
move=> a1_ll a2_ll.
apply (K1.IND_CCA_P_ll K1S (B1(A)) b &m).
+ by proc; auto; smt(keygen1_ll).
+ by proc; auto; smt(encaps1_ll).
+ by proc; auto.
+ by rewrite dprod_ll dkkem_ll dkmac1_ll.
+ by move=> O O_ll; apply (B1_a1_ll A O a1_ll O_ll).
by move=> O; apply (B1_a2_ll A O a2_ll).
qed.

(* Adv^{ind-cca}_{XtM}(A) <= 2 Adv^{ind-cca}_{K1}(B1) + Adv^{OT-sEUF}_{M}(B3),
   for a correct K1 and a terminating A                                     *)
lemma Theorem1_K1 (A <: XK.Adv {-XK.Decaps_bot, -K1.Decaps_bot, -B1, -B3, -G1, -G2, -G3, -G4, -M.OT_sEUF}) &m :
  (forall pk sk c k, (pk, sk) \in keygen1 => (c, k) \in encaps1 pk => decaps1 sk c = Some k) =>
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  `| Pr[XK.IND_CCA(XtM, A).main() @ &m : res] - 1%r/2%r |
  <= 2%r * `| Pr[K1.IND_CCA(K1S, B1(A)).main() @ &m : res] - 1%r/2%r |
     + Pr[M.OT_sEUF(B3(A)).main() @ &m : res].
proof.
move=> correct1 a1_ll a2_ll.
have hsplit := K1.IND_CCA_split K1S (B1(A)) &m (K1_B1_ll A false &m a1_ll a2_ll).
have h0 := G0_B1 A &m correct1.
have h1 := G1_B1 A &m.
have h2 := G1_G2 A &m.
have h3 := G2_G3 A &m a1_ll a2_ll.
have h4 := G3_G4_res A &m.
have h5 := G3_G4_bad A &m.
have h6 := G4_half A &m a1_ll a2_ll.
have h7 := G4_B3 A &m.
smt().
qed.

end Case1.

(* ======================================================================== *)
(* Theorem 1, the case where K2 is the secure KEM ("the proof holds          *)
(* analogously for K2"): the mirror image of Case1                          *)
(* ======================================================================== *)
theory Case2.

(* --- Game 1: the K2 key of the challenge is replaced by a uniformly random
       r2 = (r_kem, r_mac), consistently in the challenge and in the
       decapsulation of every ciphertext with second component c2*         --- *)
module G1 (A : XK.Adv) = {
  var sk1 : skey1
  var sk2 : skey2
  var c2s : ctxt2
  var cs  : (ctxt1 * ctxt2) * tag
  var r2  : kkem * kmac2

  module O = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k2, r;

      if (c = cs) {
        r <- None;
      } else {
        k2 <- if c.`1.`2 = c2s then Some r2 else decaps2 sk2 c.`1.`2;
        r <- xtm_dec (decaps1 sk1 c.`1.`1) k2 c.`1 c.`2;
      }
      return r;
    }
  }

  proc main() : bool = {
    var pk1, pk2, k2s, c1s, k1s, rkem, rmac, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    rkem <$ dkkem;
    rmac <$ dkmac2;
    r2 <- (rkem, rmac);
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, r2.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k0 <- k1s.`1 +^ r2.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    A(O).a1((pk1, pk2), cs, if b then k1 else k0);
    b' <@ A(O).a2();
    return b' = b;
  }
}.

(* --- Game 2: r_kem is replaced by r_kem ⊕ k*_kem,1 everywhere --- *)
module G2 (A : XK.Adv) = {
  var sk1 : skey1
  var sk2 : skey2
  var c2s : ctxt2
  var cs  : (ctxt1 * ctxt2) * tag
  var r2  : kkem * kmac2
  var k1s : kkem * kmac1

  module O = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k2, r;

      if (c = cs) {
        r <- None;
      } else {
        k2 <- if c.`1.`2 = c2s then Some (r2.`1 +^ k1s.`1, r2.`2)
              else decaps2 sk2 c.`1.`2;
        r <- xtm_dec (decaps1 sk1 c.`1.`1) k2 c.`1 c.`2;
      }
      return r;
    }
  }

  proc main() : bool = {
    var pk1, pk2, k2s, c1s, rkem, rmac, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    rkem <$ dkkem;
    rmac <$ dkmac2;
    r2 <- (rkem, rmac);
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, r2.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k0 <- r2.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    A(O).a1((pk1, pk2), cs, if b then k1 else k0);
    b' <@ A(O).a2();
    return b' = b;
  }
}.

(* --- Game 3: the decapsulation oracle rejects every ciphertext of the form
       (_, c2*, _); bad records a forgery                                   --- *)
module G3 (A : XK.Adv) = {
  var sk1 : skey1
  var sk2 : skey2
  var c2s : ctxt2
  var cs  : (ctxt1 * ctxt2) * tag
  var r2  : kkem * kmac2
  var bad : bool

  module O = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k1, r;

      if (c = cs) {
        r <- None;
      } else {
        if (c.`1.`2 = c2s) {
          k1 <- decaps1 sk1 c.`1.`1;
          bad <- bad \/ (k1 <> None /\ mvf ((oget k1).`2, r2.`2) c.`1 c.`2);
          r <- None;
        } else {
          r <- xtm_dec (decaps1 sk1 c.`1.`1) (decaps2 sk2 c.`1.`2) c.`1 c.`2;
        }
      }
      return r;
    }
  }

  proc main() : bool = {
    var pk1, pk2, k2s, c1s, k1s, rkem, rmac, t, k0, k1, b, b';

    bad <- false;
    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    rkem <$ dkkem;
    rmac <$ dkmac2;
    r2 <- (rkem, rmac);
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, r2.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k0 <- r2.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    A(O).a1((pk1, pk2), cs, if b then k1 else k0);
    b' <@ A(O).a2();
    return b' = b;
  }
}.

(* --- Game 4: the bit is drawn after A has produced its guess --- *)
module G4 (A : XK.Adv) = {
  var sk1 : skey1
  var sk2 : skey2
  var c2s : ctxt2
  var cs  : (ctxt1 * ctxt2) * tag
  var rmac : kmac2
  var bad : bool

  module O = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k1, r;

      if (c = cs) {
        r <- None;
      } else {
        if (c.`1.`2 = c2s) {
          k1 <- decaps1 sk1 c.`1.`1;
          bad <- bad \/ (k1 <> None /\ mvf ((oget k1).`2, rmac) c.`1 c.`2);
          r <- None;
        } else {
          r <- xtm_dec (decaps1 sk1 c.`1.`1) (decaps2 sk2 c.`1.`2) c.`1 c.`2;
        }
      }
      return r;
    }
  }

  proc main() : bool = {
    var pk1, pk2, k2s, c1s, k1s, t, k, b, b';

    bad <- false;
    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    rmac <$ dkmac2;
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, rmac) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k <$ dkkem;
    A(O).a1((pk1, pk2), cs, k);
    b' <@ A(O).a2();
    b <$ {0,1};
    return b' = b;
  }
}.

(* --- B2: the reduction to the IND-CCA security of K2 --- *)
module (B2 (A : XK.Adv) : K2.Adv) (O : K2.DecOracle) = {
  var sk1 : skey1
  var c2s : ctxt2
  var cs  : (ctxt1 * ctxt2) * tag
  var k2b : kkem * kmac2
  var b   : bool

  module OS = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k2, r;

      if (c = cs) {
        r <- None;
      } else {
        if (c.`1.`2 = c2s) {
          k2 <- Some k2b;
        } else {
          k2 <@ O.decaps(c.`1.`2);
        }
        r <- xtm_dec (decaps1 sk1 c.`1.`1) k2 c.`1 c.`2;
      }
      return r;
    }
  }

  proc a1(pk2 : pkey2, c2 : ctxt2, k : kkem * kmac2) : unit = {
    var pk1, c1s, k1s, t, k0, k1;

    c2s <- c2;
    k2b <- k;
    (pk1, sk1) <$ keygen1;
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, k2b.`2) (c1s, c2s);
    cs <- ((c1s, c2s), t);
    k0 <- k1s.`1 +^ k2b.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    A(OS).a1((pk1, pk2), cs, if b then k1 else k0);
  }

  proc a2() : bool = {
    var b';
    b' <@ A(OS).a2();
    return b' = b;
  }
}.

(* --- B3: the reduction to the OT-sEUF security of M, now supplying the
       first MAC key itself and letting the experiment pick the second    --- *)
module (B3 (A : XK.Adv) : M.Adv) (O : M.VfOracle) = {
  var pk1 : pkey1
  var sk1 : skey1
  var pk2 : pkey2
  var sk2 : skey2
  var c1s : ctxt1
  var c2s : ctxt2
  var k1s : kkem * kmac1
  var cs  : (ctxt1 * ctxt2) * tag
  var forgery : ((ctxt1 * ctxt2) * tag * (kmac1 * kmac2)) option
  var qD : int   (* the number of decapsulation queries made by A *)

  module OS = {
    proc decaps(c : (ctxt1 * ctxt2) * tag) : kkem option = {
      var k1, v, r;

      qD <- qD + 1;
      if (c = cs) {
        r <- None;
      } else {
        if (c.`1.`2 = c2s) {
          k1 <- decaps1 sk1 c.`1.`1;
          if (k1 <> None) {
            v <@ O.verify(c.`1, c.`2, ((oget k1).`2, witness));
            if (v /\ forgery = None) {
              forgery <- Some (c.`1, c.`2, ((oget k1).`2, witness));
            }
          }
          r <- None;
        } else {
          r <- xtm_dec (decaps1 sk1 c.`1.`1) (decaps2 sk2 c.`1.`2) c.`1 c.`2;
        }
      }
      return r;
    }
  }

  proc choose() : (ctxt1 * ctxt2) * bool * (kmac1 * kmac2) = {
    var k2s;

    qD <- 0;
    forgery <- None;
    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    (c1s, k1s) <$ encaps1 pk1;
    return ((c1s, c2s), true, (k1s.`2, witness));
  }

  proc a1(t : tag) : unit = {
    var k;

    cs <- ((c1s, c2s), t);
    k <$ dkkem;
    A(OS).a1((pk1, pk2), cs, k);
  }

  proc a2() : (ctxt1 * ctxt2) * tag * (kmac1 * kmac2) = {
    var b';
    b' <@ A(OS).a2();
    return oget forgery;
  }
}.

(* ------------------------------------------------------------------------ *)
(* The game hops, mirrored                                                  *)
(* ------------------------------------------------------------------------ *)
lemma G0_B2 (A <: XK.Adv {-XK.Decaps_bot, -K2.Decaps_bot, -B2}) &m :
  (forall pk sk c k, (pk, sk) \in keygen2 => (c, k) \in encaps2 pk => decaps2 sk c = Some k) =>
  Pr[XK.IND_CCA(XtM, A).main() @ &m : res]
  = Pr[K2.IND_CCA_P(K2S, B2(A)).main(false) @ &m : res].
proof.
move=> correct2.
byequiv => //.
proc; inline *.
wp; call (: XK.Decaps_bot.cs{1} = B2.cs{2}
          /\ XK.Decaps_bot.sk{1} = (B2.sk1{2}, K2.Decaps_bot.sk{2})
          /\ B2.c2s{2} = K2.Decaps_bot.cs{2}
          /\ decaps2 K2.Decaps_bot.sk{2} B2.c2s{2} = Some B2.k2b{2}).
call (: XK.Decaps_bot.cs{1} = B2.cs{2}
          /\ XK.Decaps_bot.sk{1} = (B2.sk1{2}, K2.Decaps_bot.sk{2})
          /\ B2.c2s{2} = K2.Decaps_bot.cs{2}
          /\ decaps2 K2.Decaps_bot.sk{2} B2.c2s{2} = Some B2.k2b{2}).
+ proc; inline *.
  if => //; first by auto.
  if{2}; first by auto => /> /#.
  by rcondf{2} 2; auto => /> /#.
swap{2} 16 -15; swap{1} 5 1.
wp; rnd; rnd; wp; rnd; rnd; wp; rnd{2}; wp; rnd; wp; rnd; rnd; skip.
move=> &1 &2 /> r1 r1_in r2 r2_in r3 r3_in; split.
+ by rewrite dprod_ll dkkem_ll dkmac2_ll.
move=> _ k11 _ r4 r4_in t _ k _ b _.
by apply: (correct2 r2.`1 r2.`2 r3.`1 r3.`2); smt().
qed.

clone DProd.ProdSampling as PS2 with type t1 <- kkem, type t2 <- kmac2.

lemma sample2_sample : equiv [PS2.S.sample2 ~ PS2.S.sample : ={d1, d2} ==> ={res}].
proof. by symmetry; conseq PS2.sample_sample2 => /#. qed.

lemma G1_B2 (A <: XK.Adv {-XK.Decaps_bot, -K2.Decaps_bot, -B2, -G1}) &m :
  Pr[G1(A).main() @ &m : res] = Pr[K2.IND_CCA_P(K2S, B2(A)).main(true) @ &m : res].
proof.
byequiv => //.
proc; inline *.
wp; call (: G1.cs{1} = B2.cs{2} /\ G1.sk2{1} = K2.Decaps_bot.sk{2} /\ G1.sk1{1} = B2.sk1{2}
         /\ G1.c2s{1} = B2.c2s{2} /\ B2.c2s{2} = K2.Decaps_bot.cs{2} /\ G1.r2{1} = B2.k2b{2}).
call (: G1.cs{1} = B2.cs{2} /\ G1.sk2{1} = K2.Decaps_bot.sk{2} /\ G1.sk1{1} = B2.sk1{2}
         /\ G1.c2s{1} = B2.c2s{2} /\ B2.c2s{2} = K2.Decaps_bot.cs{2} /\ G1.r2{1} = B2.k2b{2}).
+ proc; inline *.
  if => //; first by auto.
  if{2}; first by auto => /> /#.
  by rcondf{2} 2; auto => /> /#.
swap{2} 16 -15.
seq 5 7 : (={glob A} /\ pk2{1} = pk{2} /\ G1.sk2{1} = sk{2} /\ pk1{1} = pk1{2} /\ G1.sk1{1} = B2.sk1{2}
           /\ G1.c2s{1} = c{2} /\ (rkem, rmac){1} = k1{2} /\ b{2} = true).
+ outline{1} [4 .. 5] by { (rkem, rmac) <@ PS2.S.sample2(dkkem, dkmac2); }.
  outline{2} 7 by { k1 <@ PS2.S.sample(dkkem, dkmac2); }.
  call sample2_sample.
  by auto => /> r1 _ r2 _ r3 _ r; case: r.
by wp; rnd; rnd; wp; rnd; rnd; auto.
qed.

lemma G1_G2 (A <: XK.Adv {-G1, -G2}) &m :
  Pr[G1(A).main() @ &m : res] = Pr[G2(A).main() @ &m : res].
proof.
byequiv => //.
proc.
call (: G1.cs{1} = G2.cs{2} /\ G1.sk1{1} = G2.sk1{2} /\ G1.sk2{1} = G2.sk2{2} /\ G1.c2s{1} = G2.c2s{2}
        /\ G1.r2{1} = (G2.r2{2}.`1 +^ G2.k1s{2}.`1, G2.r2{2}.`2)).
call (: G1.cs{1} = G2.cs{2} /\ G1.sk1{1} = G2.sk1{2} /\ G1.sk2{1} = G2.sk2{2} /\ G1.c2s{1} = G2.c2s{2}
        /\ G1.r2{1} = (G2.r2{2}.`1 +^ G2.k1s{2}.`1, G2.r2{2}.`2)).
+ by proc; if => //; auto.
swap{1} 7 -3; swap{2} 7 -3.
rnd; rnd; wp; rnd; wp; rnd.
rnd (fun r => r +^ G2.k1s{2}.`1) (fun r => r +^ G2.k1s{2}.`1).
auto => /> r1 _ r2 _ r3 _ r4 _; split; first by move=> r _; rewrite xorKr.
move=> _; split; first by move=> r _; apply dkkem_funi.
by move=> _ r _; rewrite dkkem_fu xorKr /= => *; rewrite xorC.
qed.

lemma G2_G3_equiv (A <: XK.Adv {-G2, -G3}) :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  equiv [G2(A).main ~ G3(A).main : ={glob A} ==> !G3.bad{2} => ={res}].
proof.
move=> a1_ll a2_ll.
proc.
call (: G3.bad, G2.cs{1} = G3.cs{2} /\ G2.sk1{1} = G3.sk1{2} /\ G2.sk2{1} = G3.sk2{2}
                /\ G2.c2s{1} = G3.c2s{2} /\ G2.r2{1} = G3.r2{2}).
call (: G3.bad, G2.cs{1} = G3.cs{2} /\ G2.sk1{1} = G3.sk1{2} /\ G2.sk2{1} = G3.sk2{2}
                /\ G2.c2s{1} = G3.c2s{2} /\ G2.r2{1} = G3.r2{2}).
+ proc; if => //; first by auto.
  if{2}; first by auto => /> &1 &2; rewrite /xtm_dec /#.
  by auto => /> /#.
+ by move=> &2 _; proc; auto.
+ by move=> &1; proc; auto => /> /#.
auto => />.
smt().
qed.

lemma G2_G3 (A <: XK.Adv {-G2, -G3}) &m :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  `| Pr[G2(A).main() @ &m : res] - Pr[G3(A).main() @ &m : res] |
  <= Pr[G3(A).main() @ &m : G3.bad].
proof.
move=> a1_ll a2_ll.
have E := G2_G3_equiv A a1_ll a2_ll.
have le1 : Pr[G2(A).main() @ &m : res] <= Pr[G3(A).main() @ &m : res] + Pr[G3(A).main() @ &m : G3.bad].
+ have : Pr[G2(A).main() @ &m : res] <= Pr[G3(A).main() @ &m : res \/ G3.bad].
  + by byequiv E => // /#.
  by rewrite Pr[mu_or]; smt(mu_bounded).
have le2 : Pr[G3(A).main() @ &m : res] <= Pr[G2(A).main() @ &m : res] + Pr[G3(A).main() @ &m : G3.bad].
+ have -> : Pr[G3(A).main() @ &m : res]
            = Pr[G3(A).main() @ &m : res /\ !G3.bad] + Pr[G3(A).main() @ &m : res /\ G3.bad].
  + by rewrite Pr[mu_split G3.bad] /#.
  have : Pr[G3(A).main() @ &m : res /\ !G3.bad] <= Pr[G2(A).main() @ &m : res].
  + by byequiv => //; symmetry; conseq E => // /#.
  move=> h1; have h2 : Pr[G3(A).main() @ &m : res /\ G3.bad] <= Pr[G3(A).main() @ &m : G3.bad].
  + by rewrite Pr[mu_sub].
  smt().
smt().
qed.

lemma G3_G4_equiv (A <: XK.Adv {-G3, -G4}) :
  equiv [G3(A).main ~ G4(A).main : ={glob A} ==> ={res} /\ G3.bad{1} = G4.bad{2}].
proof.
proc.
swap{1} 13 -12; swap{2} 12 -11.
seq 1 1 : (={b, glob A}); first by rnd.
call (: G3.cs{1} = G4.cs{2} /\ G3.sk1{1} = G4.sk1{2} /\ G3.sk2{1} = G4.sk2{2}
        /\ G3.c2s{1} = G4.c2s{2} /\ G3.r2{1}.`2 = G4.rmac{2} /\ G3.bad{1} = G4.bad{2}).
call (: G3.cs{1} = G4.cs{2} /\ G3.sk1{1} = G4.sk1{2} /\ G3.sk2{1} = G4.sk2{2}
        /\ G3.c2s{1} = G4.c2s{2} /\ G3.r2{1}.`2 = G4.rmac{2} /\ G3.bad{1} = G4.bad{2}).
+ by proc; if => //; [auto | if => //; auto].
case (b{1}).
+ rnd; wp; rnd; rnd; wp; rnd; rnd{1}; rnd; rnd; rnd; auto => />.
  smt(dkkem_ll).
swap{2} 9 -4.
rnd{1}; wp; rnd; rnd; wp; rnd; rnd; rnd; rnd; rnd; auto => />.
smt(dkkem_ll).
qed.

lemma G3_G4_res (A <: XK.Adv {-G3, -G4}) &m :
  Pr[G3(A).main() @ &m : res] = Pr[G4(A).main() @ &m : res].
proof. by byequiv (G3_G4_equiv A). qed.

lemma G3_G4_bad (A <: XK.Adv {-G3, -G4}) &m :
  Pr[G3(A).main() @ &m : G3.bad] = Pr[G4(A).main() @ &m : G4.bad].
proof. by byequiv (G3_G4_equiv A). qed.

lemma G4_half (A <: XK.Adv {-G4}) &m :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  Pr[G4(A).main() @ &m : res] = 1%r/2%r.
proof.
move=> a1_ll a2_ll.
byphoare => //; proc.
rnd (pred1 b'); conseq (: _ ==> true) => //.
+ by move=> /> b; rewrite dbool1E /pred1 /#.
call (a2_ll (<:G4(A).O)).
call (a1_ll (<:G4(A).O) _); first by proc; auto.
auto => />; smt(keygen1_ll keygen2_ll encaps1_ll encaps2_ll dkkem_ll dkmac2_ll mac_ll).
qed.

lemma G4_B3 (A <: XK.Adv {-G4, -B3, -M.OT_sEUF}) &m :
  Pr[G4(A).main() @ &m : G4.bad] <= Pr[M.OT_sEUF(B3(A)).main() @ &m : res].
proof.
byequiv => //.
proc; inline *.
rnd{1}; wp.
call (: G4.cs{1} = B3.cs{2} /\ G4.sk1{1} = B3.sk1{2} /\ G4.sk2{1} = B3.sk2{2}
            /\ G4.c2s{1} = B3.c2s{2} /\ G4.rmac{1} = M.OT_sEUF.k2{2} /\ M.OT_sEUF.b{2}
            /\ (G4.bad{1} <=> B3.forgery{2} <> None)
            /\ (B3.forgery{2} <> None =>
                  mvf ((oget B3.forgery{2}).`3.`1, M.OT_sEUF.k2{2}) (oget B3.forgery{2}).`1 (oget B3.forgery{2}).`2
                  /\ ((oget B3.forgery{2}).`1, (oget B3.forgery{2}).`2) <> (B3.cs{2}.`1, B3.cs{2}.`2))).
call (: G4.cs{1} = B3.cs{2} /\ G4.sk1{1} = B3.sk1{2} /\ G4.sk2{1} = B3.sk2{2}
            /\ G4.c2s{1} = B3.c2s{2} /\ G4.rmac{1} = M.OT_sEUF.k2{2} /\ M.OT_sEUF.b{2}
            /\ (G4.bad{1} <=> B3.forgery{2} <> None)
            /\ (B3.forgery{2} <> None =>
                  mvf ((oget B3.forgery{2}).`3.`1, M.OT_sEUF.k2{2}) (oget B3.forgery{2}).`1 (oget B3.forgery{2}).`2
                  /\ ((oget B3.forgery{2}).`1, (oget B3.forgery{2}).`2) <> (B3.cs{2}.`1, B3.cs{2}.`2))).
+ proc; inline *.
  sp 0 1; if => //; first by auto.
  if => //; last by auto.
  sp 1 1; if{2}; last by auto => /> /#.
  sp 0 5; if{2}; by auto => /> /#.
swap{2} 3 5.
rnd; wp; rnd; wp; rnd; rnd; rnd; rnd; rnd; wp; rnd{2}; wp; skip => />.
smt(dkmac1_ll).
qed.

lemma B3_queries (A <: XK.Adv {-B3, -M.OT_sEUF}) :
  hoare [M.OT_sEUF(B3(A)).main : true ==> M.OT_sEUF.qV <= B3.qD].
proof.
proc; inline *.
wp; call (: M.OT_sEUF.qV <= B3.qD).
wp; call (: M.OT_sEUF.qV <= B3.qD).
+ by proc; inline *; auto => /> /#.
by auto => /> /#.
qed.

(* ------------------------------------------------------------------------ *)
(* Theorem 1, for K2 the secure KEM                                         *)
(* ------------------------------------------------------------------------ *)
lemma B2_a1_ll (A <: XK.Adv {-B2}) (O <: K2.DecOracle {-B2, -A}) :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  islossless O.decaps => islossless B2(A, O).a1.
proof.
move=> a1_ll O_ll; proc.
call (a1_ll (<:B2(A, O).OS) _).
+ by proc; if; [auto | wp; if; [auto | call O_ll; auto]].
islossless; smt(keygen1_ll encaps1_ll mac_ll dkkem_ll).
qed.

lemma B2_a2_ll (A <: XK.Adv {-B2}) (O <: K2.DecOracle {-B2, -A}) :
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  islossless B2(A, O).a2.
proof. by move=> a2_ll; proc; wp; call (a2_ll (<:B2(A, O).OS)). qed.

lemma K2_B2_ll (A <: XK.Adv {-K2.Decaps_bot, -B2}) b &m :
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  Pr[K2.IND_CCA_P(K2S, B2(A)).main(b) @ &m : true] = 1%r.
proof.
move=> a1_ll a2_ll.
apply (K2.IND_CCA_P_ll K2S (B2(A)) b &m).
+ by proc; auto; smt(keygen2_ll).
+ by proc; auto; smt(encaps2_ll).
+ by proc; auto.
+ by rewrite dprod_ll dkkem_ll dkmac2_ll.
+ by move=> O O_ll; apply (B2_a1_ll A O a1_ll O_ll).
by move=> O; apply (B2_a2_ll A O a2_ll).
qed.

(* Adv^{ind-cca}_{XtM}(A) <= 2 Adv^{ind-cca}_{K2}(B2) + Adv^{OT-sEUF}_{M}(B3),
   for a correct K2 and a terminating A                                     *)
lemma Theorem1_K2 (A <: XK.Adv {-XK.Decaps_bot, -K2.Decaps_bot, -B2, -B3, -G1, -G2, -G3, -G4, -M.OT_sEUF}) &m :
  (forall pk sk c k, (pk, sk) \in keygen2 => (c, k) \in encaps2 pk => decaps2 sk c = Some k) =>
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  `| Pr[XK.IND_CCA(XtM, A).main() @ &m : res] - 1%r/2%r |
  <= 2%r * `| Pr[K2.IND_CCA(K2S, B2(A)).main() @ &m : res] - 1%r/2%r |
     + Pr[M.OT_sEUF(B3(A)).main() @ &m : res].
proof.
move=> correct2 a1_ll a2_ll.
have hsplit := K2.IND_CCA_split K2S (B2(A)) &m (K2_B2_ll A false &m a1_ll a2_ll).
have h0 := G0_B2 A &m correct2.
have h1 := G1_B2 A &m.
have h2 := G1_G2 A &m.
have h3 := G2_G3 A &m a1_ll a2_ll.
have h4 := G3_G4_res A &m.
have h5 := G3_G4_bad A &m.
have h6 := G4_half A &m a1_ll a2_ll.
have h7 := G4_B3 A &m.
smt().
qed.

end Case2.

(* ======================================================================== *)
(* Theorem 1 (XOR-then-MAC is robust), as stated in the paper: the bound    *)
(* with the minimum over the two input KEMs. Since the MAC adversary        *)
(* differs between the two cases (it must supply the MAC key half derived   *)
(* from the insecure KEM), the MAC term is the larger of the two.           *)
(* ======================================================================== *)
lemma Theorem1 (A <: XK.Adv {-XK.Decaps_bot, -K1.Decaps_bot, -K2.Decaps_bot, -M.OT_sEUF,
                             -Case1.B1, -Case1.B3, -Case1.G1, -Case1.G2, -Case1.G3, -Case1.G4,
                             -Case2.B2, -Case2.B3, -Case2.G1, -Case2.G2, -Case2.G3, -Case2.G4}) &m :
  (forall pk sk c k, (pk, sk) \in keygen1 => (c, k) \in encaps1 pk => decaps1 sk c = Some k) =>
  (forall pk sk c k, (pk, sk) \in keygen2 => (c, k) \in encaps2 pk => decaps2 sk c = Some k) =>
  (forall (O <: XK.DecOracle {-A}), islossless O.decaps => islossless A(O).a1) =>
  (forall (O <: XK.DecOracle {-A}), islossless A(O).a2) =>
  `| Pr[XK.IND_CCA(XtM, A).main() @ &m : res] - 1%r/2%r |
  <= 2%r * StdOrder.RealOrder.minr `| Pr[K1.IND_CCA(K1S, Case1.B1(A)).main() @ &m : res] - 1%r/2%r |
                `| Pr[K2.IND_CCA(K2S, Case2.B2(A)).main() @ &m : res] - 1%r/2%r |
     + StdOrder.RealOrder.maxr Pr[M.OT_sEUF(Case1.B3(A)).main() @ &m : res]
            Pr[M.OT_sEUF(Case2.B3(A)).main() @ &m : res].
proof.
move=> correct1 correct2 a1_ll a2_ll.
have h1 := Case1.Theorem1_K1 A &m correct1 a1_ll a2_ll.
have h2 := Case2.Theorem1_K2 A &m correct2 a1_ll a2_ll.
smt().
qed.

(* ======================================================================== *)
(* Theorem 1, the ind-cpa case ("the ind-cpa case follows easily"): the      *)
(* MAC plays no role, so the bound has no MAC term and no correctness       *)
(* assumption is needed                                                     *)
(* ======================================================================== *)
theory CPA1.

module G1 (A : XK.AdvCPA) = {
  proc main() : bool = {
    var pk1, sk1, pk2, sk2, c1s, k1s, rkem, rmac, c2s, k2s, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c1s, k1s) <$ encaps1 pk1;
    rkem <$ dkkem;
    rmac <$ dkmac1;
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (rmac, k2s.`2) (c1s, c2s);
    k0 <- rkem +^ k2s.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    b' <@ A.distinguish((pk1, pk2), ((c1s, c2s), t), if b then k1 else k0);
    return b' = b;
  }
}.

module G2 (A : XK.AdvCPA) = {
  proc main() : bool = {
    var pk1, sk1, pk2, sk2, c1s, k1s, rkem, rmac, c2s, k2s, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c1s, k1s) <$ encaps1 pk1;
    rkem <$ dkkem;
    rmac <$ dkmac1;
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (rmac, k2s.`2) (c1s, c2s);
    k0 <- rkem;
    k1 <$ dkkem;
    b <$ {0,1};
    b' <@ A.distinguish((pk1, pk2), ((c1s, c2s), t), if b then k1 else k0);
    return b' = b;
  }
}.

module G3 (A : XK.AdvCPA) = {
  proc main() : bool = {
    var pk1, sk1, pk2, sk2, c1s, k1s, rmac, c2s, k2s, t, k, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c1s, k1s) <$ encaps1 pk1;
    rmac <$ dkmac1;
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (rmac, k2s.`2) (c1s, c2s);
    k <$ dkkem;
    b' <@ A.distinguish((pk1, pk2), ((c1s, c2s), t), k);
    b <$ {0,1};
    return b' = b;
  }
}.

module B1 (A : XK.AdvCPA) : K1.AdvCPA = {
  proc distinguish(pk1 : pkey1, c1 : ctxt1, k : kkem * kmac1) : bool = {
    var pk2, sk2, c2s, k2s, t, k0, k1, b, b';

    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    t <$ mac (k.`2, k2s.`2) (c1, c2s);
    k0 <- k.`1 +^ k2s.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    b' <@ A.distinguish((pk1, pk2), ((c1, c2s), t), if b then k1 else k0);
    return b' = b;
  }
}.

lemma G0_B1 (A <: XK.AdvCPA) &m :
  Pr[XK.IND_CPA(XtM, A).main() @ &m : res]
  = Pr[K1.IND_CPA_P(K1S, B1(A)).main(false) @ &m : res].
proof.
byequiv => //.
proc; inline *.
swap{2} 10 -8.
wp; call (: true); rnd; rnd; wp; rnd; rnd; wp; rnd{2}; wp; rnd; wp; rnd; rnd; auto => />.
smt(dprod_ll dkkem_ll dkmac1_ll).
qed.

clone DProd.ProdSampling as PS1 with type t1 <- kkem, type t2 <- kmac1.

lemma sample2_sample : equiv [PS1.S.sample2 ~ PS1.S.sample : ={d1, d2} ==> ={res}].
proof. by symmetry; conseq PS1.sample_sample2 => /#. qed.

lemma G1_B1 (A <: XK.AdvCPA) &m :
  Pr[G1(A).main() @ &m : res] = Pr[K1.IND_CPA_P(K1S, B1(A)).main(true) @ &m : res].
proof.
byequiv => //.
proc; inline *.
swap{2} 10 -8.
seq 5 7 : (={glob A} /\ pk1{1} = pk{2} /\ pk2{1} = pk2{2} /\ c1s{1} = c{2}
           /\ (rkem, rmac){1} = k1{2} /\ b{2} = true).
+ outline{1} [4 .. 5] by { (rkem, rmac) <@ PS1.S.sample2(dkkem, dkmac1); }.
  outline{2} 7 by { k1 <@ PS1.S.sample(dkkem, dkmac1); }.
  call sample2_sample.
  by auto => /> r1 _ r2 _ r3 _ r; case: r.
by wp; call (: true); wp; rnd; rnd; wp; rnd; rnd; auto.
qed.

lemma G1_G2 (A <: XK.AdvCPA) &m :
  Pr[G1(A).main() @ &m : res] = Pr[G2(A).main() @ &m : res].
proof.
byequiv => //.
proc.
swap{1} 6 -2; swap{2} 6 -2.
wp; call (: true); wp; rnd; rnd; wp; rnd; rnd.
rnd (fun r => r +^ k2s{2}.`1) (fun r => r +^ k2s{2}.`1).
auto => /> r1 _ r2 _ r3 _ r4 _; split; first by move=> r _; rewrite xorKr.
move=> _; split; first by move=> r _; apply dkkem_funi.
by move=> _ r _; rewrite dkkem_fu xorKr.
qed.

lemma G2_G3 (A <: XK.AdvCPA) &m :
  Pr[G2(A).main() @ &m : res] = Pr[G3(A).main() @ &m : res].
proof.
byequiv => //.
proc.
swap{1} 10 -9; swap{2} 9 -8.
seq 1 1 : (={b, glob A}); first by rnd.
case (b{1}).
+ wp; call (: true); rnd; wp; rnd; rnd; rnd; rnd{1}; rnd; rnd; rnd; auto => />.
  smt(dkkem_ll).
swap{2} 7 -3.
wp; call (: true); rnd{1}; wp; rnd; rnd; rnd; rnd; rnd; rnd; rnd; auto => />.
smt(dkkem_ll).
qed.

lemma G3_half (A <: XK.AdvCPA) &m :
  islossless A.distinguish => Pr[G3(A).main() @ &m : res] = 1%r/2%r.
proof.
move=> a_ll.
byphoare => //; proc.
rnd (pred1 b'); conseq (: _ ==> true) => //.
+ by move=> /> b; rewrite dbool1E /pred1 /#.
call a_ll.
auto => />; smt(keygen1_ll keygen2_ll encaps1_ll encaps2_ll dkkem_ll dkmac1_ll mac_ll).
qed.

lemma B1_ll (A <: XK.AdvCPA) :
  islossless A.distinguish => islossless B1(A).distinguish.
proof.
move=> a_ll; proc; call a_ll.
islossless; smt(keygen2_ll encaps2_ll mac_ll dkkem_ll).
qed.

(* Adv^{ind-cpa}_{XtM}(A) <= 2 Adv^{ind-cpa}_{K1}(B1) *)
lemma Theorem1_K1_cpa (A <: XK.AdvCPA) &m :
  islossless A.distinguish =>
  `| Pr[XK.IND_CPA(XtM, A).main() @ &m : res] - 1%r/2%r |
  <= 2%r * `| Pr[K1.IND_CPA(K1S, B1(A)).main() @ &m : res] - 1%r/2%r |.
proof.
move=> a_ll.
have ll : Pr[K1.IND_CPA_P(K1S, B1(A)).main(false) @ &m : true] = 1%r.
+ apply (K1.IND_CPA_P_ll K1S (B1(A)) false &m).
  + by proc; auto; smt(keygen1_ll).
  + by proc; auto; smt(encaps1_ll).
  + by rewrite dprod_ll dkkem_ll dkmac1_ll.
  by apply (B1_ll A a_ll).
have hsplit := K1.IND_CPA_split K1S (B1(A)) &m ll.
have h0 := G0_B1 A &m.
have h1 := G1_B1 A &m.
have h2 := G1_G2 A &m.
have h3 := G2_G3 A &m.
have h4 := G3_half A &m a_ll.
smt().
qed.

end CPA1.

theory CPA2.

module G1 (A : XK.AdvCPA) = {
  proc main() : bool = {
    var pk1, sk1, pk2, sk2, c2s, k2s, rkem, rmac, c1s, k1s, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    rkem <$ dkkem;
    rmac <$ dkmac2;
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, rmac) (c1s, c2s);
    k0 <- k1s.`1 +^ rkem;
    k1 <$ dkkem;
    b <$ {0,1};
    b' <@ A.distinguish((pk1, pk2), ((c1s, c2s), t), if b then k1 else k0);
    return b' = b;
  }
}.

module G2 (A : XK.AdvCPA) = {
  proc main() : bool = {
    var pk1, sk1, pk2, sk2, c2s, k2s, rkem, rmac, c1s, k1s, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    rkem <$ dkkem;
    rmac <$ dkmac2;
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, rmac) (c1s, c2s);
    k0 <- rkem;
    k1 <$ dkkem;
    b <$ {0,1};
    b' <@ A.distinguish((pk1, pk2), ((c1s, c2s), t), if b then k1 else k0);
    return b' = b;
  }
}.

module G3 (A : XK.AdvCPA) = {
  proc main() : bool = {
    var pk1, sk1, pk2, sk2, c2s, k2s, rmac, c1s, k1s, t, k, b, b';

    (pk1, sk1) <$ keygen1;
    (pk2, sk2) <$ keygen2;
    (c2s, k2s) <$ encaps2 pk2;
    rmac <$ dkmac2;
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, rmac) (c1s, c2s);
    k <$ dkkem;
    b' <@ A.distinguish((pk1, pk2), ((c1s, c2s), t), k);
    b <$ {0,1};
    return b' = b;
  }
}.

module B2 (A : XK.AdvCPA) : K2.AdvCPA = {
  proc distinguish(pk2 : pkey2, c2 : ctxt2, k : kkem * kmac2) : bool = {
    var pk1, sk1, c1s, k1s, t, k0, k1, b, b';

    (pk1, sk1) <$ keygen1;
    (c1s, k1s) <$ encaps1 pk1;
    t <$ mac (k1s.`2, k.`2) (c1s, c2);
    k0 <- k1s.`1 +^ k.`1;
    k1 <$ dkkem;
    b <$ {0,1};
    b' <@ A.distinguish((pk1, pk2), ((c1s, c2), t), if b then k1 else k0);
    return b' = b;
  }
}.

lemma G0_B2 (A <: XK.AdvCPA) &m :
  Pr[XK.IND_CPA(XtM, A).main() @ &m : res]
  = Pr[K2.IND_CPA_P(K2S, B2(A)).main(false) @ &m : res].
proof.
byequiv => //.
proc; inline *.
swap{2} 10 -9; swap{1} 5 1.
wp; call (: true); wp; rnd; rnd; wp; rnd; rnd; wp; rnd{2}; wp; rnd; wp; rnd; rnd; auto => />.
smt(dprod_ll dkkem_ll dkmac2_ll).
qed.

clone DProd.ProdSampling as PS2 with type t1 <- kkem, type t2 <- kmac2.

lemma sample2_sample : equiv [PS2.S.sample2 ~ PS2.S.sample : ={d1, d2} ==> ={res}].
proof. by symmetry; conseq PS2.sample_sample2 => /#. qed.

lemma G1_B2 (A <: XK.AdvCPA) &m :
  Pr[G1(A).main() @ &m : res] = Pr[K2.IND_CPA_P(K2S, B2(A)).main(true) @ &m : res].
proof.
byequiv => //.
proc; inline *.
swap{2} 10 -9.
seq 5 7 : (={glob A} /\ pk2{1} = pk{2} /\ pk1{1} = pk1{2} /\ c2s{1} = c{2}
           /\ (rkem, rmac){1} = k1{2} /\ b{2} = true).
+ outline{1} [4 .. 5] by { (rkem, rmac) <@ PS2.S.sample2(dkkem, dkmac2); }.
  outline{2} 7 by { k1 <@ PS2.S.sample(dkkem, dkmac2); }.
  call sample2_sample.
  by auto => /> r1 _ r2 _ r3 _ r; case: r.
by wp; call (: true); wp; rnd; rnd; wp; rnd; rnd; auto.
qed.

lemma G1_G2 (A <: XK.AdvCPA) &m :
  Pr[G1(A).main() @ &m : res] = Pr[G2(A).main() @ &m : res].
proof.
byequiv => //.
proc.
swap{1} 6 -2; swap{2} 6 -2.
wp; call (: true); wp; rnd; rnd; wp; rnd; rnd.
rnd (fun r => r +^ k1s{2}.`1) (fun r => r +^ k1s{2}.`1).
auto => /> r1 _ r2 _ r3 _ r4 _; split; first by move=> r _; rewrite xorKr.
move=> _; split; first by move=> r _; apply dkkem_funi.
by move=> _ r _; rewrite dkkem_fu xorKr /= => *; rewrite xorC.
qed.

lemma G2_G3 (A <: XK.AdvCPA) &m :
  Pr[G2(A).main() @ &m : res] = Pr[G3(A).main() @ &m : res].
proof.
byequiv => //.
proc.
swap{1} 10 -9; swap{2} 9 -8.
seq 1 1 : (={b, glob A}); first by rnd.
case (b{1}).
+ wp; call (: true); rnd; wp; rnd; rnd; rnd; rnd{1}; rnd; rnd; rnd; auto => />.
  smt(dkkem_ll).
swap{2} 7 -3.
wp; call (: true); rnd{1}; wp; rnd; rnd; rnd; rnd; rnd; rnd; rnd; auto => />.
smt(dkkem_ll).
qed.

lemma G3_half (A <: XK.AdvCPA) &m :
  islossless A.distinguish => Pr[G3(A).main() @ &m : res] = 1%r/2%r.
proof.
move=> a_ll.
byphoare => //; proc.
rnd (pred1 b'); conseq (: _ ==> true) => //.
+ by move=> /> b; rewrite dbool1E /pred1 /#.
call a_ll.
auto => />; smt(keygen1_ll keygen2_ll encaps1_ll encaps2_ll dkkem_ll dkmac2_ll mac_ll).
qed.

lemma B2_ll (A <: XK.AdvCPA) :
  islossless A.distinguish => islossless B2(A).distinguish.
proof.
move=> a_ll; proc; call a_ll.
islossless; smt(keygen1_ll encaps1_ll mac_ll dkkem_ll).
qed.

(* Adv^{ind-cpa}_{XtM}(A) <= 2 Adv^{ind-cpa}_{K2}(B2) *)
lemma Theorem1_K2_cpa (A <: XK.AdvCPA) &m :
  islossless A.distinguish =>
  `| Pr[XK.IND_CPA(XtM, A).main() @ &m : res] - 1%r/2%r |
  <= 2%r * `| Pr[K2.IND_CPA(K2S, B2(A)).main() @ &m : res] - 1%r/2%r |.
proof.
move=> a_ll.
have ll : Pr[K2.IND_CPA_P(K2S, B2(A)).main(false) @ &m : true] = 1%r.
+ apply (K2.IND_CPA_P_ll K2S (B2(A)) false &m).
  + by proc; auto; smt(keygen2_ll).
  + by proc; auto; smt(encaps2_ll).
  + by rewrite dprod_ll dkkem_ll dkmac2_ll.
  by apply (B2_ll A a_ll).
have hsplit := K2.IND_CPA_split K2S (B2(A)) &m ll.
have h0 := G0_B2 A &m.
have h1 := G1_B2 A &m.
have h2 := G1_G2 A &m.
have h3 := G2_G3 A &m.
have h4 := G3_half A &m a_ll.
smt().
qed.

end CPA2.

(* Theorem 1, ind-cpa: Adv^{ind-cpa}_{XtM}(A) <= 2 min{Adv_{K1}(B1), Adv_{K2}(B2)} *)
lemma Theorem1_cpa (A <: XK.AdvCPA) &m :
  islossless A.distinguish =>
  `| Pr[XK.IND_CPA(XtM, A).main() @ &m : res] - 1%r/2%r |
  <= 2%r * StdOrder.RealOrder.minr
             `| Pr[K1.IND_CPA(K1S, CPA1.B1(A)).main() @ &m : res] - 1%r/2%r |
             `| Pr[K2.IND_CPA(K2S, CPA2.B2(A)).main() @ &m : res] - 1%r/2%r |.
proof.
move=> a_ll.
have h1 := CPA1.Theorem1_K1_cpa A &m a_ll.
have h2 := CPA2.Theorem1_K2_cpa A &m a_ll.
smt().
qed.
