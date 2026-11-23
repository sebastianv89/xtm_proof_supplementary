(* ==================================================================== *)
(*  IND-CCA security of the XOR-then-MAC KEM combiner.                  *)
(*                                                                      *)
(*  Formalisation of Theorem 1 of paper/main.tex, following the code    *)
(*  outline of the BSc thesis (thesis/main.tex, appendix B).  The final *)
(*  statements are xtm_lemma1, xtm_lemma2 and xtm_theorem1, at the end. *)
(*                                                                      *)
(*  Two caveats, both documented in easycrypt/README.md:                 *)
(*   - what is proved is Theorem 1 with a factor two on every term.      *)
(*     Equation (eq:hop4) of the paper, which says that game G3 equals  *)
(*     the ideal IND-CCA game, is false, so the hops have to be run      *)
(*     in both worlds and joined at G3 (lemma otp), which costs that     *)
(*     factor and a second reduction adversary per assumption.           *)
(*   - the schemes are modelled by the data that defines them (a key     *)
(*     pair distribution, an encapsulation distribution, a deterministic *)
(*     decapsulation function, a MAC function), as the paper's own       *)
(*     definitions of correctness and of a canonical MAC require.        *)
(* ==================================================================== *)
require import AllCore List Distr.
require KeyEncapsulationMechanisms.
require MAC.

(* -------------------------------------------------------------------- *)
(*                              Types                                    *)
(* -------------------------------------------------------------------- *)
type KEM1pk_t.
type KEM1sk_t.
type KEM1ctxt_t.
type KEM2pk_t.
type KEM2sk_t.
type KEM2ctxt_t.

(* km is shared with MAC.verify, ks is the part that is XORed *)
type KEMkeys_t.
type KEMkeym_t.
type KEMkey_t = KEMkeys_t * KEMkeym_t.

type MACtag_t.
type MACmsg_t = KEM1ctxt_t * KEM2ctxt_t.
type MACkey_t = KEMkeym_t.

(* XtM types *)
type CKEMpk_t = KEM1pk_t * KEM2pk_t.
type CKEMsk_t = KEM1sk_t * KEM2sk_t.
type CKEMctxt_t = KEM1ctxt_t * KEM2ctxt_t * MACtag_t * MACtag_t.
type CKEMkey_t = KEMkeys_t.

(* -------------------------------------------------------------------- *)
(*                    Distributions and the XOR                          *)
(* -------------------------------------------------------------------- *)
(* The KEM key space is a fixed-size bitstring, split in two halves. *)
op [lossless full uniform] dKEMkeys : KEMkeys_t distr.
op [lossless full uniform] dKEMkeym : KEMkeym_t distr.
op dKEMkey : KEMkey_t distr = dKEMkeys `*` dKEMkeym.

lemma dKEMkey_ll : is_lossless dKEMkey.
proof. by rewrite /dKEMkey dprod_ll dKEMkeys_ll dKEMkeym_ll. qed.

(* the minimum of two reals, for the statement of Theorem 1 *)
op rmin (x y : real) : real = if x <= y then x else y.

lemma dKEMkeys_mu1 (x y : KEMkeys_t) : mu1 dKEMkeys x = mu1 dKEMkeys y.
proof. by apply dKEMkeys_uni; apply dKEMkeys_fu. qed.

(* The scheme uses an XOR; we axiomatise the properties we need. *)
op (+) : KEMkeys_t -> KEMkeys_t -> KEMkeys_t.

axiom addpA (x y z : KEMkeys_t) : x + y + z = x + (y + z).
axiom addpC (x y : KEMkeys_t) : x + y = y + x.
axiom addKp (x y : KEMkeys_t) : x + x + y = y.

lemma addpK (x y : KEMkeys_t) : x + y + y = x.
proof. by rewrite addpA (addpC x (y+y)) addKp. qed.

(* -------------------------------------------------------------------- *)
(*                     The primitives, as operators                      *)
(*                                                                      *)
(*  A KEM is given by the distribution of its key pairs, the (public-    *)
(*  key indexed) distribution of its encapsulations, and its (necessar-  *)
(*  ily deterministic, cf. the footnote on KEM correctness in the paper) *)
(*  decapsulation function.  A canonical MAC is given by its tagging     *)
(*  function; keys are uniform and verification recomputes the tag.      *)
(* -------------------------------------------------------------------- *)
op [lossless] dKEM1kg : (KEM1pk_t * KEM1sk_t) distr.
op dKEM1enc : KEM1pk_t -> (KEMkey_t * KEM1ctxt_t) distr.
axiom dKEM1enc_ll pk : is_lossless (dKEM1enc pk).
op KEM1dec : KEM1sk_t -> KEM1ctxt_t -> KEMkey_t option.

op [lossless] dKEM2kg : (KEM2pk_t * KEM2sk_t) distr.
op dKEM2enc : KEM2pk_t -> (KEMkey_t * KEM2ctxt_t) distr.
axiom dKEM2enc_ll pk : is_lossless (dKEM2enc pk).
op KEM2dec : KEM2sk_t -> KEM2ctxt_t -> KEMkey_t option.

op macop : MACkey_t -> MACmsg_t -> MACtag_t.

(* -------------------------------------------------------------------- *)
(*                        Imported theories                              *)
(* -------------------------------------------------------------------- *)
clone KeyEncapsulationMechanisms as KEM1 with
  type key_t  <- KEMkey_t,
  type pk_t   <- KEM1pk_t,
  type sk_t   <- KEM1sk_t,
  type ctxt_t <- KEM1ctxt_t.

clone KeyEncapsulationMechanisms as KEM2 with
  type key_t  <- KEMkey_t,
  type pk_t   <- KEM2pk_t,
  type sk_t   <- KEM2sk_t,
  type ctxt_t <- KEM2ctxt_t.

clone KeyEncapsulationMechanisms as CKEM with
  type pk_t   <- CKEMpk_t,
  type sk_t   <- CKEMsk_t,
  type key_t  <- CKEMkey_t,
  type ctxt_t <- CKEMctxt_t.

(* The challenge key of the IND-CCA game is uniform on the relevant
   key space. *)
clone KEM1.IND as KEM1IND with
  op dkeym <- (fun (_ : KEM1pk_t) => dKEMkey)
  proof *.

clone KEM2.IND as KEM2IND with
  op dkeym <- (fun (_ : KEM2pk_t) => dKEMkey)
  proof *.

clone CKEM.IND as CKEMIND with
  op dkeym <- (fun (_ : CKEMpk_t) => dKEMkeys)
  proof *.

clone include MAC with
  type message <- MACmsg_t,
  type key     <- MACkey_t,
  type tag     <- MACtag_t
  rename "Scheme" as "MACScheme".

(* -------------------------------------------------------------------- *)
(*                   The schemes as EasyCrypt modules                    *)
(* -------------------------------------------------------------------- *)
module K1 : KEM1.Scheme = {
  proc keygen() : KEM1pk_t * KEM1sk_t = {
    var pksk;
    pksk <$ dKEM1kg;
    return pksk;
  }
  proc encaps(pk : KEM1pk_t) : KEMkey_t * KEM1ctxt_t = {
    var kc;
    kc <$ dKEM1enc pk;
    return kc;
  }
  proc decaps(sk : KEM1sk_t, c : KEM1ctxt_t) : KEMkey_t option = {
    return KEM1dec sk c;
  }
}.

module K2 : KEM2.Scheme = {
  proc keygen() : KEM2pk_t * KEM2sk_t = {
    var pksk;
    pksk <$ dKEM2kg;
    return pksk;
  }
  proc encaps(pk : KEM2pk_t) : KEMkey_t * KEM2ctxt_t = {
    var kc;
    kc <$ dKEM2enc pk;
    return kc;
  }
  proc decaps(sk : KEM2sk_t, c : KEM2ctxt_t) : KEMkey_t option = {
    return KEM2dec sk c;
  }
}.

(* A canonical MAC: deterministic tagging, uniform keys, verification by
   recomputation. *)
module MACS : MACScheme = {
  proc init() : unit = { }
  proc keygen() : MACkey_t = {
    var k;
    k <$ dKEMkeym;
    return k;
  }
  proc mac(k : MACkey_t, m : MACmsg_t) : MACtag_t = {
    return macop k m;
  }
  proc verify(k : MACkey_t, m : MACmsg_t, t : MACtag_t) : bool = {
    return macop k m = t;
  }
}.

(* -------------------------------------------------------------------- *)
(*           OT-SUF-CMA-M security experiment for the MAC                *)
(* -------------------------------------------------------------------- *)
module type Oracles_MACi (S : MACScheme) = {
  proc init(k_init : MACkey_t, mstar_init : MACmsg_t, tstar_init : MACtag_t) : unit
  proc verify(m : MACmsg_t, t : MACtag_t) : bool
}.

module type Oracles_OT_SUF_CMA_M = {
  proc verify(m : MACmsg_t, t : MACtag_t) : bool
}.

module type Adv_OT_SUF_CMA_M (O : Oracles_OT_SUF_CMA_M) = {
  proc request() : MACmsg_t
  proc forge(tstar : MACtag_t) : unit
}.

module (O_MAC : Oracles_MACi) (S : MACScheme) = {
  var f : bool
  var k : MACkey_t
  var mstar : MACmsg_t
  var tstar : MACtag_t
  var initialized : bool

  proc init(k_init : MACkey_t, mstar_init : MACmsg_t, tstar_init : MACtag_t) : unit = {
    f <- false;
    k <- k_init;
    mstar <- mstar_init;
    tstar <- tstar_init;
    initialized <- true;
  }

  proc verify(m : MACmsg_t, t : MACtag_t) : bool = {
    var v : bool;
    if (initialized) {
      v <@ S.verify(k, m, t);
      if (v /\ (m, t) <> (mstar, tstar)) f <- true;
    }
    else { v <- false; }
    return v;
  }
}.

module Exp_OT_SUF_CMA_M (S : MACScheme) (A : Adv_OT_SUF_CMA_M) = {
  module O = O_MAC(S)
  proc run() : bool = {
    var k : MACkey_t;
    var mstar : MACmsg_t;
    var tstar : MACtag_t;

    k <@ S.keygen();
    mstar <@ A(O).request();
    tstar <@ S.mac(k, mstar);
    O.init(k, mstar, tstar);
    A(O).forge(tstar);

    return O.f;
  }
}.

(* -------------------------------------------------------------------- *)
(*            Listing 3: the XOR-then-MAC combiner                       *)
(* -------------------------------------------------------------------- *)
module XtMScheme (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
  : CKEM.Scheme = {
  proc keygen() : CKEMpk_t * CKEMsk_t = {
    var pk1 : KEM1pk_t; var pk2 : KEM2pk_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;

    (pk1, sk1) <@ KEM1.keygen();
    (pk2, sk2) <@ KEM2.keygen();
    return ((pk1, pk2), (sk1, sk2));
  }

  proc encaps(pk : CKEMpk_t) : CKEMkey_t * CKEMctxt_t = {
    var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
    var km1, km2 : KEMkeym_t;
    var ks1, ks2 : KEMkeys_t;
    var t1, t2 : MACtag_t;
    var k1, k2 : KEMkey_t;

    (k1, c1) <@ KEM1.encaps(pk.`1);
    (k2, c2) <@ KEM2.encaps(pk.`2);
    (ks1, km1) <- k1;
    (ks2, km2) <- k2;

    t1 <@ MAC.mac(km1, (c1, c2));
    t2 <@ MAC.mac(km2, (c1, c2));
    return (ks1 + ks2, (c1, c2, t1, t2));
  }

  proc decaps(sk : CKEMsk_t, c : CKEMctxt_t) : CKEMkey_t option = {
    var k : CKEMkey_t option <- None;
    var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
    var t1, t2 : MACtag_t;
    var km1', km2' : KEMkeym_t;
    var ks1', ks2' : KEMkeys_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var k1', k2' : KEMkey_t option;
    var verify1, verify2 : bool;

    (c1, c2, t1, t2) <- c;
    (sk1, sk2) <- sk;

    k1' <@ KEM1.decaps(sk1, c1);
    k2' <@ KEM2.decaps(sk2, c2);

    if (k1' <> None /\ k2' <> None) {
      (ks1', km1') <- oget k1';
      (ks2', km2') <- oget k2';

      verify1 <@ MAC.verify(km1', (c1, c2), t1);
      verify2 <@ MAC.verify(km2', (c1, c2), t2);
      if (verify1 /\ verify2) k <- Some (ks1' + ks2');
    }
    return k;
  }
}.

(* -------------------------------------------------------------------- *)
(*                     Games and oracles                                 *)
(* -------------------------------------------------------------------- *)
(* Ghost state: records whether the challenge ciphertexts decapsulate to
   the encapsulated keys.  It is written once, before the adversary is
   run, and read by nobody: it only serves as the "bad" event of the
   first game hop. *)
module GhostBad = {
  var bad1 : bool
  var bad2 : bool
}.

(* Ghost state for the third hop: records that the adversary submitted a
   forgery for the first tag.  Shared by the oracles of G2 and G3 so that
   the two games can be compared up to this event. *)
module GhostM = {
  var badm : bool
}.

module type Oracles_CCA2iNEW = {
  proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
            k1_init : KEMkey_t, k2_init : KEMkey_t) : unit
  proc decaps(c : CKEMctxt_t) : CKEMkey_t option
}.

(* ---- G0: the XtM decapsulation oracle, inlined ---- *)
module Oracle_0 (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
  : Oracles_CCA2iNEW = {
  var sk : CKEMsk_t
  var cstar : CKEMctxt_t
  var k1, k2 : KEMkey_t
  var qs : (CKEMctxt_t * CKEMkey_t option) list

  proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
            k1_init : KEMkey_t, k2_init : KEMkey_t) : unit = {
    sk <- sk_init;
    cstar <- cstar_init;
    k1 <- k1_init;
    k2 <- k2_init;
    qs <- [];
  }

  proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
    var k : CKEMkey_t option;
    var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
    var t1, t2 : MACtag_t;
    var km1', km2' : KEMkeym_t;
    var ks1', ks2' : KEMkeys_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var k1', k2' : KEMkey_t option;
    var verify1, verify2 : bool;

    k <- None;
    if (c <> cstar) {
      (c1, c2, t1, t2) <- c;
      (sk1, sk2) <- sk;

      k1' <@ KEM1.decaps(sk1, c1);
      k2' <@ KEM2.decaps(sk2, c2);
      if (k1' <> None /\ k2' <> None) {
        (ks1', km1') <- oget k1';
        (ks2', km2') <- oget k2';

        verify1 <@ MAC.verify(km1', (c1, c2), t1);
        verify2 <@ MAC.verify(km2', (c1, c2), t2);
        if (verify1 /\ verify2) k <- Some (ks1' + ks2');
      }
    }
    qs <- rcons qs (c, k);
    return k;
  }
}.

(* ---- G1, first half: use the encapsulated key for c1 = c1* ---- *)
module Oracle_1h1 (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
  : Oracles_CCA2iNEW = {
  var sk : CKEMsk_t
  var cstar : CKEMctxt_t
  var k1, k2 : KEMkey_t
  var qs : (CKEMctxt_t * CKEMkey_t option) list

  proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
            k1_init : KEMkey_t, k2_init : KEMkey_t) : unit = {
    sk <- sk_init;
    cstar <- cstar_init;
    k1 <- k1_init;
    k2 <- k2_init;
    qs <- [];
  }

  proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
    var k : CKEMkey_t option;
    var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
    var t1, t2 : MACtag_t;
    var km1', km2' : KEMkeym_t;
    var ks1', ks2' : KEMkeys_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var k1', k2' : KEMkey_t option;
    var verify1, verify2 : bool;

    k <- None;
    if (c <> cstar) {
      (c1, c2, t1, t2) <- c;
      (sk1, sk2) <- sk;

      k1' <@ KEM1.decaps(sk1, c1);
      (* START OF CHANGE *)
      if (c1 = cstar.`1) { k1' <- Some k1; }
      (* END OF CHANGE *)
      k2' <@ KEM2.decaps(sk2, c2);
      if (k1' <> None /\ k2' <> None) {
        (ks1', km1') <- oget k1';
        (ks2', km2') <- oget k2';

        verify1 <@ MAC.verify(km1', (c1, c2), t1);
        verify2 <@ MAC.verify(km2', (c1, c2), t2);
        if (verify1 /\ verify2) k <- Some (ks1' + ks2');
      }
    }
    qs <- rcons qs (c, k);
    return k;
  }
}.

(* ---- G1 (= G2): the same for c2 = c2*.
       The variable badm is ghost state for the third hop: it records
       that the adversary submitted a forgery for the first tag. ---- *)
module Oracle_1 (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
  : Oracles_CCA2iNEW = {
  var sk : CKEMsk_t
  var cstar : CKEMctxt_t
  var k1, k2 : KEMkey_t
  var qs : (CKEMctxt_t * CKEMkey_t option) list

  proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
            k1_init : KEMkey_t, k2_init : KEMkey_t) : unit = {
    sk <- sk_init;
    cstar <- cstar_init;
    k1 <- k1_init;
    k2 <- k2_init;
    qs <- [];
    GhostM.badm <- false;
  }

  proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
    var k : CKEMkey_t option;
    var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
    var t1, t2 : MACtag_t;
    var km1', km2' : KEMkeym_t;
    var ks1', ks2' : KEMkeys_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var k1', k2' : KEMkey_t option;
    var verify1, verify2, vb : bool;

    k <- None;
    if (c <> cstar) {
      (c1, c2, t1, t2) <- c;
      (sk1, sk2) <- sk;

      (* ghost: is this query a forgery for the first tag? *)
      vb <@ MAC.verify(k1.`2, (c1, c2), t1);
      if (c1 = cstar.`1 /\ vb /\ (c2 <> cstar.`2 \/ t1 <> cstar.`3)) {
        GhostM.badm <- true;
      }

      k1' <@ KEM1.decaps(sk1, c1);
      if (c1 = cstar.`1) { k1' <- Some k1; }
      k2' <@ KEM2.decaps(sk2, c2);
      (* START OF CHANGE *)
      if (c2 = cstar.`2) { k2' <- Some k2; }
      (* END OF CHANGE *)
      if (k1' <> None /\ k2' <> None) {
        (ks1', km1') <- oget k1';
        (ks2', km2') <- oget k2';

        if (c1 = cstar.`1) { verify1 <- vb; }
        else { verify1 <@ MAC.verify(km1', (c1, c2), t1); }
        verify2 <@ MAC.verify(km2', (c1, c2), t2);
        if (verify1 /\ verify2) k <- Some (ks1' + ks2');
      }
    }
    qs <- rcons qs (c, k);
    return k;
  }
}.

(* ---- G3: always reject queries that reuse the first ciphertext ---- *)
module Oracle_3 (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
  : Oracles_CCA2iNEW = {
  var sk : CKEMsk_t
  var cstar : CKEMctxt_t
  var k1, k2 : KEMkey_t
  var qs : (CKEMctxt_t * CKEMkey_t option) list

  proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
            k1_init : KEMkey_t, k2_init : KEMkey_t) : unit = {
    sk <- sk_init;
    cstar <- cstar_init;
    k1 <- k1_init;
    k2 <- k2_init;
    qs <- [];
    GhostM.badm <- false;
  }

  proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
    var k : CKEMkey_t option;
    var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
    var t1, t2 : MACtag_t;
    var km1', km2' : KEMkeym_t;
    var ks1', ks2' : KEMkeys_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var k1', k2' : KEMkey_t option;
    var verify1, verify2, vb : bool;

    k <- None;
    if (c <> cstar) {
      (c1, c2, t1, t2) <- c;
      (sk1, sk2) <- sk;

      vb <@ MAC.verify(k1.`2, (c1, c2), t1);
      if (c1 = cstar.`1 /\ vb /\ (c2 <> cstar.`2 \/ t1 <> cstar.`3)) {
        GhostM.badm <- true;
      }

      (* START OF CHANGE *)
      if (c1 <> cstar.`1) {
      (* END OF CHANGE *)
        k1' <@ KEM1.decaps(sk1, c1);
        k2' <@ KEM2.decaps(sk2, c2);
        if (c2 = cstar.`2) { k2' <- Some k2; }
        if (k1' <> None /\ k2' <> None) {
          (ks1', km1') <- oget k1';
          (ks2', km2') <- oget k2';

          verify1 <@ MAC.verify(km1', (c1, c2), t1);
          verify2 <@ MAC.verify(km2', (c1, c2), t2);
          if (verify1 /\ verify2) k <- Some (ks1' + ks2');
        }
      }
    }
    qs <- rcons qs (c, k);
    return k;
  }
}.

(* ---- The games.  The bit b selects the challenge key, exactly as in
       CKEMIND.IND_CCA_P: b = false is the real key, b = true a fresh
       uniform one. ---- *)
module Game_0 (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
              (O : Oracles_CCA2iNEW) (A : CKEMIND.Adv_INDCCA) = {
  proc main(b : bool) : bool = {
    var pk : CKEMpk_t;
    var sk : CKEMsk_t;
    var b' : bool;
    var kstar, kunif : CKEMkey_t;
    var cstar : CKEMctxt_t;
    var pk1 : KEM1pk_t; var pk2 : KEM2pk_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var c1star : KEM1ctxt_t; var c2star : KEM2ctxt_t;
    var km1, km2 : KEMkeym_t;
    var ks1, ks2 : KEMkeys_t;
    var t1star, t2star : MACtag_t;
    var k1, k2 : KEMkey_t;
    var k1d, k2d : KEMkey_t option;

    (pk1, sk1) <@ KEM1.keygen();
    (k1, c1star) <@ KEM1.encaps(pk1);
    k1d <@ KEM1.decaps(sk1, c1star);
    GhostBad.bad1 <- (k1d <> Some k1);          (* ghost *)

    (pk2, sk2) <@ KEM2.keygen();
    (k2, c2star) <@ KEM2.encaps(pk2);
    k2d <@ KEM2.decaps(sk2, c2star);
    GhostBad.bad2 <- (k2d <> Some k2);          (* ghost *)

    pk <- (pk1, pk2);
    sk <- (sk1, sk2);
    (ks1, km1) <- k1;
    (ks2, km2) <- k2;

    t1star <@ MAC.mac(km1, (c1star, c2star));
    t2star <@ MAC.mac(km2, (c1star, c2star));

    cstar <- (c1star, c2star, t1star, t2star);
    kunif <$ dKEMkeys;
    kstar <- if b then kunif else ks1 + ks2;

    O.init(sk, cstar, k1, k2);
    b' <@ A(O).distinguish(pk, kstar, cstar);

    return b';
  }
}.

module Game_1 = Game_0.

module Game_2 (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
              (O : Oracles_CCA2iNEW) (A : CKEMIND.Adv_INDCCA) = {
  proc main(b : bool) : bool = {
    var pk : CKEMpk_t;
    var sk : CKEMsk_t;
    var b' : bool;
    var kstar, kunif : CKEMkey_t;
    var cstar : CKEMctxt_t;
    var pk1 : KEM1pk_t; var pk2 : KEM2pk_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var c1star : KEM1ctxt_t; var c2star : KEM2ctxt_t;
    var km1, km2 : KEMkeym_t;
    var ks1, ks2 : KEMkeys_t;
    var t1star, t2star : MACtag_t;
    var k1, k2 : KEMkey_t;
    var k1d, k2d : KEMkey_t option;

    (pk1, sk1) <@ KEM1.keygen();
    (k1, c1star) <@ KEM1.encaps(pk1);
    k1d <@ KEM1.decaps(sk1, c1star);
    GhostBad.bad1 <- (k1d <> Some k1);          (* ghost *)

    (* CHANGE TO GAME: the encapsulated key of KEM1 is replaced by a
       uniformly random one *)
    ks1 <$ dKEMkeys;
    km1 <$ dKEMkeym;
    k1 <- (ks1, km1);
    (* END OF CHANGE TO GAME *)

    (pk2, sk2) <@ KEM2.keygen();
    (k2, c2star) <@ KEM2.encaps(pk2);
    k2d <@ KEM2.decaps(sk2, c2star);
    GhostBad.bad2 <- (k2d <> Some k2);          (* ghost *)

    pk <- (pk1, pk2);
    sk <- (sk1, sk2);
    (ks2, km2) <- k2;

    t1star <@ MAC.mac(km1, (c1star, c2star));
    t2star <@ MAC.mac(km2, (c1star, c2star));

    cstar <- (c1star, c2star, t1star, t2star);
    kunif <$ dKEMkeys;
    kstar <- if b then kunif else ks1 + ks2;

    O.init(sk, cstar, k1, k2);
    b' <@ A(O).distinguish(pk, kstar, cstar);

    return b';
  }
}.

module Game_3 = Game_2.

(* -------------------------------------------------------------------- *)
(*          The same games, with the roles of the two KEMs swapped       *)
(*                                                                      *)
(*  Only the oracles of G2/G3 and the body of G2 change: the ghost flag  *)
(*  now watches for a forgery of the *second* tag, and G3 rejects every  *)
(*  query that reuses the second challenge ciphertext.                   *)
(* -------------------------------------------------------------------- *)
module Oracle_1x (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
  : Oracles_CCA2iNEW = {
  var sk : CKEMsk_t
  var cstar : CKEMctxt_t
  var k1, k2 : KEMkey_t
  var qs : (CKEMctxt_t * CKEMkey_t option) list

  proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
            k1_init : KEMkey_t, k2_init : KEMkey_t) : unit = {
    sk <- sk_init;
    cstar <- cstar_init;
    k1 <- k1_init;
    k2 <- k2_init;
    qs <- [];
    GhostM.badm <- false;
  }

  proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
    var k : CKEMkey_t option;
    var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
    var t1, t2 : MACtag_t;
    var km1', km2' : KEMkeym_t;
    var ks1', ks2' : KEMkeys_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var k1', k2' : KEMkey_t option;
    var verify1, verify2, vb : bool;

    k <- None;
    if (c <> cstar) {
      (c1, c2, t1, t2) <- c;
      (sk1, sk2) <- sk;

      (* ghost: is this query a forgery for the second tag? *)
      vb <@ MAC.verify(k2.`2, (c1, c2), t2);
      if (c2 = cstar.`2 /\ vb /\ (c1 <> cstar.`1 \/ t2 <> cstar.`4)) {
        GhostM.badm <- true;
      }

      k1' <@ KEM1.decaps(sk1, c1);
      if (c1 = cstar.`1) { k1' <- Some k1; }
      k2' <@ KEM2.decaps(sk2, c2);
      if (c2 = cstar.`2) { k2' <- Some k2; }
      if (k1' <> None /\ k2' <> None) {
        (ks1', km1') <- oget k1';
        (ks2', km2') <- oget k2';

        verify1 <@ MAC.verify(km1', (c1, c2), t1);
        if (c2 = cstar.`2) { verify2 <- vb; }
        else { verify2 <@ MAC.verify(km2', (c1, c2), t2); }
        if (verify1 /\ verify2) k <- Some (ks1' + ks2');
      }
    }
    qs <- rcons qs (c, k);
    return k;
  }
}.

module Oracle_3x (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
  : Oracles_CCA2iNEW = {
  var sk : CKEMsk_t
  var cstar : CKEMctxt_t
  var k1, k2 : KEMkey_t
  var qs : (CKEMctxt_t * CKEMkey_t option) list

  proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
            k1_init : KEMkey_t, k2_init : KEMkey_t) : unit = {
    sk <- sk_init;
    cstar <- cstar_init;
    k1 <- k1_init;
    k2 <- k2_init;
    qs <- [];
    GhostM.badm <- false;
  }

  proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
    var k : CKEMkey_t option;
    var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
    var t1, t2 : MACtag_t;
    var km1', km2' : KEMkeym_t;
    var ks1', ks2' : KEMkeys_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var k1', k2' : KEMkey_t option;
    var verify1, verify2, vb : bool;

    k <- None;
    if (c <> cstar) {
      (c1, c2, t1, t2) <- c;
      (sk1, sk2) <- sk;

      vb <@ MAC.verify(k2.`2, (c1, c2), t2);
      if (c2 = cstar.`2 /\ vb /\ (c1 <> cstar.`1 \/ t2 <> cstar.`4)) {
        GhostM.badm <- true;
      }

      (* START OF CHANGE *)
      if (c2 <> cstar.`2) {
      (* END OF CHANGE *)
        k1' <@ KEM1.decaps(sk1, c1);
        if (c1 = cstar.`1) { k1' <- Some k1; }
        k2' <@ KEM2.decaps(sk2, c2);
        if (k1' <> None /\ k2' <> None) {
          (ks1', km1') <- oget k1';
          (ks2', km2') <- oget k2';

          verify1 <@ MAC.verify(km1', (c1, c2), t1);
          verify2 <@ MAC.verify(km2', (c1, c2), t2);
          if (verify1 /\ verify2) k <- Some (ks1' + ks2');
        }
      }
    }
    qs <- rcons qs (c, k);
    return k;
  }
}.

module Game_2x (MAC : MACScheme) (KEM1 : KEM1.Scheme) (KEM2 : KEM2.Scheme)
               (O : Oracles_CCA2iNEW) (A : CKEMIND.Adv_INDCCA) = {
  proc main(b : bool) : bool = {
    var pk : CKEMpk_t;
    var sk : CKEMsk_t;
    var b' : bool;
    var kstar, kunif : CKEMkey_t;
    var cstar : CKEMctxt_t;
    var pk1 : KEM1pk_t; var pk2 : KEM2pk_t;
    var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
    var c1star : KEM1ctxt_t; var c2star : KEM2ctxt_t;
    var km1, km2 : KEMkeym_t;
    var ks1, ks2 : KEMkeys_t;
    var t1star, t2star : MACtag_t;
    var k1, k2 : KEMkey_t;
    var k1d, k2d : KEMkey_t option;

    (pk1, sk1) <@ KEM1.keygen();
    (k1, c1star) <@ KEM1.encaps(pk1);
    k1d <@ KEM1.decaps(sk1, c1star);
    GhostBad.bad1 <- (k1d <> Some k1);          (* ghost *)

    (pk2, sk2) <@ KEM2.keygen();
    (k2, c2star) <@ KEM2.encaps(pk2);
    k2d <@ KEM2.decaps(sk2, c2star);
    GhostBad.bad2 <- (k2d <> Some k2);          (* ghost *)

    (* CHANGE TO GAME: the encapsulated key of KEM2 is replaced by a
       uniformly random one *)
    ks2 <$ dKEMkeys;
    km2 <$ dKEMkeym;
    k2 <- (ks2, km2);
    (* END OF CHANGE TO GAME *)

    pk <- (pk1, pk2);
    sk <- (sk1, sk2);
    (ks1, km1) <- k1;

    t1star <@ MAC.mac(km1, (c1star, c2star));
    t2star <@ MAC.mac(km2, (c1star, c2star));

    cstar <- (c1star, c2star, t1star, t2star);
    kunif <$ dKEMkeys;
    kstar <- if b then kunif else ks1 + ks2;

    O.init(sk, cstar, k1, k2);
    b' <@ A(O).distinguish(pk, kstar, cstar);

    return b';
  }
}.

module Game_3x = Game_2x.

(* -------------------------------------------------------------------- *)
(*                      Reduction adversaries                            *)
(*                                                                      *)
(*  Both hops that are justified by a reduction have to be paid for in   *)
(*  both worlds of the IND-CCA game (see README.md).  The world that a   *)
(*  reduction simulates is read off the module BitSel it is given.       *)
(* -------------------------------------------------------------------- *)
module type BitSel = {
  proc get() : bool
}.

module BitTrue : BitSel = {
  proc get() : bool = { return true; }
}.

module BitFalse : BitSel = {
  proc get() : bool = { return false; }
}.

(* ---- B1: reduction to the IND-CCA security of KEM1 ---- *)
module (B1_Adv (Bs : BitSel) (A : CKEMIND.Adv_INDCCA) (KEM2 : KEM2.Scheme)
                (MAC : MACScheme) : KEM1IND.Adv_INDCCA) (O_B1 : KEM1.Oracles_CCA) = {
  module O_A = {
    var sk2 : KEM2sk_t
    var cstar : CKEMctxt_t
    var k1, k2 : KEMkey_t
    var qs : (CKEMctxt_t * CKEMkey_t option) list

    proc init(sk2_init : KEM2sk_t, cstar_init : CKEMctxt_t,
              k1_init : KEMkey_t, k2_init : KEMkey_t) : unit = {
      sk2 <- sk2_init;
      cstar <- cstar_init;
      k1 <- k1_init;
      k2 <- k2_init;
      qs <- [];
    }

    proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
      var k : CKEMkey_t option;
      var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
      var t1, t2 : MACtag_t;
      var km1', km2' : KEMkeym_t;
      var ks1', ks2' : KEMkeys_t;
      var k1', k2' : KEMkey_t option;
      var verify1, verify2, vb : bool;

      k <- None;
      if (c <> cstar) {
        (c1, c2, t1, t2) <- c;

        vb <@ MAC.verify(k1.`2, (c1, c2), t1);
        (* START OF CHANGE *)
        if (c1 <> cstar.`1) { k1' <@ O_B1.decaps(c1); }
        else { k1' <- Some k1; }
        (* END OF CHANGE *)
        k2' <@ KEM2.decaps(sk2, c2);
        if (c2 = cstar.`2) { k2' <- Some k2; }
        if (k1' <> None /\ k2' <> None) {
          (ks1', km1') <- oget k1';
          (ks2', km2') <- oget k2';

          if (c1 = cstar.`1) { verify1 <- vb; }
          else { verify1 <@ MAC.verify(km1', (c1, c2), t1); }
          verify2 <@ MAC.verify(km2', (c1, c2), t2);
          if (verify1 /\ verify2) k <- Some (ks1' + ks2');
        }
      }
      qs <- rcons qs (c, k);
      return k;
    }
  }

  proc distinguish(pk1 : KEM1pk_t, k1 : KEMkey_t, c1star : KEM1ctxt_t) : bool = {
    var b', bb : bool;
    var kstar, kunif : CKEMkey_t;
    var cstar : CKEMctxt_t;
    var pk2 : KEM2pk_t; var sk2 : KEM2sk_t;
    var c2star : KEM2ctxt_t;
    var km1, km2 : KEMkeym_t;
    var ks1, ks2 : KEMkeys_t;
    var t1star, t2star : MACtag_t;
    var k2 : KEMkey_t;

    bb <@ Bs.get();

    (pk2, sk2) <@ KEM2.keygen();
    (k2, c2star) <@ KEM2.encaps(pk2);

    (ks1, km1) <- k1;
    (ks2, km2) <- k2;

    t1star <@ MAC.mac(km1, (c1star, c2star));
    t2star <@ MAC.mac(km2, (c1star, c2star));

    cstar <- (c1star, c2star, t1star, t2star);
    kunif <$ dKEMkeys;
    kstar <- if bb then kunif else ks1 + ks2;

    O_A.init(sk2, cstar, k1, k2);
    b' <@ A(O_A).distinguish((pk1, pk2), kstar, cstar);

    return b';
  }
}.

(* ---- B3: reduction to the OT-SUF-CMA-M security of the MAC ---- *)
module (B3_Adv (Bs : BitSel) (A : CKEMIND.Adv_INDCCA) (KEM1 : KEM1.Scheme)
                (KEM2 : KEM2.Scheme) (MAC : MACScheme) : Adv_OT_SUF_CMA_M)
               (O_B3 : Oracles_OT_SUF_CMA_M) = {
  var pk1 : KEM1pk_t
  var pk2 : KEM2pk_t
  var sk1 : KEM1sk_t
  var sk2 : KEM2sk_t
  var ks1, ks2 : KEMkeys_t
  var km2 : KEMkeym_t
  var k2 : KEMkey_t
  var mstar : MACmsg_t

  module O_A = {
    var sk : CKEMsk_t
    var cstar : CKEMctxt_t
    var ks1 : KEMkeys_t
    var k2 : KEMkey_t
    var qs : (CKEMctxt_t * CKEMkey_t option) list

    proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
              ks1_init : KEMkeys_t, k2_init : KEMkey_t) : unit = {
      sk <- sk_init;
      cstar <- cstar_init;
      ks1 <- ks1_init;
      k2 <- k2_init;
      qs <- [];
    }

    proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
      var k : CKEMkey_t option;
      var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
      var t1, t2 : MACtag_t;
      var km1', km2' : KEMkeym_t;
      var ks1', ks2' : KEMkeys_t;
      var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
      var k1', k2' : KEMkey_t option;
      var verify1, verify2, vb : bool;

      k <- None;
      if (c <> cstar) {
        (c1, c2, t1, t2) <- c;
        (sk1, sk2) <- sk;

        (* START OF CHANGE *)
        if (c1 = cstar.`1) { vb <@ O_B3.verify((c1, c2), t1); }
        else { vb <- false; }
        (* END OF CHANGE *)

        k1' <@ KEM1.decaps(sk1, c1);
        if (c1 = cstar.`1) { k1' <- Some (ks1, witness); }
        k2' <@ KEM2.decaps(sk2, c2);
        if (c2 = cstar.`2) { k2' <- Some k2; }
        if (k1' <> None /\ k2' <> None) {
          (ks1', km1') <- oget k1';
          (ks2', km2') <- oget k2';

          if (c1 = cstar.`1) { verify1 <- vb; }
          else { verify1 <@ MAC.verify(km1', (c1, c2), t1); }
          verify2 <@ MAC.verify(km2', (c1, c2), t2);
          if (verify1 /\ verify2) k <- Some (ks1' + ks2');
        }
      }
      qs <- rcons qs (c, k);
      return k;
    }
  }

  proc request() : MACmsg_t = {
    var c1star : KEM1ctxt_t; var c2star : KEM2ctxt_t;
    var k1r : KEMkey_t;

    (pk1, sk1) <@ KEM1.keygen();
    (k1r, c1star) <@ KEM1.encaps(pk1);
    ks1 <$ dKEMkeys;

    (pk2, sk2) <@ KEM2.keygen();
    (k2, c2star) <@ KEM2.encaps(pk2);
    (ks2, km2) <- k2;

    mstar <- (c1star, c2star);
    return mstar;
  }

  proc forge(t1star : MACtag_t) : unit = {
    var b', bb : bool;
    var kstar, kunif : CKEMkey_t;
    var cstar : CKEMctxt_t;
    var t2star : MACtag_t;

    bb <@ Bs.get();

    t2star <@ MAC.mac(km2, mstar);

    cstar <- (mstar.`1, mstar.`2, t1star, t2star);
    kunif <$ dKEMkeys;
    kstar <- if bb then kunif else ks1 + ks2;

    O_A.init((sk1, sk2), cstar, ks1, k2);
    b' <@ A(O_A).distinguish((pk1, pk2), kstar, cstar);
  }
}.

(* ---- B2: reduction to the IND-CCA security of KEM2 ---- *)
module (B2_Adv (Bs : BitSel) (A : CKEMIND.Adv_INDCCA) (KEM1 : KEM1.Scheme)
                (MAC : MACScheme) : KEM2IND.Adv_INDCCA) (O_B2 : KEM2.Oracles_CCA) = {
  module O_A = {
    var sk1 : KEM1sk_t
    var cstar : CKEMctxt_t
    var k1, k2 : KEMkey_t
    var qs : (CKEMctxt_t * CKEMkey_t option) list

    proc init(sk1_init : KEM1sk_t, cstar_init : CKEMctxt_t,
              k1_init : KEMkey_t, k2_init : KEMkey_t) : unit = {
      sk1 <- sk1_init;
      cstar <- cstar_init;
      k1 <- k1_init;
      k2 <- k2_init;
      qs <- [];
    }

    proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
      var k : CKEMkey_t option;
      var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
      var t1, t2 : MACtag_t;
      var km1', km2' : KEMkeym_t;
      var ks1', ks2' : KEMkeys_t;
      var k1', k2' : KEMkey_t option;
      var verify1, verify2, vb : bool;

      k <- None;
      if (c <> cstar) {
        (c1, c2, t1, t2) <- c;

        vb <@ MAC.verify(k2.`2, (c1, c2), t2);
        k1' <@ KEM1.decaps(sk1, c1);
        if (c1 = cstar.`1) { k1' <- Some k1; }
        (* START OF CHANGE *)
        if (c2 <> cstar.`2) { k2' <@ O_B2.decaps(c2); }
        else { k2' <- Some k2; }
        (* END OF CHANGE *)
        if (k1' <> None /\ k2' <> None) {
          (ks1', km1') <- oget k1';
          (ks2', km2') <- oget k2';

          verify1 <@ MAC.verify(km1', (c1, c2), t1);
          if (c2 = cstar.`2) { verify2 <- vb; }
          else { verify2 <@ MAC.verify(km2', (c1, c2), t2); }
          if (verify1 /\ verify2) k <- Some (ks1' + ks2');
        }
      }
      qs <- rcons qs (c, k);
      return k;
    }
  }

  proc distinguish(pk2 : KEM2pk_t, k2 : KEMkey_t, c2star : KEM2ctxt_t) : bool = {
    var b', bb : bool;
    var kstar, kunif : CKEMkey_t;
    var cstar : CKEMctxt_t;
    var pk1 : KEM1pk_t; var sk1 : KEM1sk_t;
    var c1star : KEM1ctxt_t;
    var km1, km2 : KEMkeym_t;
    var ks1, ks2 : KEMkeys_t;
    var t1star, t2star : MACtag_t;
    var k1 : KEMkey_t;

    bb <@ Bs.get();

    (pk1, sk1) <@ KEM1.keygen();
    (k1, c1star) <@ KEM1.encaps(pk1);

    (ks1, km1) <- k1;
    (ks2, km2) <- k2;

    t1star <@ MAC.mac(km1, (c1star, c2star));
    t2star <@ MAC.mac(km2, (c1star, c2star));

    cstar <- (c1star, c2star, t1star, t2star);
    kunif <$ dKEMkeys;
    kstar <- if bb then kunif else ks1 + ks2;

    O_A.init(sk1, cstar, k1, k2);
    b' <@ A(O_A).distinguish((pk1, pk2), kstar, cstar);

    return b';
  }
}.

(* ---- B3x: reduction to OT-SUF-CMA-M, for the second tag ---- *)
module (B3x_Adv (Bs : BitSel) (A : CKEMIND.Adv_INDCCA) (KEM1 : KEM1.Scheme)
                 (KEM2 : KEM2.Scheme) (MAC : MACScheme) : Adv_OT_SUF_CMA_M)
                (O_B3 : Oracles_OT_SUF_CMA_M) = {
  var pk1 : KEM1pk_t
  var pk2 : KEM2pk_t
  var sk1 : KEM1sk_t
  var sk2 : KEM2sk_t
  var ks1, ks2 : KEMkeys_t
  var km1 : KEMkeym_t
  var k1 : KEMkey_t
  var mstar : MACmsg_t

  module O_A = {
    var sk : CKEMsk_t
    var cstar : CKEMctxt_t
    var ks2 : KEMkeys_t
    var k1 : KEMkey_t
    var qs : (CKEMctxt_t * CKEMkey_t option) list

    proc init(sk_init : CKEMsk_t, cstar_init : CKEMctxt_t,
              ks2_init : KEMkeys_t, k1_init : KEMkey_t) : unit = {
      sk <- sk_init;
      cstar <- cstar_init;
      ks2 <- ks2_init;
      k1 <- k1_init;
      qs <- [];
    }

    proc decaps(c : CKEMctxt_t) : CKEMkey_t option = {
      var k : CKEMkey_t option;
      var c1 : KEM1ctxt_t; var c2 : KEM2ctxt_t;
      var t1, t2 : MACtag_t;
      var km1', km2' : KEMkeym_t;
      var ks1', ks2' : KEMkeys_t;
      var sk1 : KEM1sk_t; var sk2 : KEM2sk_t;
      var k1', k2' : KEMkey_t option;
      var verify1, verify2, vb : bool;

      k <- None;
      if (c <> cstar) {
        (c1, c2, t1, t2) <- c;
        (sk1, sk2) <- sk;

        (* START OF CHANGE *)
        if (c2 = cstar.`2) { vb <@ O_B3.verify((c1, c2), t2); }
        else { vb <- false; }
        (* END OF CHANGE *)

        k1' <@ KEM1.decaps(sk1, c1);
        if (c1 = cstar.`1) { k1' <- Some k1; }
        k2' <@ KEM2.decaps(sk2, c2);
        if (c2 = cstar.`2) { k2' <- Some (ks2, witness); }
        if (k1' <> None /\ k2' <> None) {
          (ks1', km1') <- oget k1';
          (ks2', km2') <- oget k2';

          verify1 <@ MAC.verify(km1', (c1, c2), t1);
          if (c2 = cstar.`2) { verify2 <- vb; }
          else { verify2 <@ MAC.verify(km2', (c1, c2), t2); }
          if (verify1 /\ verify2) k <- Some (ks1' + ks2');
        }
      }
      qs <- rcons qs (c, k);
      return k;
    }
  }

  proc request() : MACmsg_t = {
    var c1star : KEM1ctxt_t; var c2star : KEM2ctxt_t;
    var k2r : KEMkey_t;

    (pk1, sk1) <@ KEM1.keygen();
    (k1, c1star) <@ KEM1.encaps(pk1);
    (ks1, km1) <- k1;

    (pk2, sk2) <@ KEM2.keygen();
    (k2r, c2star) <@ KEM2.encaps(pk2);
    ks2 <$ dKEMkeys;

    mstar <- (c1star, c2star);
    return mstar;
  }

  proc forge(t2star : MACtag_t) : unit = {
    var b', bb : bool;
    var kstar, kunif : CKEMkey_t;
    var cstar : CKEMctxt_t;
    var t1star : MACtag_t;

    bb <@ Bs.get();

    t1star <@ MAC.mac(km1, mstar);

    cstar <- (mstar.`1, mstar.`2, t1star, t2star);
    kunif <$ dKEMkeys;
    kstar <- if bb then kunif else ks1 + ks2;

    O_A.init((sk1, sk2), cstar, ks2, k1);
    b' <@ A(O_A).distinguish((pk1, pk2), kstar, cstar);
  }
}.

(* ==================================================================== *)
(*                              The proof                                *)
(* ==================================================================== *)
section Proof.

declare module A <: CKEMIND.Adv_INDCCA { -CKEM.O_CCA2_Default, -KEM1.O_CCA2_Default, -KEM2.O_CCA2_Default,
  -Oracle_0, -Oracle_1h1, -Oracle_1, -Oracle_3, -Oracle_1x, -Oracle_3x,
  -GhostBad, -GhostM, -O_MAC, -B1_Adv, -B3_Adv, -B2_Adv, -B3x_Adv }.

declare axiom A_ll (O <: CKEM.Oracles_CCA{-A}) :
  islossless O.decaps => islossless A(O).distinguish.

declare module Bs <: BitSel { -A, -CKEM.O_CCA2_Default, -KEM1.O_CCA2_Default, -KEM2.O_CCA2_Default,
  -Oracle_0, -Oracle_1h1, -Oracle_1, -Oracle_3, -Oracle_1x, -Oracle_3x,
  -GhostBad, -GhostM, -O_MAC, -B1_Adv, -B3_Adv, -B2_Adv, -B3x_Adv }.

declare axiom Bs_ll : islossless Bs.get.

module S = XtMScheme(MACS, K1, K2).

module O0 = Oracle_0(MACS, K1, K2).
module O1h1 = Oracle_1h1(MACS, K1, K2).
module O1 = Oracle_1(MACS, K1, K2).
module O2 = Oracle_1(MACS, K1, K2).
module O3 = Oracle_3(MACS, K1, K2).

module B1 = B1_Adv(Bs, A, K2, MACS).
module B3 = B3_Adv(Bs, A, K1, K2, MACS).

module O1x = Oracle_1x(MACS, K1, K2).
module O2x = Oracle_1x(MACS, K1, K2).
module O3x = Oracle_3x(MACS, K1, K2).

module B2 = B2_Adv(Bs, A, K1, MACS).
module B3x = B3x_Adv(Bs, A, K1, K2, MACS).

(* ---- Equation (eq:hop0): IND-CCA_b is game G0 ---- *)
local lemma startinglemma (b : bool) &m :
  Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(b) @ &m : res] =
  Pr[Game_0(MACS, K1, K2, O0, A).main(b) @ &m : res].
proof.
byequiv => //.
proc.
call (_: CKEM.O_CCA2_Default.sk{1} = Oracle_0.sk{2} /\
         CKEM.O_CCA2_Default.c'{1} = Oracle_0.cstar{2} /\
         CKEM.O_CCA2_Default.qs{1} = Oracle_0.qs{2}).
+ by proc; inline *; sp 0 1; if; auto.
by inline *; swap{2} [10..11] -7; auto.
qed.


(* ---- Equation (eq:hop1), first half: replacing the decapsulation of
       c1* by the encapsulated key is only visible when KEM1 has a
       decapsulation failure on the challenge ciphertext. ---- *)
local lemma hop1h1 (b : bool) &m :
  `| Pr[Game_0(MACS, K1, K2, O0, A).main(b) @ &m : res]
   - Pr[Game_1(MACS, K1, K2, O1h1, A).main(b) @ &m : res] |
  <= Pr[Game_1(MACS, K1, K2, O1h1, A).main(b) @ &m : GhostBad.bad1].
proof.
byequiv : GhostBad.bad1 => //.
proc.
call (_: GhostBad.bad1,
         Oracle_0.sk{1} = Oracle_1h1.sk{2} /\ Oracle_0.cstar{1} = Oracle_1h1.cstar{2} /\
         Oracle_0.k1{1} = Oracle_1h1.k1{2} /\ Oracle_0.k2{1} = Oracle_1h1.k2{2} /\
         Oracle_0.qs{1} = Oracle_1h1.qs{2} /\
         KEM1dec Oracle_1h1.sk{2}.`1 Oracle_1h1.cstar{2}.`1 = Some Oracle_1h1.k1{2},
         GhostBad.bad1{1} /\ GhostBad.bad1{2}).
+ exact A_ll.
+ by proc; inline *; auto => /> /#.
+ by move=> &2 _; proc; inline *; auto.
+ by move=> &1; proc; inline *; auto.
+ by inline *; auto => /> /#.
by move=> /> /#.
qed.

(* ---- Equation (eq:hop1), second half: the same for KEM2 ---- *)
local lemma hop1h2 (b : bool) &m :
  `| Pr[Game_1(MACS, K1, K2, O1h1, A).main(b) @ &m : res]
   - Pr[Game_1(MACS, K1, K2, O1, A).main(b) @ &m : res] |
  <= Pr[Game_1(MACS, K1, K2, O1, A).main(b) @ &m : GhostBad.bad2].
proof.
byequiv : GhostBad.bad2 => //.
proc.
call (_: GhostBad.bad2,
         Oracle_1h1.sk{1} = Oracle_1.sk{2} /\ Oracle_1h1.cstar{1} = Oracle_1.cstar{2} /\
         Oracle_1h1.k1{1} = Oracle_1.k1{2} /\ Oracle_1h1.k2{1} = Oracle_1.k2{2} /\
         Oracle_1h1.qs{1} = Oracle_1.qs{2} /\
         KEM2dec Oracle_1.sk{2}.`2 Oracle_1.cstar{2}.`2 = Some Oracle_1.k2{2},
         GhostBad.bad2{1} /\ GhostBad.bad2{2}).
+ exact A_ll.
+ by proc; inline *; auto => /> /#.
+ by move=> &2 _; proc; inline *; auto.
+ by move=> &1; proc; inline *; auto.
+ by inline *; auto => /> /#.
by move=> /> /#.
qed.

(* ---- Oracle losslessness (needed to discard the tail of a game) ---- *)
local lemma O1h1_init_ll : islossless O1h1.init.
proof. by proc; auto. qed.

local lemma O1h1_decaps_ll : islossless O1h1.decaps.
proof. by proc; inline *; auto. qed.

local lemma O1_init_ll : islossless O1.init.
proof. by proc; auto. qed.

local lemma O1_decaps_ll : islossless O1.decaps.
proof. by proc; inline *; auto. qed.

(* ---- The two bad events of the first hop are exactly the two
       correctness errors.  Note that this is where it matters that
       decapsulation is deterministic: the adversary may query the challenge
       ciphertexts many times, but the ghost flag was already fixed by
       key generation and encapsulation. ---- *)
local lemma bad1_prob (O <: Oracles_CCA2iNEW{-A, -GhostBad}) (b : bool) &m :
  islossless O.init => islossless O.decaps =>
  Pr[Game_0(MACS, K1, K2, O, A).main(b) @ &m : GhostBad.bad1]
  = Pr[KEM1.Correctness(K1).main() @ &m : !res].
proof.
move=> Oinit_ll Odec_ll.
byequiv (_: ={glob A} ==> GhostBad.bad1{1} = !res{2}) => //.
proc.
inline K1.keygen K1.encaps K1.decaps.
seq 9 8 : (GhostBad.bad1{1} = (k'{2} <> Some k{2})).
+ by auto.
have AD : islossless A(O).distinguish by apply (A_ll O Odec_ll).
call{1} AD.
call{1} Oinit_ll.
inline *; auto.
by move=> &1 &2 /> *; exact dKEM2enc_ll.
qed.

local lemma bad2_prob (O <: Oracles_CCA2iNEW{-A, -GhostBad}) (b : bool) &m :
  islossless O.init => islossless O.decaps =>
  Pr[Game_0(MACS, K1, K2, O, A).main(b) @ &m : GhostBad.bad2]
  = Pr[KEM2.Correctness(K2).main() @ &m : !res].
proof.
move=> Oinit_ll Odec_ll.
byequiv (_: ={glob A} ==> GhostBad.bad2{1} = !res{2}) => //.
proc.
swap{1} [5..8] -4.
inline K2.keygen K2.encaps K2.decaps.
seq 9 8 : (GhostBad.bad2{1} = (k'{2} <> Some k{2})).
+ by auto.
have AD : islossless A(O).distinguish by apply (A_ll O Odec_ll).
call{1} AD.
call{1} Oinit_ll.
inline *; auto.
by move=> &1 &2 /> *; exact dKEM1enc_ll.
qed.

(* ---- Equation (eq:hop1) ---- *)
local lemma hop1 (b : bool) &m :
  `| Pr[Game_0(MACS, K1, K2, O0, A).main(b) @ &m : res]
   - Pr[Game_1(MACS, K1, K2, O1, A).main(b) @ &m : res] |
  <= Pr[KEM1.Correctness(K1).main() @ &m : !res]
   + Pr[KEM2.Correctness(K2).main() @ &m : !res].
proof.
have h1 := hop1h1 b &m.
have h2 := hop1h2 b &m.
have e1 := bad1_prob O1h1 b &m O1h1_init_ll O1h1_decaps_ll.
have e2 := bad2_prob O1 b &m O1_init_ll O1_decaps_ll.
smt().
qed.

(* ---- Equations (eq:hop2_real) and (eq:hop2_random): B1 simulates G1
       in the real world and G2 in the random world of KEM1's IND-CCA
       game. ---- *)
local lemma hop2h1 (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1).main(false) @ &m : res]
  = Pr[Game_1(MACS, K1, K2, O1, A).main(bsel) @ &m : res].
proof.
move=> Bs_spec.
byequiv => //.
proc.
inline *.
swap{1} 15 -14.
seq 1 0 : (bb{1} = bsel /\ b{1} = false /\ b{2} = bsel /\ ={glob A}).
+ by call{1} Bs_spec; auto.
seq 5 5 : (bb{1} = bsel /\ b{1} = false /\ b{2} = bsel /\ ={glob A} /\
           pk{1} = pk1{2} /\ sk{1} = sk1{2} /\ k{1} = k1{2} /\ c{1} = c1star{2}).
+ by auto.
seq 1 0 : (bb{1} = bsel /\ b{1} = false /\ b{2} = bsel /\ ={glob A} /\
           pk{1} = pk1{2} /\ sk{1} = sk1{2} /\ k{1} = k1{2} /\ c{1} = c1star{2}).
+ by rnd{1}; auto => />; exact dKEMkey_ll.
wp.
call (_: B1_Adv.O_A.cstar{1} = Oracle_1.cstar{2} /\
         B1_Adv.O_A.k1{1} = Oracle_1.k1{2} /\
         B1_Adv.O_A.k2{1} = Oracle_1.k2{2} /\
         B1_Adv.O_A.qs{1} = Oracle_1.qs{2} /\
         B1_Adv.O_A.sk2{1} = Oracle_1.sk{2}.`2 /\
         KEM1.O_CCA2_Default.sk{1} = Oracle_1.sk{2}.`1 /\
         KEM1.O_CCA2_Default.c'{1} = Oracle_1.cstar{2}.`1).
+ by proc; inline *; auto => /> /#.
by auto => /> /#.
qed.

local lemma hop2h2 (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1).main(true) @ &m : res]
  = Pr[Game_2(MACS, K1, K2, O2, A).main(bsel) @ &m : res].
proof.
move=> Bs_spec.
byequiv => //.
proc.
inline *.
swap{1} 15 -14.
swap{2} [10..11] -4.
seq 1 0 : (bb{1} = bsel /\ b{1} = true /\ b{2} = bsel /\ ={glob A}).
+ by call{1} Bs_spec; auto.
seq 5 5 : (bb{1} = bsel /\ b{1} = true /\ b{2} = bsel /\ ={glob A} /\
           pk{1} = pk1{2} /\ sk{1} = sk1{2} /\ k{1} = k1{2} /\ c{1} = c1star{2}).
+ by auto.
seq 1 2 : (bb{1} = bsel /\ b{1} = true /\ b{2} = bsel /\ ={glob A} /\
           pk{1} = pk1{2} /\ sk{1} = sk1{2} /\ k{1} = k1{2} /\ c{1} = c1star{2} /\
           k'{1} = (ks1{2}, km1{2})).
+ rnd : 0 0; auto.
  move=> &1 &2 />; rewrite /dKEMkey -dprod_dlet dmap_id /=.
  by move=> xL; case: xL.
wp.
call (_: B1_Adv.O_A.cstar{1} = Oracle_1.cstar{2} /\
         B1_Adv.O_A.k1{1} = Oracle_1.k1{2} /\
         B1_Adv.O_A.k2{1} = Oracle_1.k2{2} /\
         B1_Adv.O_A.qs{1} = Oracle_1.qs{2} /\
         B1_Adv.O_A.sk2{1} = Oracle_1.sk{2}.`2 /\
         KEM1.O_CCA2_Default.sk{1} = Oracle_1.sk{2}.`1 /\
         KEM1.O_CCA2_Default.c'{1} = Oracle_1.cstar{2}.`1).
+ by proc; inline *; auto => /> /#.
by auto => /> /#.
qed.

(* ---- Equation (eq:hop2) ---- *)
local lemma hop2 (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  `| Pr[Game_1(MACS, K1, K2, O1, A).main(bsel) @ &m : res]
   - Pr[Game_2(MACS, K1, K2, O2, A).main(bsel) @ &m : res] |
  <= `| Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1).main(true) @ &m : res]
      - Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1).main(false) @ &m : res] |.
proof.
move=> Bs_spec.
rewrite -(hop2h1 bsel &m Bs_spec) -(hop2h2 bsel &m Bs_spec).
smt().
qed.

(* ---- Equation (eq:hop3), first half: G2 and G3 differ only when the
       adversary submits a forgery for the first tag.  Note that the
       canonicity of the MAC enters here: a query that repeats both
       challenge ciphertexts and has a valid first tag must repeat the
       second tag as well, and is then the challenge ciphertext. ---- *)
local lemma hop3h1 (bsel : bool) &m :
  `| Pr[Game_3(MACS, K1, K2, O3, A).main(bsel) @ &m : res]
   - Pr[Game_2(MACS, K1, K2, O2, A).main(bsel) @ &m : res] |
  <= Pr[Game_2(MACS, K1, K2, O2, A).main(bsel) @ &m : GhostM.badm].
proof.
byequiv : GhostM.badm => //.
proc.
call (_: GhostM.badm,
         Oracle_3.sk{1} = Oracle_1.sk{2} /\ Oracle_3.cstar{1} = Oracle_1.cstar{2} /\
         Oracle_3.k1{1} = Oracle_1.k1{2} /\ Oracle_3.k2{1} = Oracle_1.k2{2} /\
         Oracle_3.qs{1} = Oracle_1.qs{2} /\ GhostM.badm{1} = GhostM.badm{2} /\
         Oracle_1.cstar{2}.`4 =
           macop Oracle_1.k2{2}.`2 (Oracle_1.cstar{2}.`1, Oracle_1.cstar{2}.`2),
         GhostM.badm{1} /\ GhostM.badm{2}).
+ exact A_ll.
+ by proc; inline *; auto => /> /#.
+ by move=> &2 _; proc; inline *; auto.
+ by move=> &1; proc; inline *; auto.
+ by inline *; auto => /> /#.
by move=> /> /#.
qed.

(* ---- Equation (eq:hop3), second half: that forgery is a forgery ---- *)
local lemma hop3h2 (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  Pr[Game_2(MACS, K1, K2, O2, A).main(bsel) @ &m : GhostM.badm]
  <= Pr[Exp_OT_SUF_CMA_M(MACS, B3).run() @ &m : res].
proof.
move=> Bs_spec.
byequiv (_: ={glob A} /\ b{1} = bsel ==> GhostM.badm{1} => res{2}) => //.
proc.
inline *.
swap{2} 29 -28.
seq 0 1 : (={glob A} /\ b{1} = bsel /\ bb{2} = bsel).
+ by call{2} Bs_spec; auto.
swap{2} [1..2] 6.
call (_: Oracle_1.cstar{1} = B3_Adv.O_A.cstar{2} /\
         Oracle_1.sk{1} = B3_Adv.O_A.sk{2} /\
         Oracle_1.k1{1}.`1 = B3_Adv.O_A.ks1{2} /\
         Oracle_1.k1{1}.`2 = O_MAC.k{2} /\
         Oracle_1.k2{1} = B3_Adv.O_A.k2{2} /\
         Oracle_1.qs{1} = B3_Adv.O_A.qs{2} /\
         O_MAC.mstar{2} = (Oracle_1.cstar{1}.`1, Oracle_1.cstar{1}.`2) /\
         O_MAC.tstar{2} = Oracle_1.cstar{1}.`3 /\
         O_MAC.initialized{2} /\
         (GhostM.badm{1} => O_MAC.f{2})).
+ by proc; inline *; auto => /> /#.
by auto => /> /#.
qed.

(* ---- Equation (eq:hop3) ---- *)
local lemma hop3 (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  `| Pr[Game_2(MACS, K1, K2, O2, A).main(bsel) @ &m : res]
   - Pr[Game_3(MACS, K1, K2, O3, A).main(bsel) @ &m : res] |
  <= Pr[Exp_OT_SUF_CMA_M(MACS, B3).run() @ &m : res].
proof.
move=> Bs_spec.
have h1 := hop3h1 bsel &m.
have h2 := hop3h2 bsel &m Bs_spec.
smt().
qed.

(* ---- The replacement of equation (eq:hop4): in G3 the key ks1 is a
       one-time pad on the challenge key, and it is independent of
       everything else the adversary sees, because every query that
       reuses c1* is rejected.  Hence G3 does not depend on the bit at
       all.  (The paper claims that G3 *equals* IND-CCA_1, which is not
       the case; see README.md.) ---- *)
lemma otp &m :
  Pr[Game_3(MACS, K1, K2, O3, A).main(true) @ &m : res]
  = Pr[Game_3(MACS, K1, K2, O3, A).main(false) @ &m : res].
proof.
byequiv (_: ={glob A} /\ b{1} = true /\ b{2} = false ==> ={res}) => //.
proc.
swap{1} [5..7] 4.
swap{2} [5..7] 4.
swap{1} 18 -9.
swap{2} 18 -8.
seq 8 8 : (={glob A, pk1, sk1, pk2, sk2, k1, c1star, k2, c2star} /\ b{1} /\ !b{2}).
+ by inline *; auto.
seq 3 3 : (={glob A, pk1, sk1, pk2, sk2, c1star, k2, c2star, km1} /\ b{1} /\ !b{2} /\
           kunif{1} = ks1{2} + k2{2}.`1).
+ rnd; rnd; rnd (fun (x : KEMkeys_t) => x + k2{2}.`1) (fun (x : KEMkeys_t) => x + k2{2}.`1).
  auto.
  by move=> &1 &2 /> *; smt(addpK).
call (_: Oracle_3.sk{1} = Oracle_3.sk{2} /\ Oracle_3.cstar{1} = Oracle_3.cstar{2} /\
         Oracle_3.k1{1}.`2 = Oracle_3.k1{2}.`2 /\ Oracle_3.k2{1} = Oracle_3.k2{2} /\
         Oracle_3.qs{1} = Oracle_3.qs{2}).
+ by proc; inline *; auto => /> /#.
by inline *; auto => /> /#.
qed.

(* ---- The chain of hops, for one of the two worlds ---- *)
lemma chain (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  `| Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(bsel) @ &m : res]
   - Pr[Game_3(MACS, K1, K2, O3, A).main(bsel) @ &m : res] |
  <= Pr[KEM1.Correctness(K1).main() @ &m : !res]
   + Pr[KEM2.Correctness(K2).main() @ &m : !res]
   + `| Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1).main(true) @ &m : res]
      - Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1).main(false) @ &m : res] |
   + Pr[Exp_OT_SUF_CMA_M(MACS, B3).run() @ &m : res].
proof.
move=> Bs_spec.
have h0 := startinglemma bsel &m.
have h1 := hop1 bsel &m.
have h2 := hop2 bsel &m Bs_spec.
have h3 := hop3 bsel &m Bs_spec.
smt().
qed.

(* ==================================================================== *)
(*        The same chain, with the roles of the two KEMs swapped        *)
(* ==================================================================== *)
local lemma O1x_init_ll : islossless O1x.init.
proof. by proc; auto. qed.

local lemma O1x_decaps_ll : islossless O1x.decaps.
proof. by proc; inline *; auto. qed.

local lemma hop1h2x (b : bool) &m :
  `| Pr[Game_1(MACS, K1, K2, O1h1, A).main(b) @ &m : res]
   - Pr[Game_1(MACS, K1, K2, O1x, A).main(b) @ &m : res] |
  <= Pr[Game_1(MACS, K1, K2, O1x, A).main(b) @ &m : GhostBad.bad2].
proof.
byequiv : GhostBad.bad2 => //.
proc.
call (_: GhostBad.bad2,
         Oracle_1h1.sk{1} = Oracle_1x.sk{2} /\ Oracle_1h1.cstar{1} = Oracle_1x.cstar{2} /\
         Oracle_1h1.k1{1} = Oracle_1x.k1{2} /\ Oracle_1h1.k2{1} = Oracle_1x.k2{2} /\
         Oracle_1h1.qs{1} = Oracle_1x.qs{2} /\
         KEM2dec Oracle_1x.sk{2}.`2 Oracle_1x.cstar{2}.`2 = Some Oracle_1x.k2{2},
         GhostBad.bad2{1} /\ GhostBad.bad2{2}).
+ exact A_ll.
+ by proc; inline *; auto => /> /#.
+ by move=> &2 _; proc; inline *; auto.
+ by move=> &1; proc; inline *; auto.
+ by inline *; auto => /> /#.
by move=> /> /#.
qed.

local lemma hop1x (b : bool) &m :
  `| Pr[Game_0(MACS, K1, K2, O0, A).main(b) @ &m : res]
   - Pr[Game_1(MACS, K1, K2, O1x, A).main(b) @ &m : res] |
  <= Pr[KEM1.Correctness(K1).main() @ &m : !res]
   + Pr[KEM2.Correctness(K2).main() @ &m : !res].
proof.
have h1 := hop1h1 b &m.
have h2 := hop1h2x b &m.
have e1 := bad1_prob O1h1 b &m O1h1_init_ll O1h1_decaps_ll.
have e2 := bad2_prob O1x b &m O1x_init_ll O1x_decaps_ll.
smt().
qed.

local lemma hop2h1x (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2).main(false) @ &m : res]
  = Pr[Game_1(MACS, K1, K2, O1x, A).main(bsel) @ &m : res].
proof.
move=> Bs_spec.
byequiv => //.
proc.
inline *.
swap{1} 15 -14.
swap{2} [1..9] 9.
seq 1 0 : (bb{1} = bsel /\ b{1} = false /\ b{2} = bsel /\ ={glob A}).
+ by call{1} Bs_spec; auto.
seq 5 5 : (bb{1} = bsel /\ b{1} = false /\ b{2} = bsel /\ ={glob A} /\
           pk{1} = pk2{2} /\ sk{1} = sk2{2} /\ k{1} = k2{2} /\ c{1} = c2star{2}).
+ by auto.
seq 1 0 : (bb{1} = bsel /\ b{1} = false /\ b{2} = bsel /\ ={glob A} /\
           pk{1} = pk2{2} /\ sk{1} = sk2{2} /\ k{1} = k2{2} /\ c{1} = c2star{2}).
+ by rnd{1}; auto => />; exact dKEMkey_ll.
wp.
call (_: B2_Adv.O_A.cstar{1} = Oracle_1x.cstar{2} /\
         B2_Adv.O_A.k1{1} = Oracle_1x.k1{2} /\
         B2_Adv.O_A.k2{1} = Oracle_1x.k2{2} /\
         B2_Adv.O_A.qs{1} = Oracle_1x.qs{2} /\
         B2_Adv.O_A.sk1{1} = Oracle_1x.sk{2}.`1 /\
         KEM2.O_CCA2_Default.sk{1} = Oracle_1x.sk{2}.`2 /\
         KEM2.O_CCA2_Default.c'{1} = Oracle_1x.cstar{2}.`2).
+ by proc; inline *; auto => /> /#.
by auto => /> /#.
qed.

local lemma hop2h2x (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2).main(true) @ &m : res]
  = Pr[Game_2x(MACS, K1, K2, O2x, A).main(bsel) @ &m : res].
proof.
move=> Bs_spec.
byequiv => //.
proc.
inline *.
swap{1} 15 -14.
swap{2} [1..9] 12.
seq 1 0 : (bb{1} = bsel /\ b{1} = true /\ b{2} = bsel /\ ={glob A}).
+ by call{1} Bs_spec; auto.
seq 5 5 : (bb{1} = bsel /\ b{1} = true /\ b{2} = bsel /\ ={glob A} /\
           pk{1} = pk2{2} /\ sk{1} = sk2{2} /\ k{1} = k2{2} /\ c{1} = c2star{2}).
+ by auto.
swap{2} [5..6] -4.
seq 1 2 : (bb{1} = bsel /\ b{1} = true /\ b{2} = bsel /\ ={glob A} /\
           pk{1} = pk2{2} /\ sk{1} = sk2{2} /\ k{1} = k2{2} /\ c{1} = c2star{2} /\
           k'{1} = (ks2{2}, km2{2})).
+ rnd : 0 0; auto.
  move=> &1 &2 />; rewrite /dKEMkey -dprod_dlet dmap_id /=.
  by move=> xL; case: xL.
wp.
call (_: B2_Adv.O_A.cstar{1} = Oracle_1x.cstar{2} /\
         B2_Adv.O_A.k1{1} = Oracle_1x.k1{2} /\
         B2_Adv.O_A.k2{1} = Oracle_1x.k2{2} /\
         B2_Adv.O_A.qs{1} = Oracle_1x.qs{2} /\
         B2_Adv.O_A.sk1{1} = Oracle_1x.sk{2}.`1 /\
         KEM2.O_CCA2_Default.sk{1} = Oracle_1x.sk{2}.`2 /\
         KEM2.O_CCA2_Default.c'{1} = Oracle_1x.cstar{2}.`2).
+ by proc; inline *; auto => /> /#.
by auto => /> /#.
qed.

local lemma hop3h1x (bsel : bool) &m :
  `| Pr[Game_3x(MACS, K1, K2, O3x, A).main(bsel) @ &m : res]
   - Pr[Game_2x(MACS, K1, K2, O2x, A).main(bsel) @ &m : res] |
  <= Pr[Game_2x(MACS, K1, K2, O2x, A).main(bsel) @ &m : GhostM.badm].
proof.
byequiv : GhostM.badm => //.
proc.
call (_: GhostM.badm,
         Oracle_3x.sk{1} = Oracle_1x.sk{2} /\ Oracle_3x.cstar{1} = Oracle_1x.cstar{2} /\
         Oracle_3x.k1{1} = Oracle_1x.k1{2} /\ Oracle_3x.k2{1} = Oracle_1x.k2{2} /\
         Oracle_3x.qs{1} = Oracle_1x.qs{2} /\ GhostM.badm{1} = GhostM.badm{2} /\
         Oracle_1x.cstar{2}.`3 =
           macop Oracle_1x.k1{2}.`2 (Oracle_1x.cstar{2}.`1, Oracle_1x.cstar{2}.`2),
         GhostM.badm{1} /\ GhostM.badm{2}).
+ exact A_ll.
+ by proc; inline *; auto => /> /#.
+ by move=> &2 _; proc; inline *; auto.
+ by move=> &1; proc; inline *; auto.
+ by inline *; auto => /> /#.
by move=> /> /#.
qed.

local lemma hop3h2x (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  Pr[Game_2x(MACS, K1, K2, O2x, A).main(bsel) @ &m : GhostM.badm]
  <= Pr[Exp_OT_SUF_CMA_M(MACS, B3x).run() @ &m : res].
proof.
move=> Bs_spec.
byequiv (_: ={glob A} /\ b{1} = bsel ==> GhostM.badm{1} => res{2}) => //.
proc.
inline *.
swap{2} 29 -28.
seq 0 1 : (={glob A} /\ b{1} = bsel /\ bb{2} = bsel).
+ by call{2} Bs_spec; auto.
swap{2} [1..2] 12.
call (_: Oracle_1x.cstar{1} = B3x_Adv.O_A.cstar{2} /\
         Oracle_1x.sk{1} = B3x_Adv.O_A.sk{2} /\
         Oracle_1x.k2{1}.`1 = B3x_Adv.O_A.ks2{2} /\
         Oracle_1x.k2{1}.`2 = O_MAC.k{2} /\
         Oracle_1x.k1{1} = B3x_Adv.O_A.k1{2} /\
         Oracle_1x.qs{1} = B3x_Adv.O_A.qs{2} /\
         O_MAC.mstar{2} = (Oracle_1x.cstar{1}.`1, Oracle_1x.cstar{1}.`2) /\
         O_MAC.tstar{2} = Oracle_1x.cstar{1}.`4 /\
         O_MAC.initialized{2} /\
         (GhostM.badm{1} => O_MAC.f{2})).
+ by proc; inline *; auto => /> /#.
by auto => /> /#.
qed.

lemma otpx &m :
  Pr[Game_3x(MACS, K1, K2, O3x, A).main(true) @ &m : res]
  = Pr[Game_3x(MACS, K1, K2, O3x, A).main(false) @ &m : res].
proof.
byequiv (_: ={glob A} /\ b{1} = true /\ b{2} = false ==> ={res}) => //.
proc.
swap{1} 18 -9.
swap{2} 18 -8.
seq 8 8 : (={glob A, pk1, sk1, pk2, sk2, k1, c1star, k2, c2star} /\ b{1} /\ !b{2}).
+ by inline *; auto.
seq 3 3 : (={glob A, pk1, sk1, pk2, sk2, c1star, k1, c2star, km2} /\ b{1} /\ !b{2} /\
           kunif{1} = ks2{2} + k1{2}.`1).
+ rnd; rnd; rnd (fun (x : KEMkeys_t) => x + k1{2}.`1) (fun (x : KEMkeys_t) => x + k1{2}.`1).
  auto.
  by move=> &1 &2 /> *; smt(addpK).
call (_: Oracle_3x.sk{1} = Oracle_3x.sk{2} /\ Oracle_3x.cstar{1} = Oracle_3x.cstar{2} /\
         Oracle_3x.k1{1} = Oracle_3x.k1{2} /\ Oracle_3x.k2{1}.`2 = Oracle_3x.k2{2}.`2 /\
         Oracle_3x.qs{1} = Oracle_3x.qs{2}).
+ by proc; inline *; auto => /> /#.
by inline *; auto => /> *; smt(addpA addpC addpK).
qed.

local lemma hop2x (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  `| Pr[Game_1(MACS, K1, K2, O1x, A).main(bsel) @ &m : res]
   - Pr[Game_2x(MACS, K1, K2, O2x, A).main(bsel) @ &m : res] |
  <= `| Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2).main(true) @ &m : res]
      - Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2).main(false) @ &m : res] |.
proof.
move=> Bs_spec.
rewrite -(hop2h1x bsel &m Bs_spec) -(hop2h2x bsel &m Bs_spec).
smt().
qed.

local lemma hop3x (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  `| Pr[Game_2x(MACS, K1, K2, O2x, A).main(bsel) @ &m : res]
   - Pr[Game_3x(MACS, K1, K2, O3x, A).main(bsel) @ &m : res] |
  <= Pr[Exp_OT_SUF_CMA_M(MACS, B3x).run() @ &m : res].
proof.
move=> Bs_spec.
have h1 := hop3h1x bsel &m.
have h2 := hop3h2x bsel &m Bs_spec.
smt().
qed.

lemma chainx (bsel : bool) &m :
  phoare[Bs.get : true ==> res = bsel] = 1%r =>
  `| Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(bsel) @ &m : res]
   - Pr[Game_3x(MACS, K1, K2, O3x, A).main(bsel) @ &m : res] |
  <= Pr[KEM1.Correctness(K1).main() @ &m : !res]
   + Pr[KEM2.Correctness(K2).main() @ &m : !res]
   + `| Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2).main(true) @ &m : res]
      - Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2).main(false) @ &m : res] |
   + Pr[Exp_OT_SUF_CMA_M(MACS, B3x).run() @ &m : res].
proof.
move=> Bs_spec.
have h0 := startinglemma bsel &m.
have h1 := hop1x bsel &m.
have h2 := hop2x bsel &m Bs_spec.
have h3 := hop3x bsel &m Bs_spec.
smt().
qed.

end section Proof.

(* ==================================================================== *)
(*  Lemma 1, Lemma 2 and Theorem 1.                                     *)
(*                                                                      *)
(*  Both game hops that are justified by a reduction have to be paid    *)
(*  for in both worlds of the IND-CCA game, whence two reduction        *)
(*  adversaries per assumption and the factor two on the correctness    *)
(*  errors; see README.md.                                              *)
(* ==================================================================== *)
section Theorem.

declare module A <: CKEMIND.Adv_INDCCA { -CKEM.O_CCA2_Default, -KEM1.O_CCA2_Default, -KEM2.O_CCA2_Default,
  -Oracle_0, -Oracle_1h1, -Oracle_1, -Oracle_3, -Oracle_1x, -Oracle_3x,
  -GhostBad, -GhostM, -O_MAC, -B1_Adv, -B3_Adv, -B2_Adv, -B3x_Adv }.

declare axiom A_ll (O <: CKEM.Oracles_CCA{-A}) :
  islossless O.decaps => islossless A(O).distinguish.

(* the four reduction adversaries of Lemma 1 *)
module B1T = B1_Adv(BitTrue, A, K2, MACS).
module B1F = B1_Adv(BitFalse, A, K2, MACS).
module B3T = B3_Adv(BitTrue, A, K1, K2, MACS).
module B3F = B3_Adv(BitFalse, A, K1, K2, MACS).

(* the four reduction adversaries of Lemma 2 *)
module B2T = B2_Adv(BitTrue, A, K1, MACS).
module B2F = B2_Adv(BitFalse, A, K1, MACS).
module B3xT = B3x_Adv(BitTrue, A, K1, K2, MACS).
module B3xF = B3x_Adv(BitFalse, A, K1, K2, MACS).

local lemma bt_ll : islossless BitTrue.get.
proof. by proc; auto. qed.

local lemma bf_ll : islossless BitFalse.get.
proof. by proc; auto. qed.

local lemma bt_sp : phoare[BitTrue.get : true ==> res = true] = 1%r.
proof. by proc; auto. qed.

local lemma bf_sp : phoare[BitFalse.get : true ==> res = false] = 1%r.
proof. by proc; auto. qed.

(* ---- Lemma 1: the XtM combiner is secure if KEM1 is ---- *)
lemma xtm_lemma1 &m :
  `| Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(true) @ &m : res]
   - Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(false) @ &m : res] |
  <= 2%r * Pr[KEM1.Correctness(K1).main() @ &m : !res]
   + 2%r * Pr[KEM2.Correctness(K2).main() @ &m : !res]
   + ( `| Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1T).main(true) @ &m : res]
        - Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1T).main(false) @ &m : res] |
     + `| Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1F).main(true) @ &m : res]
        - Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1F).main(false) @ &m : res] |
     + Pr[Exp_OT_SUF_CMA_M(MACS, B3T).run() @ &m : res]
     + Pr[Exp_OT_SUF_CMA_M(MACS, B3F).run() @ &m : res] ).
proof.
have hT := chain A A_ll BitTrue bt_ll true &m bt_sp.
have hF := chain A A_ll BitFalse bf_ll false &m bf_sp.
have ho := otp A A_ll BitTrue bt_ll &m.
smt().
qed.

(* ---- Lemma 2: the XtM combiner is secure if KEM2 is ---- *)
lemma xtm_lemma2 &m :
  `| Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(true) @ &m : res]
   - Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(false) @ &m : res] |
  <= 2%r * Pr[KEM1.Correctness(K1).main() @ &m : !res]
   + 2%r * Pr[KEM2.Correctness(K2).main() @ &m : !res]
   + ( `| Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2T).main(true) @ &m : res]
        - Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2T).main(false) @ &m : res] |
     + `| Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2F).main(true) @ &m : res]
        - Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2F).main(false) @ &m : res] |
     + Pr[Exp_OT_SUF_CMA_M(MACS, B3xT).run() @ &m : res]
     + Pr[Exp_OT_SUF_CMA_M(MACS, B3xF).run() @ &m : res] ).
proof.
have hT := chainx A A_ll BitTrue bt_ll true &m bt_sp.
have hF := chainx A A_ll BitFalse bf_ll false &m bf_sp.
have ho := otpx A A_ll BitTrue bt_ll &m.
smt().
qed.

(* ---- Theorem 1 ---- *)
lemma xtm_theorem1 &m :
  `| Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(true) @ &m : res]
   - Pr[CKEMIND.IND_CCA_P(S, CKEM.O_CCA2_Default, A).main(false) @ &m : res] |
  <= 2%r * Pr[KEM1.Correctness(K1).main() @ &m : !res]
   + 2%r * Pr[KEM2.Correctness(K2).main() @ &m : !res]
   + rmin
       ( `| Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1T).main(true) @ &m : res]
          - Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1T).main(false) @ &m : res] |
       + `| Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1F).main(true) @ &m : res]
          - Pr[KEM1IND.IND_CCA_P(K1, KEM1.O_CCA2_Default, B1F).main(false) @ &m : res] |
       + Pr[Exp_OT_SUF_CMA_M(MACS, B3T).run() @ &m : res]
       + Pr[Exp_OT_SUF_CMA_M(MACS, B3F).run() @ &m : res] )
       ( `| Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2T).main(true) @ &m : res]
          - Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2T).main(false) @ &m : res] |
       + `| Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2F).main(true) @ &m : res]
          - Pr[KEM2IND.IND_CCA_P(K2, KEM2.O_CCA2_Default, B2F).main(false) @ &m : res] |
       + Pr[Exp_OT_SUF_CMA_M(MACS, B3xT).run() @ &m : res]
       + Pr[Exp_OT_SUF_CMA_M(MACS, B3xF).run() @ &m : res] ).
proof.
have h1 := xtm_lemma1 &m.
have h2 := xtm_lemma2 &m.
rewrite /rmin; smt().
qed.

end section Theorem.

print xtm_lemma1.
print xtm_lemma2.
print xtm_theorem1.
