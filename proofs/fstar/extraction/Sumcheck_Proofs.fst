module Sumcheck_Proofs

#set-options "--fuel 0 --ifuel 1 --z3rlimit 60"

open FStar.Mul
open FStar.Math.Lemmas
open Core_models
open Sumcheck.Field
open Sumcheck.Prover
open Sumcheck.Verifier
open Sumcheck.Protocol

(*
   ============================================================
   Machine-checked proofs for the sum-check protocol.
   ============================================================

     Part I    Field arithmetic in F_P
       1.1  Closure
       1.2  Identities and absorption
       1.3  Correctness against the modular spec
       1.4  Commutativity and associativity
       1.5  Distributivity
       1.6  Cancellation and rearrangement
       1.7  Primality of P (axiom)
       1.8  Multiplicative cancellation
     Part II   Linear polynomials over F_P
     Part III  Schwartz-Zippel and per-round soundness
       3.1  Schwartz-Zippel for linear polynomials
       3.2  Round-message polynomials
       3.3  Per-round soundness (the headline theorem)
     Part IV   Verifier interface
       4.1  VerifyResult basics
       4.2  check_final specification
       4.3  check_round rejection lemmas
*)


(* ============================================================
   PART I — FIELD ARITHMETIC IN F_P

   field_add, field_sub, field_mul
   ============================================================ *)

(* ---- Section 1.1: closure under arithmetic ---- *)

let field_add_lt_P (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P)
            (ensures v (field_add a b) < v v_P)
  = ()

let field_sub_lt_P (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P)
            (ensures v (field_sub a b) < v v_P)
  = ()

(* ---- Section 1.2: identities and absorption ---- *)

let field_add_zero_left (a: u64)
    : Lemma (requires v a < v v_P)
            (ensures field_add (mk_u64 0) a == a)
  = ()

let field_add_zero_right (a: u64)
    : Lemma (requires v a < v v_P)
            (ensures field_add a (mk_u64 0) == a)
  = ()

let field_sub_self (a: u64)
    : Lemma (requires v a < v v_P)
            (ensures field_sub a a == mk_u64 0)
  = ()

let field_mul_zero_right (a: u64)
    : Lemma (requires v a < v v_P)
            (ensures field_mul a (mk_u64 0) == mk_u64 0)
  = ()

(* ---- Section 1.3: correctness against the modular spec ---- *)

let field_add_correct (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P)
            (ensures v (field_add a b) == (v a + v b) % v v_P)
  = ()

let field_sub_correct (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P)
            (ensures v (field_sub a b) ==
                     ((v a + v v_P) - v b) % v v_P)
  = ()

let field_mul_correct (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P)
            (ensures v (field_mul a b) == (v a * v b) % v v_P)
  = ()

(* ---- Section 1.4: commutativity and associativity ---- *)

let field_add_comm (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P)
            (ensures field_add a b == field_add b a)
  = ()

let field_mul_comm (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P)
            (ensures field_mul a b == field_mul b a)
  = field_mul_correct a b;
    field_mul_correct b a

let field_mul_assoc (a b c: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P /\ v c < v v_P)
            (ensures field_mul (field_mul a b) c ==
                     field_mul a (field_mul b c))
  = field_mul_correct a b;
    field_mul_correct b c;
    field_mul_correct (field_mul a b) c;
    field_mul_correct a (field_mul b c);
    FStar.Math.Lemmas.lemma_mod_mul_distr_l (v a * v b) (v c) (v v_P);
    FStar.Math.Lemmas.lemma_mod_mul_distr_r (v a) (v b * v c) (v v_P)

(* ---- Section 1.5: distributivity ---- *)

(* Distributivity of field_mul over field_sub. *)
let field_mul_distr_sub (a x y: u64)
    : Lemma (requires v a < v v_P /\ v x < v v_P /\ v y < v v_P)
            (ensures field_mul a (field_sub x y) ==
                     field_sub (field_mul a x) (field_mul a y))
  = let open FStar.Math.Lemmas in
    field_sub_correct x y;
    field_sub_lt_P x y;
    field_mul_correct a (field_sub x y);
    field_mul_correct a x;
    field_mul_correct a y;
    field_sub_correct (field_mul a x) (field_mul a y);
    lemma_mod_mul_distr_r (v a) (v x + v v_P - v y) (v v_P);
    lemma_mod_add_distr (v v_P - (v a * v y) % v v_P) (v a * v x) (v v_P);
    lemma_mod_sub_distr (v a * v x + v v_P) (v a * v y) (v v_P);
    lemma_mod_plus (v a * v x - v a * v y) (v a) (v v_P);
    lemma_mod_plus (v a * v x - v a * v y) 1 (v v_P)

(* Left form, derived from the right form by commutativity. *)
let field_mul_distr_sub_l (a b c: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P /\ v c < v v_P)
            (ensures field_mul (field_sub a b) c ==
                     field_sub (field_mul a c) (field_mul b c))
  = field_sub_lt_P a b;
    field_mul_comm (field_sub a b) c;
    field_mul_distr_sub c a b;
    field_mul_comm c a;
    field_mul_comm c b

(* ---- Section 1.6: cancellation and rearrangement ---- *)

(* field_sub a b is zero iff a == b. *)
let field_sub_eq_zero_iff (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P)
            (ensures (field_sub a b == mk_u64 0) <==> (a == b))
  = field_sub_correct a b

(* Additive cancellation *)
let field_add_cancel_left (a b c: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P /\ v c < v v_P /\
                      field_add a b == field_add a c)
            (ensures b == c)
  = field_add_correct a b;
    field_add_correct a c

(* Right-injectivity of subtraction.  If a - c == b - c then a == b. *)
let fsub_right_inj (a b c: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P /\ v c < v v_P /\
                      field_sub a c == field_sub b c)
            (ensures a == b)
  = field_sub_correct a c;
    field_sub_correct b c

(* Rearrangement.  If a + x == b + y in F_P, then a - b == y - x.*)
let add_eq_to_sub_eq (a x b y: u64)
    : Lemma (requires v a < v v_P /\ v x < v v_P /\
                      v b < v v_P /\ v y < v v_P /\
                      field_add a x == field_add b y)
            (ensures field_sub a b == field_sub y x)
  = field_add_correct a x;
    field_add_correct b y;
    field_sub_correct a b;
    field_sub_correct y x;
    FStar.Math.Lemmas.lemma_mod_plus (v a - v b) 1 (v v_P);
    FStar.Math.Lemmas.lemma_mod_plus (v y - v x) 1 (v v_P)

(* ---- Section 1.7: primality of P ---- *)

assume val v_P_is_prime : unit ->
    Lemma (FStar.Math.Euclid.is_prime (v v_P))

(* ---- Section 1.8: multiplicative cancellation ---- *)

(* No zero divisors in F_P.  Derived from primality via Euclid's lemma. *)
let fmul_no_zero_divisors (a b: u64)
    : Lemma (requires v a < v v_P /\ v b < v v_P /\
                      field_mul a b == mk_u64 0)
            (ensures a == mk_u64 0 \/ b == mk_u64 0)
  = field_mul_correct a b;
    v_P_is_prime ();
    FStar.Math.Euclid.euclid_prime (v v_P) (v a) (v b);
    FStar.Math.Lemmas.small_mod (v a) (v v_P);
    FStar.Math.Lemmas.small_mod (v b) (v v_P)

(* Left multiplicative cancellation. *)
let fmul_cancel_left (a x y: u64)
    : Lemma (requires v a < v v_P /\ v x < v v_P /\ v y < v v_P /\
                      a <> mk_u64 0 /\
                      field_mul a x == field_mul a y)
            (ensures x == y)
  = field_mul_distr_sub a x y;
    field_sub_self (field_mul a x);
    field_sub_lt_P x y;
    fmul_no_zero_divisors a (field_sub x y);
    field_sub_eq_zero_iff x y


(* ============================================================
   PART II — LINEAR POLYNOMIALS OVER F_P
   ============================================================ *)

type t_LinPoly = {
  slope: u64;
  intercept: u64;
}

(* Canonical: both components in [0, P). *)
let linpoly_canonical (p: t_LinPoly) : prop =
  v p.slope < v v_P /\ v p.intercept < v v_P

(* Evaluation: p(x) = p.slope * x + p.intercept (mod P). *)
let linEval (p: t_LinPoly) (x: u64)
    : Pure u64
        (requires linpoly_canonical p /\ v x < v v_P)
        (ensures fun r -> v r < v v_P)
  = field_add (field_mul p.slope x) p.intercept

(* Restatement of linEval's post-condition. *)
let linEval_canonical (p: t_LinPoly) (x: u64)
    : Lemma (requires linpoly_canonical p /\ v x < v v_P)
            (ensures v (linEval p x) < v v_P)
  = ()

(* Evaluation at zero recovers the intercept. *)
let linEval_at_zero (p: t_LinPoly)
    : Lemma (requires linpoly_canonical p)
            (ensures linEval p (mk_u64 0) == p.intercept)
  = field_mul_zero_right p.slope;
    field_add_zero_left p.intercept




(* ============================================================
   PART III — SCHWARTZ-ZIPPEL AND PER-ROUND SOUNDNESS
   ============================================================ *)

(* ---- Section 3.1: Schwartz-Zippel for linear polynomials ---- *)

let schwartz_zippel_lin (p q: t_LinPoly) (r1 r2: u64)
    : Lemma (requires linpoly_canonical p /\ linpoly_canonical q /\
                      p <> q /\
                      v r1 < v v_P /\ v r2 < v v_P /\
                      linEval p r1 == linEval q r1 /\
                      linEval p r2 == linEval q r2)
            (ensures r1 == r2)
  = if p.slope = q.slope then begin
      let m = field_mul p.slope r1 in
      assert (linEval p r1 == field_add m p.intercept);
      assert (field_mul q.slope r1 == m);
      assert (linEval q r1 == field_add m q.intercept);
      field_add_cancel_left m p.intercept q.intercept
    end else begin
      let d = field_sub p.slope q.slope in
      field_sub_lt_P p.slope q.slope;
      field_sub_eq_zero_iff p.slope q.slope;
      assert (d <> mk_u64 0);

      add_eq_to_sub_eq
        (field_mul p.slope r1) p.intercept
        (field_mul q.slope r1) q.intercept;
      field_mul_distr_sub_l p.slope q.slope r1;
      assert (field_mul d r1 == field_sub q.intercept p.intercept);

      add_eq_to_sub_eq
        (field_mul p.slope r2) p.intercept
        (field_mul q.slope r2) q.intercept;
      field_mul_distr_sub_l p.slope q.slope r2;
      assert (field_mul d r2 == field_sub q.intercept p.intercept);

      fmul_cancel_left d r1 r2
    end

(* ---- Section 3.2: round-message polynomials ---- *)

let roundMsgPoly (s0 s1: u64)
    : Pure t_LinPoly
        (requires v s0 < v v_P /\ v s1 < v v_P)
        (ensures fun r -> linpoly_canonical r /\ r.intercept == s0)
  = { slope = field_sub s1 s0;
      intercept = s0 }

let roundMsgPoly_canonical (s0 s1: u64)
    : Lemma (requires v s0 < v v_P /\ v s1 < v v_P)
            (ensures linpoly_canonical (roundMsgPoly s0 s1))
  = ()

let lin_eval_2_is_linEval (s0 s1 r: u64)
    : Lemma (requires v s0 < v v_P /\ v s1 < v v_P /\ v r < v v_P)
            (ensures lin_eval_2_ s0 s1 r == linEval (roundMsgPoly s0 s1) r)
  = FStar.Math.Lemmas.small_mod (v s0) (v v_P);
    FStar.Math.Lemmas.small_mod (v s1) (v v_P);
    FStar.Math.Lemmas.small_mod (v r)  (v v_P)

(* Distinct messages give distinct polynomials. *)
let roundMsgPoly_inj (s0 s1 t0 t1: u64)
    : Lemma (requires v s0 < v v_P /\ v s1 < v v_P /\
                      v t0 < v v_P /\ v t1 < v v_P /\
                      (s0 <> t0 \/ s1 <> t1))
            (ensures roundMsgPoly s0 s1 <> roundMsgPoly t0 t1)
  = if s0 = t0 then begin
      assert (s1 <> t1);
      let p = roundMsgPoly s0 s1 in
      let q = roundMsgPoly t0 t1 in
      introduce p == q ==> False
      with hpq. begin
        assert (p.slope == q.slope);
        assert (field_sub s1 s0 == field_sub t1 s0);
        fsub_right_inj s1 t1 s0
      end
    end else ()

(* ---- Section 3.3: per-round soundness  ----  *)

let per_round_soundness_deterministic
      (honest_s0 honest_s1 cheat_s0 cheat_s1: u64)
      (r1 r2: u64)
    : Lemma (requires
              v honest_s0 < v v_P /\ v honest_s1 < v v_P /\
              v cheat_s0 < v v_P /\ v cheat_s1 < v v_P /\
              (honest_s0 <> cheat_s0 \/ honest_s1 <> cheat_s1) /\
              v r1 < v v_P /\ v r2 < v v_P /\
              linEval (roundMsgPoly honest_s0 honest_s1) r1 ==
                linEval (roundMsgPoly cheat_s0 cheat_s1) r1 /\
              linEval (roundMsgPoly honest_s0 honest_s1) r2 ==
                linEval (roundMsgPoly cheat_s0 cheat_s1) r2)
            (ensures r1 == r2)
  = roundMsgPoly_canonical honest_s0 honest_s1;
    roundMsgPoly_canonical cheat_s0 cheat_s1;
    roundMsgPoly_inj honest_s0 honest_s1 cheat_s0 cheat_s1;
    schwartz_zippel_lin
      (roundMsgPoly honest_s0 honest_s1)
      (roundMsgPoly cheat_s0 cheat_s1)
      r1 r2


let per_round_soundness_reduction (h0 h1 c0 c1 r1 r2: u64)
    : Lemma (requires
              v h0 < v v_P /\ v h1 < v v_P /\ v c0 < v v_P /\ v c1 < v v_P /\
              (h0 <> c0 \/ h1 <> c1) /\
              v r1 < v v_P /\ v r2 < v v_P /\
              lin_eval_2_ h0 h1 r1 == lin_eval_2_ c0 c1 r1 /\
              lin_eval_2_ h0 h1 r2 == lin_eval_2_ c0 c1 r2)
            (ensures r1 == r2)
  = lin_eval_2_is_linEval h0 h1 r1;
    lin_eval_2_is_linEval c0 c1 r1;
    lin_eval_2_is_linEval h0 h1 r2;
    lin_eval_2_is_linEval c0 c1 r2;
    per_round_soundness_deterministic h0 h1 c0 c1 r1 r2


(* ============================================================
   PART IV — VERIFIER INTERFACE
   ============================================================ *)

(* ---- Section 4.1: VerifyResult basics ---- *)

let verifyResult_cases (r: t_VerifyResult)
    : Lemma (r == VerifyResult_Ok \/ r == VerifyResult_Err)
  = match r with
    | VerifyResult_Ok -> ()
    | VerifyResult_Err -> ()

let verifyResult_ok_ne_err () : Lemma (VerifyResult_Ok =!= VerifyResult_Err) = ()

(* ---- Section 4.2: check_final specification ---- *)

let final_check_spec (claim oracle: u64) : bool = claim =. oracle

let final_check_spec_iff (claim oracle: u64)
    : Lemma (final_check_spec claim oracle == (claim =. oracle))
  = ()

let check_final_ok_of_eq (v: t_Verifier) (claim: u64)
    : Lemma (impl_Verifier__check_final v claim claim == VerifyResult_Ok)
  = ()

let check_final_err_of_ne (v: t_Verifier) (claim oracle: u64)
    : Lemma (requires claim <> oracle)
            (ensures impl_Verifier__check_final v claim oracle == VerifyResult_Err)
  = ()

let check_final_implements_spec (v: t_Verifier) (claim oracle: u64)
    : Lemma ((impl_Verifier__check_final v claim oracle == VerifyResult_Ok)
              <==> (claim == oracle))
  = ()

(* ---- Section 4.3: check_round rejection lemmas ---- *)

let check_round_rejects_wrong_length (degree: usize) (msg: t_RoundMessage) (current_claim r: u64)
    : Lemma (requires
              degree >=. mk_usize 1 /\
              degree <. (Core_models.Num.impl_usize__MAX -! mk_usize 1 <: usize) /\
              v (Alloc.Vec.impl_1__len #u64 #Alloc.Alloc.t_Global msg.f_evals)
              <> v degree + 1)
            (ensures
              check_round_impl degree msg current_claim r ==
              Core_models.Result.Result_Err VerifyResult_Err)
  = ()

let check_pair_rejects_noncanonical (s0 s1 current_claim r: u64)
    : Lemma (requires s0 >=. v_P || s1 >=. v_P)
            (ensures check_pair s0 s1 current_claim r ==
                     Core_models.Result.Result_Err VerifyResult_Err)
  = ()

let check_pair_rejects_bad_sum (s0 s1 current_claim r: u64)
    : Lemma (requires s0 <. v_P /\ s1 <. v_P /\
                      field_add s0 s1 <>. current_claim)
            (ensures check_pair s0 s1 current_claim r ==
                     Core_models.Result.Result_Err VerifyResult_Err)
  = ()

let check_pair_accepts (s0 s1 current_claim r: u64)
    : Lemma (requires s0 <. v_P /\ s1 <. v_P /\
                      field_add s0 s1 == current_claim)
            (ensures check_pair s0 s1 current_claim r ==
                     Core_models.Result.Result_Ok (lin_eval_2_ s0 s1 r))
  = ()
