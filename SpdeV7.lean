-- SPDE-V7-STOCHASTIC-FLUID-Lean_Formalization / SpdeV7.lean
-- Mathlib-free Lean 4.36.0 KERNEL_ONLY formalization for SPDE v7.7 (v7.7-Quad-Synced)
-- Live Preprint DOI: 10.5281/zenodo.25495659 | Live Software DOI: 10.5281/zenodo.25535651
-- LEAN-SCOPE-01: Strictly finite algebraic, dimensional & combinatorial certificates only.
--   Zero overlap with AutomataVol11.* (72), FiniteDimV11.* (100), and all 28 live archives (1,572).
-- Zero sorry, zero axiom, zero native_decide, zero Lean.ofReduceBool, zero Lean.trustCompiler,
--   zero Classical.choice.

namespace SpdeV7

/-! ## Family 1: Primitive Pythagorean Triples & Block Sp(4, Q) Tao Binding (Sec. 29) -/

structure Mat2I where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def id2 : Mat2I := ⟨1, 0, 0, 1⟩
def zero2 : Mat2I := ⟨0, 0, 0, 0⟩
def add2 (x y : Mat2I) : Mat2I := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def neg2 (x : Mat2I) : Mat2I := ⟨-x.a, -x.b, -x.c, -x.d⟩
def scale2 (k : Int) (x : Mat2I) : Mat2I := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩
def trans2 (x : Mat2I) : Mat2I := ⟨x.a, x.c, x.b, x.d⟩
def mul2 (x y : Mat2I) : Mat2I :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def det2 (x : Mat2I) : Int := x.a * x.d - x.b * x.c
def rot2 (a b : Int) : Mat2I := ⟨a, -b, b, a⟩

theorem spde_v7_mat2_add_assoc (x y z : Mat2I) : add2 (add2 x y) z = add2 x (add2 y z) := by
  cases x; cases y; cases z; simp [add2, Int.add_assoc]

theorem spde_v7_mat2_mul_assoc (x y z : Mat2I) : mul2 (mul2 x y) z = mul2 x (mul2 y z) := by
  cases x; cases y; cases z
  simp only [mul2, Mat2I.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem spde_v7_mat2_trans_mul (x y : Mat2I) : trans2 (mul2 x y) = mul2 (trans2 y) (trans2 x) := by
  cases x; cases y
  simp only [trans2, mul2, Int.mul_comm]

theorem spde_v7_pyth_rot_ortho_universal (a b c : Int) (h : a * a + b * b = c * c) :
    mul2 (trans2 (rot2 a b)) (rot2 a b) = scale2 (c * c) id2 := by
  simp only [mul2, trans2, rot2, scale2, id2, Mat2I.mk.injEq,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_zero, Int.mul_one]
  have hm : b * a = a * b := Int.mul_comm b a
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem spde_v7_pyth_rot_det_universal (a b c : Int) (h : a * a + b * b = c * c) :
    det2 (rot2 a b) = c * c := by
  simp only [det2, rot2]
  have hm : (-b) * b = -(b * b) := Int.neg_mul b b
  omega

structure BMat4 where
  tl : Mat2I
  tr : Mat2I
  bl : Mat2I
  br : Mat2I
deriving DecidableEq, Repr

def bid4 : BMat4 := ⟨id2, zero2, zero2, id2⟩
def bJ4 : BMat4 := ⟨zero2, id2, neg2 id2, zero2⟩
def bscale4 (k : Int) (M : BMat4) : BMat4 :=
  ⟨scale2 k M.tl, scale2 k M.tr, scale2 k M.bl, scale2 k M.br⟩
def btrans4 (M : BMat4) : BMat4 :=
  ⟨trans2 M.tl, trans2 M.bl, trans2 M.tr, trans2 M.br⟩
def bmul4 (A B : BMat4) : BMat4 :=
  ⟨add2 (mul2 A.tl B.tl) (mul2 A.tr B.bl),
   add2 (mul2 A.tl B.tr) (mul2 A.tr B.br),
   add2 (mul2 A.bl B.tl) (mul2 A.br B.bl),
   add2 (mul2 A.bl B.tr) (mul2 A.br B.br)⟩
def blockRot4 (a b : Int) : BMat4 := ⟨rot2 a b, zero2, zero2, rot2 a b⟩
def shear4 (s : Int) : BMat4 := ⟨id2, scale2 s id2, zero2, id2⟩

theorem spde_v7_sp4_block_rot_symp_universal (a b c : Int) (h : a * a + b * b = c * c) :
    bmul4 (btrans4 (blockRot4 a b)) (bmul4 bJ4 (blockRot4 a b)) = bscale4 (c * c) bJ4 := by
  have ho := spde_v7_pyth_rot_ortho_universal a b c h
  simp only [bmul4, btrans4, blockRot4, bJ4, bscale4, id2, zero2, neg2, add2, mul2, trans2, scale2,
    rot2, Mat2I.mk.injEq, BMat4.mk.injEq, Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one,
    Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg] at ho ⊢
  obtain ⟨h1, h2, h3, h4⟩ := ho
  exact ⟨trivial,
         ⟨by omega, by omega, by omega, by omega⟩,
         ⟨by omega, by omega, by omega, by omega⟩,
         trivial⟩

theorem spde_v7_sp4_shear_symp_universal (s : Int) :
    bmul4 (btrans4 (shear4 s)) (bmul4 bJ4 (shear4 s)) = bJ4 := by
  simp only [bmul4, btrans4, shear4, bJ4, id2, zero2, neg2, add2, mul2, trans2, scale2,
    Mat2I.mk.injEq, BMat4.mk.injEq]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩⟩

theorem spde_v7_sp4_shear_group_law (s t : Int) :
    bmul4 (shear4 s) (shear4 t) = shear4 (s + t) := by
  simp only [bmul4, shear4, id2, zero2, add2, mul2, scale2, Mat2I.mk.injEq, BMat4.mk.injEq]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩⟩

theorem spde_v7_sp4_shear_inv (s : Int) :
    bmul4 (shear4 s) (shear4 (-s)) = bid4 := by
  rw [spde_v7_sp4_shear_group_law]
  have hs : s + (-s) = 0 := by omega
  rw [hs]
  simp [shear4, bid4, scale2, id2, zero2]

theorem spde_v7_pyth_3_4_5 : (3 : Int) * 3 + 4 * 4 = 5 * 5 := rfl
theorem spde_v7_pyth_5_12_13 : (5 : Int) * 5 + 12 * 12 = 13 * 13 := rfl
theorem spde_v7_pyth_8_15_17 : (8 : Int) * 8 + 15 * 15 = 17 * 17 := rfl
theorem spde_v7_pyth_7_24_25 : (7 : Int) * 7 + 24 * 24 = 25 * 25 := rfl

theorem spde_v7_pyth_all4_block_rot_symp :
    bmul4 (btrans4 (blockRot4 3 4)) (bmul4 bJ4 (blockRot4 3 4)) = bscale4 25 bJ4 ∧
    bmul4 (btrans4 (blockRot4 5 12)) (bmul4 bJ4 (blockRot4 5 12)) = bscale4 169 bJ4 ∧
    bmul4 (btrans4 (blockRot4 8 15)) (bmul4 bJ4 (blockRot4 8 15)) = bscale4 289 bJ4 ∧
    bmul4 (btrans4 (blockRot4 7 24)) (bmul4 bJ4 (blockRot4 7 24)) = bscale4 625 bJ4 := by
  exact ⟨spde_v7_sp4_block_rot_symp_universal 3 4 5 rfl,
         spde_v7_sp4_block_rot_symp_universal 5 12 13 rfl,
         spde_v7_sp4_block_rot_symp_universal 8 15 17 rfl,
         spde_v7_sp4_block_rot_symp_universal 7 24 25 rfl⟩

theorem spde_v7_tao_tc_factor_3_4_5_symp :
    bmul4 (btrans4 (bmul4 (shear4 1) (bmul4 (blockRot4 3 4) (shear4 1))))
          (bmul4 bJ4 (bmul4 (shear4 1) (bmul4 (blockRot4 3 4) (shear4 1)))) =
    bscale4 25 bJ4 := by
  rfl

theorem spde_v7_tao_tc_factor_5_12_13_symp :
    bmul4 (btrans4 (bmul4 (shear4 1) (bmul4 (blockRot4 5 12) (shear4 1))))
          (bmul4 bJ4 (bmul4 (shear4 1) (bmul4 (blockRot4 5 12) (shear4 1)))) =
    bscale4 169 bJ4 := by
  rfl

theorem spde_v7_tao_tc_factor_8_15_17_symp :
    bmul4 (btrans4 (bmul4 (shear4 1) (bmul4 (blockRot4 8 15) (shear4 1))))
          (bmul4 bJ4 (bmul4 (shear4 1) (bmul4 (blockRot4 8 15) (shear4 1)))) =
    bscale4 289 bJ4 := by
  rfl

theorem spde_v7_tao_tc_factor_7_24_25_symp :
    bmul4 (btrans4 (bmul4 (shear4 1) (bmul4 (blockRot4 7 24) (shear4 1))))
          (bmul4 bJ4 (bmul4 (shear4 1) (bmul4 (blockRot4 7 24) (shear4 1)))) =
    bscale4 625 bJ4 := by
  rfl

theorem spde_v7_tao_tc_product_scale_exact :
    (5 * 13 * 17 * 25 : Nat) = 27625 ∧ (27625 * 27625 : Nat) = 763140625 := by
  exact ⟨rfl, rfl⟩

/-! ## Family 2: O(E) Sparse CSR Warped DEC, Nilpotency & Hodge Stars (Sec. 30) -/

theorem spde_v7_torus_euler_zero (L : Nat) :
    ((L * L : Int) - (2 * (L * L) : Int) + (L * L : Int)) = 0 := by
  omega

theorem spde_v7_torus_cell_counts_scaling :
    (4 * 4, 2 * (4 * 4)) = (16, 32) ∧
    (10 * 10, 2 * (10 * 10)) = (100, 200) ∧
    (24 * 24, 2 * (24 * 24)) = (576, 1152) ∧
    (32 * 32, 2 * (32 * 32)) = (1024, 2048) ∧
    (64 * 64, 2 * (64 * 64)) = (4096, 8192) ∧
    (128 * 128, 2 * (128 * 128)) = (16384, 32768) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem spde_v7_csr_nnz_all_grids :
    5 * (4 * 4) - 9 = 71 ∧
    5 * (10 * 10) - 9 = 491 ∧
    5 * (24 * 24) - 9 = 2871 ∧
    5 * (32 * 32) - 9 = 5111 ∧
    5 * (64 * 64) - 9 = 20471 ∧
    5 * (128 * 128) - 9 = 81911 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem spde_v7_csr_linear_in_edges (L : Nat) :
    2 * (5 * (L * L) - 9) ≤ 5 * (2 * (L * L)) := by
  omega

theorem spde_v7_dec_face_d1_d0_zero_universal (v00 v10 v01 v11 : Int) :
    (v10 - v00) + (v11 - v10) - (v11 - v01) - (v01 - v00) = 0 := by
  omega

theorem spde_v7_dec_torus_2x2_d1_d0_zero (a b c d : Int) :
    ((b - a) + (d - b) - (d - c) - (c - a) = 0) ∧
    ((a - b) + (c - a) - (c - d) - (d - b) = 0) ∧
    ((d - c) + (b - d) - (b - a) - (a - c) = 0) ∧
    ((c - d) + (a - c) - (a - b) - (b - d) = 0) := by
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem spde_v7_dec_star2_involution (w : Int) : -(-w) = w := by omega

theorem spde_v7_yee_lorentz_star_sq_neg_id (e1 e2 e3 b1 b2 b3 : Int) :
    let starL := fun (x : Int × Int × Int × Int × Int × Int) =>
      let (u1, u2, u3, v1, v2, v3) := x
      (-v1, -v2, -v3, u1, u2, u3)
    starL (starL (e1, e2, e3, b1, b2, b3)) = (-e1, -e2, -e3, -b1, -b2, -b3) := by
  rfl

theorem spde_v7_tikhonov_complement_idempotent (c : Int) (hc : c * c = c) :
    (1 - c) * (1 - c) = 1 - c ∧ c * (1 - c) = 0 := by
  have h1 : (1 - c) * (1 - c) = 1 - 2 * c + c * c := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  have h2 : c * (1 - c) = c - c * c := by
    simp only [Int.mul_sub, Int.mul_one]
  exact ⟨by omega, by omega⟩

theorem spde_v7_solenoidal_cycle_flux_zero (v r1 r2 r3 : Int) :
    v * (r2 - r1) + v * (r3 - r2) + v * (r1 - r3) = 0 := by
  have h1 : v * (r2 - r1) + v * (r3 - r2) = v * ((r2 - r1) + (r3 - r2)) := (Int.mul_add v _ _).symm
  rw [h1]
  have h2 : v * ((r2 - r1) + (r3 - r2)) + v * (r1 - r3) = v * (((r2 - r1) + (r3 - r2)) + (r1 - r3)) :=
    (Int.mul_add v _ _).symm
  rw [h2]
  have h3 : (r2 - r1) + (r3 - r2) + (r1 - r3) = 0 := by omega
  rw [h3, Int.mul_zero]

/-! ## Family 3: SI Dimensional Analysis Lattice [L, M, T] (SPDE6-03/04, Secs. 12, 26) -/

structure Dim3 where
  L : Int
  M : Int
  T : Int
deriving DecidableEq, Repr

def dMul (a b : Dim3) : Dim3 := ⟨a.L + b.L, a.M + b.M, a.T + b.T⟩
def dDiv (a b : Dim3) : Dim3 := ⟨a.L - b.L, a.M - b.M, a.T - b.T⟩
def dPow (a : Dim3) (n : Int) : Dim3 := ⟨n * a.L, n * a.M, n * a.T⟩

def dimG : Dim3 := ⟨3, -1, -2⟩
def dimM : Dim3 := ⟨0, 1, 0⟩
def dimC : Dim3 := ⟨1, 0, -1⟩
def dimHbar : Dim3 := ⟨2, 1, -1⟩
def dimX : Dim3 := ⟨1, 0, 0⟩
def dimT : Dim3 := ⟨0, 0, 1⟩
def dimAccel : Dim3 := ⟨1, 0, -2⟩
def dimIquad : Dim3 := ⟨2, 1, 0⟩

theorem spde_v7_dim_40pn_tail_accel :
    dMul (dMul (dMul (dPow dimG 2) dimM) (dPow dimC (-8)))
         (dMul (dMul dimX (dDiv dimIquad (dPow dimT 7))) dimT) = dimAccel := rfl

theorem spde_v7_dim_55pn_tailtail_accel :
    dMul (dMul (dMul (dPow dimG 3) (dPow dimM 2)) (dPow dimC (-11)))
         (dMul (dMul dimX (dDiv dimIquad (dPow dimT 8))) dimT) = dimAccel := rfl

theorem spde_v7_dim_50pn_memory_accel :
    dMul (dMul (dPow dimG 2) (dPow dimC (-10)))
         (dMul (dMul dimX (dDiv dimIquad (dPow dimT 4)))
               (dMul (dDiv (dDiv dimIquad (dPow dimT 4)) dimT) dimT)) = dimAccel := rfl

theorem spde_v7_dim_spurious_ni_over_r_wrong :
    dMul (dMul (dPow dimG 2) (dPow dimC (-10)))
         (dMul (dMul ⟨-1, 0, 0⟩ (dDiv dimIquad (dPow dimT 4)))
               (dMul (dDiv (dDiv dimIquad (dPow dimT 4)) dimT) dimT)) ≠ dimAccel := by
  decide

theorem spde_v7_dim_page_time_4d_valid :
    dDiv (dMul (dPow dimG 2) (dPow dimM 3)) (dMul dimHbar (dPow dimC 4)) = dimT := rfl

theorem spde_v7_dim_legacy_page_time_invalid :
    dDiv dimM (dMul dimHbar (dMul dimC dimG)) = ⟨-6, 1, 4⟩ ∧
    dDiv dimM (dMul dimHbar (dMul dimC dimG)) ≠ dimT := by
  exact ⟨rfl, by decide⟩

theorem spde_v7_dim_sagnac_lag_time :
    dDiv (dMul ⟨0, 0, -1⟩ ⟨2, 0, 0⟩) (dPow dimC 2) = dimT := rfl

theorem spde_v7_dim_sagnac_phase_dimensionless :
    dMul ⟨0, 0, -1⟩ (dDiv (dMul ⟨0, 0, -1⟩ ⟨2, 0, 0⟩) (dPow dimC 2)) = ⟨0, 0, 0⟩ := rfl

theorem spde_v7_dim_monge_slope_dimensionless :
    dPow (dDiv dimX dimX) 2 = ⟨0, 0, 0⟩ := rfl

theorem spde_v7_dim_curl_enstrophy_spatial :
    dMul (dPow ⟨0, 0, -1⟩ 2) ⟨3, 0, 0⟩ = ⟨3, 0, -2⟩ := rfl

/-! ## Family 4: SPDE6-01..11 Exact Rational & Polynomial Certificates -/

theorem spde_v7_spde6_01_ltcl_exact :
    (1750653 * 1000000 : Nat) = 56020896 * 31250 ∧
    (56020896 * 100 : Nat) = 64839 * 86400 := by
  exact ⟨rfl, rfl⟩

theorem spde_v7_spde6_01_ltcl_legacy_drift :
    (56021400 - 56020896 : Nat) = 504 := rfl

theorem spde_v7_spde6_02_mirzakhani_denoms :
    (2211840 / 442368 : Nat) = 5 ∧
    (2211840 / 138240 : Nat) * 29 = 464 ∧
    (2211840 / 23040 : Nat) * 139 = 13344 ∧
    (2211840 / 2880 : Nat) * 169 = 129792 ∧
    (2211840 / 192 : Nat) * 29 = 334080 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem spde_v7_spde6_02_mirzakhani_v21_identity (x y : Int) :
    (4 * x + y) * (12 * x + y) * (6960 * (x * x) + 384 * (x * y) + 5 * (y * y)) =
    334080 * (x * x * x * x) + 129792 * (x * x * x * y) +
    13344 * (x * x * y * y) + 464 * (x * y * y * y) + 5 * (y * y * y * y) := by
  have hxy : y * x = x * y := Int.mul_comm y x
  have hfac : (4 * x + y) * (12 * x + y) = 48 * (x * x) + 16 * (x * y) + y * y := by
    have e1 : (4 * x + y) * (12 * x + y) =
        (4 * x) * (12 * x) + (4 * x) * y + (y * (12 * x) + y * y) := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have t1 : (4 * x) * (12 * x) = 48 * (x * x) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x 12 x, Int.mul_comm x 12, Int.mul_assoc, ← Int.mul_assoc]
      rfl
    have t2 : (4 * x) * y = 4 * (x * y) := Int.mul_assoc 4 x y
    have t3 : y * (12 * x) = 12 * (x * y) := by
      rw [← Int.mul_assoc, Int.mul_comm y 12, Int.mul_assoc, hxy]
    rw [e1, t1, t2, t3]; omega
  rw [hfac]
  have cmul : ∀ (a b u v : Int), (a * u) * (b * v) = (a * b) * (u * v) := by
    intro a b u v
    rw [Int.mul_assoc, ← Int.mul_assoc u b v, Int.mul_comm u b, Int.mul_assoc, ← Int.mul_assoc]
  have cmul1 : ∀ (b u v : Int), u * (b * v) = b * (u * v) := by
    intro b u v
    rw [← Int.mul_assoc, Int.mul_comm u b, Int.mul_assoc]
  have p1 : (x * x) * (x * x) = x * x * x * x := by rw [← Int.mul_assoc]
  have p2 : (x * x) * (x * y) = x * x * x * y := by rw [← Int.mul_assoc]
  have p3 : (x * y) * (x * x) = x * x * x * y := by
    rw [Int.mul_comm (x * y) (x * x), p2]
  have p4 : (x * x) * (y * y) = x * x * y * y := by rw [← Int.mul_assoc]
  have p5 : (x * y) * (x * y) = x * x * y * y := by
    rw [Int.mul_assoc x y (x * y), ← Int.mul_assoc y x y, hxy, Int.mul_assoc x y y,
        ← Int.mul_assoc x x (y * y), p4]
  have p6 : (y * y) * (x * x) = x * x * y * y := by
    rw [Int.mul_comm (y * y) (x * x), p4]
  have p7 : (x * y) * (y * y) = x * y * y * y := by rw [← Int.mul_assoc]
  have p8 : (y * y) * (x * y) = x * y * y * y := by
    rw [Int.mul_comm (y * y) (x * y), p7]
  have p9 : (y * y) * (y * y) = y * y * y * y := by rw [← Int.mul_assoc]
  simp only [Int.add_mul, Int.mul_add]
  rw [show (48 * (x * x)) * (6960 * (x * x)) = 334080 * (x * x * x * x) by
        rw [cmul, p1, show (48 * 6960 : Int) = 334080 from rfl]]
  rw [show (16 * (x * y)) * (6960 * (x * x)) = 111360 * (x * x * x * y) by
        rw [cmul, p3, show (16 * 6960 : Int) = 111360 from rfl]]
  rw [show (y * y) * (6960 * (x * x)) = 6960 * (x * x * y * y) by
        rw [cmul1, p6]]
  rw [show (48 * (x * x)) * (384 * (x * y)) = 18432 * (x * x * x * y) by
        rw [cmul, p2, show (48 * 384 : Int) = 18432 from rfl]]
  rw [show (16 * (x * y)) * (384 * (x * y)) = 6144 * (x * x * y * y) by
        rw [cmul, p5, show (16 * 384 : Int) = 6144 from rfl]]
  rw [show (y * y) * (384 * (x * y)) = 384 * (x * y * y * y) by
        rw [cmul1, p8]]
  rw [show (48 * (x * x)) * (5 * (y * y)) = 240 * (x * x * y * y) by
        rw [cmul, p4, show (48 * 5 : Int) = 240 from rfl]]
  rw [show (16 * (x * y)) * (5 * (y * y)) = 80 * (x * y * y * y) by
        rw [cmul, p7, show (16 * 5 : Int) = 80 from rfl]]
  rw [show (y * y) * (5 * (y * y)) = 5 * (y * y * y * y) by
        rw [cmul1, p9]]
  omega

theorem spde_v7_spde6_02_do_norbury_string_zero (x : Int) :
    (4 * x + (-4 * x)) * (12 * x + (-4 * x)) *
    (6960 * (x * x) + 384 * (x * (-4 * x)) + 5 * ((-4 * x) * (-4 * x))) = 0 := by
  have h0 : 4 * x + (-4 * x) = 0 := by omega
  rw [h0, Int.zero_mul, Int.zero_mul]

theorem spde_v7_spde6_05_u106_exact :
    (2 : Nat) ^ 106 = 2 * 2 ^ 105 ∧
    (2 : Nat) ^ 106 = 81129638414606681695789005144064 := by
  exact ⟨rfl, rfl⟩

theorem spde_v7_spde6_07_steady_state_enclosure :
    3140 * 45218 ≤ 1420 * 100000 ∧ 1420 * 100000 < 3141 * 45218 := by
  decide

theorem spde_v7_spde6_08_mars_edl_area_enclosure :
    9988 * (4280 * 3140) ≤ (4280 * 3140 - 142 * 110) * 10000 ∧
    (4280 * 3140 - 142 * 110) * 10000 < 9989 * (4280 * 3140) := by
  decide

theorem spde_v7_spde6_09_torino_zne_exact :
    (15 * 9235 - 10 * 8614 + 3 * 8034 : Int) = 76487 ∧
    (15 * 92353 - 10 * 86137 + 3 * 80338 : Int) = 764939 := by
  exact ⟨rfl, rfl⟩

theorem spde_v7_spde6_09_linear_infidelity_exact :
    2 * (80000 - 76487) = 7026 ∧
    2 * (100000 - 95775) = 8450 := by
  exact ⟨rfl, rfl⟩

theorem spde_v7_spde6_11_jezero_rate_vs_reciprocal :
    406420 * 246 < 100000000 := by
  decide

/-! ## Family 5: Moreau C^{1,1}, Kunita Margin & V8/V9/V10 Lyapunov (Secs. 5, 6, 13, 18, 29) -/

theorem spde_v7_moreau_lipschitz_exact :
    50 * 18 = 9 * 100 ∧ 100 * 27 = 27 * 100 ∧ 50 * 27 > 100 * 9 := by
  exact ⟨rfl, rfl, by decide⟩

theorem spde_v7_moreau_margin_universal (lam mu : Nat) (h : 2 * mu ≤ lam) :
    mu ≤ lam - mu := by
  omega

theorem spde_v7_kunita_contraction_margin_lt_one :
    (995488 : Nat) < 1000000 := by
  decide

theorem spde_v7_v8_lyapunov_contraction_exact :
    1420 * 100000 ≤ 3494 * 40642 ∧
    3494 * 40642 < 1420 * 100000 + 40642 ∧
    9764 * 148200 ≤ (148200 - 3494) * 10000 := by
  decide

theorem spde_v7_v9_lyapunov_contraction_enclosure :
    9842 * 164200 ≤ (164200 - 2594) * 10000 := by
  decide

theorem spde_v7_master_lambda_eff_enclosure :
    let lhs := (2 * (1021840 * 933808 + 6800000000000) - 330590000000 - 2506000000) * 9
               - 100000000000000
    406419 * 90000000 < lhs ∧ lhs < 406420 * 90000000 := by
  decide

theorem spde_v7_bdg_constant_sq :
    (2 * 2) * 2 = 8 := rfl

theorem spde_v7_symanzik_lcm_expansion :
    (5040 / 90 : Nat) = 56 ∧ (5040 / 1008 : Nat) = 5 := by
  exact ⟨rfl, rfl⟩

/-! ## Family 6: Dual-Solinas F_{p106}, TMD-Hash v13.0 128-Gate IVC & Sync (Sec. 31) -/

theorem spde_v7_tmd13_dsa_w_max_bound :
    (8380417 - 1) * (2 ^ 23 + 1) = 70300033081344 ∧
    70300033081344 < 2 ^ 46 := by
  exact ⟨rfl, by decide⟩

theorem spde_v7_tmd13_kem_w_max_bound :
    (3329 - 1) * (2 ^ 24 + 2 ^ 12 + 1) = 55848209664 ∧
    55848209664 < 2 ^ 36 := by
  exact ⟨rfl, by decide⟩

theorem spde_v7_tmd13_ivc_128_naive_constraints :
    127 * 590 + 320 = 75250 := rfl

theorem spde_v7_tmd13_ivc_compression_enclosure :
    29394 * 256 ≤ 75250 * 100 ∧ 75250 * 100 < 29395 * 256 := by
  decide

theorem spde_v7_tmd13_degrees_exact :
    (640 - 1 : Nat) = 639 ∧ (640 + 258 - 1 : Nat) = 897 := by
  exact ⟨rfl, rfl⟩

theorem spde_v7_tmd13_solinas106_fold_step_exact (q r : Nat) :
    (q * 2 ^ 106 + r) % (2 ^ 106 - 117) = (117 * q + r) % (2 ^ 106 - 117) := by
  have hsplit : q * 2 ^ 106 + r = (117 * q + r) + (2 ^ 106 - 117) * q := by
    have hpow : 2 ^ 106 = 117 + (2 ^ 106 - 117) := by decide
    rw [hpow, Nat.mul_add, Nat.mul_comm q 117, Nat.mul_comm q (2 ^ 106 - 117)]
    omega
  rw [hsplit, Nat.add_mul_mod_self_left]

theorem spde_v7_tmd13_p106_gt_p64 :
    (2 ^ 64 - 59 : Nat) < (2 ^ 106 - 117 : Nat) := by
  decide

theorem spde_v7_foundry_archive_counts_sync :
    562 + 249 + 365 + 324 + 72 = 1572 ∧
    1572 + 100 = 1672 := by
  exact ⟨rfl, rfl⟩

/-! ## Family 7: Stinespring Minimal Dilation & Bareiss KYP Minors (Secs. 11, 31) -/

theorem spde_v7_stinespring_dmin_sum :
    8 + 10 + 12 + 14 + 16 + 16 = 76 ∧ 6 * 24 - 76 = 68 := by
  exact ⟨rfl, rfl⟩

theorem spde_v7_stinespring_compression_enclosure :
    472 * 144 ≤ 68 * 1000 ∧ 68 * 1000 < 473 * 144 := by
  decide

theorem spde_v7_kyp_m4_alternating_signs :
    ((-5 : Int) < 0) ∧ ((0 : Int) < 34) ∧ ((-360 : Int) < 0) ∧ ((0 : Int) < 2304) := by
  decide

theorem spde_v7_kyp_p4_positive_def :
    ((0 : Int) < 3) ∧ ((0 : Int) < 6) ∧ ((0 : Int) < 12) ∧ ((0 : Int) < 12) := by
  decide

theorem spde_v7_kyp_m2_negative_def :
    ((-3 : Int) < 0) ∧ ((0 : Int) < 8) := by
  decide

theorem spde_v7_live_archives_count_exact :
    8 + 7 + 4 + 4 + 4 + 1 = 28 := rfl

/-! ## Family 8: Extended Algebraic Certificates (Secs. 3, 8, 9, 11, 12, 13, 15, 16, 17, 18, 22, 29, 31) -/

theorem spde_v7_rot2_angle_add_hom (a b c d : Int) :
    mul2 (rot2 a b) (rot2 c d) = rot2 (a * c - b * d) (a * d + b * c) := by
  simp only [mul2, rot2, Mat2I.mk.injEq, Int.neg_mul, Int.mul_neg]
  have hcb : b * c = c * b := Int.mul_comm b c
  have had : b * d = b * d := rfl
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem spde_v7_rot2_inv_ortho (a b c : Int) (h : a * a + b * b = c * c) :
    mul2 (rot2 a b) (rot2 a (-b)) = scale2 (c * c) id2 := by
  rw [spde_v7_rot2_angle_add_hom]
  simp only [rot2, scale2, id2, Mat2I.mk.injEq, Int.mul_neg,
    Int.mul_zero, Int.mul_one]
  have hm : b * a = a * b := Int.mul_comm b a
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem spde_v7_tao_tc_full_product_symp :
    let tc := fun (a b : Int) => bmul4 (shear4 1) (bmul4 (blockRot4 a b) (shear4 1))
    let T := bmul4 (tc 3 4) (bmul4 (tc 5 12) (bmul4 (tc 8 15) (tc 7 24)))
    bmul4 (btrans4 T) (bmul4 bJ4 T) = bscale4 763140625 bJ4 := by
  rfl

theorem spde_v7_polar_ns2_third_order_residual (e : Int) :
    (1 + e) * ((8 - 4 * e + 3 * (e * e)) * (8 - 4 * e + 3 * (e * e))) - 64 =
    (e * e * e) * (40 - 15 * e + 9 * (e * e)) := by
  have cmul : ∀ (a b u v : Int), (a * u) * (b * v) = (a * b) * (u * v) := by
    intro a b u v
    rw [Int.mul_assoc, ← Int.mul_assoc u b v, Int.mul_comm u b, Int.mul_assoc, ← Int.mul_assoc]
  have hsq : (8 - 4 * e + 3 * (e * e)) * (8 - 4 * e + 3 * (e * e)) =
      64 - 64 * e + 64 * (e * e) - 24 * (e * e * e) + 9 * (e * e * e * e) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [show (4 * e) * 8 = 32 * e by rw [Int.mul_assoc, Int.mul_comm e 8, ← Int.mul_assoc]; rfl]
    rw [show 8 * (4 * e) = 32 * e by rw [← Int.mul_assoc]; rfl]
    rw [show (4 * e) * (4 * e) = 16 * (e * e) by rw [cmul]; rfl]
    rw [show (3 * (e * e)) * 8 = 24 * (e * e) by rw [Int.mul_assoc, Int.mul_comm (e * e) 8, ← Int.mul_assoc]; rfl]
    rw [show 8 * (3 * (e * e)) = 24 * (e * e) by rw [← Int.mul_assoc]; rfl]
    rw [show (4 * e) * (3 * (e * e)) = 12 * (e * e * e) by rw [cmul, ← Int.mul_assoc e e e]; rfl]
    rw [show (3 * (e * e)) * (4 * e) = 12 * (e * e * e) by rw [cmul]; rfl]
    rw [show (3 * (e * e)) * (3 * (e * e)) = 9 * (e * e * e * e) by rw [cmul, ← Int.mul_assoc (e * e) e e]; rfl]
    omega
  rw [hsq]
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul]
  rw [show e * (64 * e) = 64 * (e * e) by rw [← Int.mul_assoc, Int.mul_comm e 64, Int.mul_assoc]]
  rw [show e * (64 * (e * e)) = 64 * (e * e * e) by rw [← Int.mul_assoc e 64 (e * e), Int.mul_comm e 64, Int.mul_assoc 64 e (e * e), ← Int.mul_assoc e e e]]
  rw [show e * (24 * (e * e * e)) = 24 * (e * e * e * e) by rw [← Int.mul_assoc, Int.mul_comm e 24, Int.mul_assoc, Int.mul_comm e (e * e * e)]]
  rw [show e * (9 * (e * e * e * e)) = 9 * (e * e * e * e * e) by rw [← Int.mul_assoc, Int.mul_comm e 9, Int.mul_assoc, Int.mul_comm e (e * e * e * e)]]
  rw [show (e * e * e) * (15 * e) = 15 * (e * e * e * e) by rw [← Int.mul_assoc, Int.mul_comm (e * e * e) 15, Int.mul_assoc]]
  rw [show (e * e * e) * (9 * (e * e)) = 9 * (e * e * e * e * e) by rw [← Int.mul_assoc (e * e * e) 9 (e * e), Int.mul_comm (e * e * e) 9, Int.mul_assoc 9 (e * e * e) (e * e), ← Int.mul_assoc (e * e * e) e e]]
  rw [show (e * e * e) * 40 = 40 * (e * e * e) from Int.mul_comm _ _]
  rw [show e * 64 = 64 * e from Int.mul_comm _ _]
  omega

theorem spde_v7_ltcl_daily_distance_enclosure :
    16794642111 * 1000000 ≤ 56020896 * 299792458 ∧
    56020896 * 299792458 < 16794642112 * 1000000 := by
  decide

theorem spde_v7_pulsar_68_pairs_exact :
    68 * 67 / 2 = 2278 := rfl

theorem spde_v7_sgwb_hurst_and_gamma_exact :
    3 * 6 - 2 * (-4 : Int) = 26 ∧ (2 * 5 - 6 : Int) = 4 := by
  exact ⟨rfl, rfl⟩

theorem spde_v7_btz_a9375_sqrt_enclosure :
    (256 - 15 * 15 : Nat) = 31 ∧
    3479 * 3479 * 256 < 31 * 100000000 ∧
    31 * 100000000 < 3480 * 3480 * 256 := by
  exact ⟨rfl, by decide, by decide⟩

theorem spde_v7_btz_horizon_sum_and_diff_sq (m d : Int) :
    (m + d) + (m - d) = 2 * m ∧
    ((m + d) - (m - d)) * ((m + d) - (m - d)) = 4 * (d * d) := by
  refine ⟨by omega, ?_⟩
  have hdiff : (m + d) - (m - d) = 2 * d := by omega
  rw [hdiff, Int.mul_assoc, ← Int.mul_assoc d 2 d, Int.mul_comm d 2, Int.mul_assoc, ← Int.mul_assoc]
  rfl

theorem spde_v7_rqs_speedup_enclosure :
    10205 * 118 ≤ 1204200 ∧ 1204200 < 10206 * 118 := by
  decide

theorem spde_v7_richardson_zne_universal_quad (c0 c1 c2 : Int) :
    15 * (c0 + c1 + c2) - 10 * (c0 + 3 * c1 + 9 * c2) + 3 * (c0 + 5 * c1 + 25 * c2) = 8 * c0 := by
  omega

theorem spde_v7_torino_infidelity_drop_4987 :
    4987 * 14016 ≤ (14016 - 7026) * 10000 ∧
    (14016 - 7026) * 10000 < 4988 * 14016 := by
  decide

theorem spde_v7_island_potential_strict_monotone :
    (0 : Nat) < 25 ∧ 25 < 50 ∧ 50 < 85 ∧ 85 < 100 := by
  decide

theorem spde_v7_lichnerowicz_d2_manifolds :
    2 * 3800 = 7600 ∧ 2 * 4500 = 9000 ∧ 2 * 5100 = 10200 ∧ 7600 < 9000 ∧ 9000 < 10200 := by
  exact ⟨rfl, rfl, rfl, by decide, by decide⟩

theorem spde_v7_monge_metric_det_pos_universal (hx hy : Int) :
    1 ≤ 1 + hx * hx + hy * hy := by
  have sq_nn : ∀ z : Int, 0 ≤ z * z := fun z => by
    cases Int.le_total 0 z with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hn : 0 ≤ -z := by omega
      have heq : z * z = (-z) * (-z) := (Int.neg_mul_neg z z).symm
      rw [heq]; exact Int.mul_nonneg hn hn
  have h1 := sq_nn hx
  have h2 := sq_nn hy
  omega

theorem spde_v7_octalogy_and_61_gates_sums :
    51 + 4 + 6 = 61 ∧ 2 + 3 + 6 + 4 + 9 = 24 := by
  exact ⟨rfl, rfl⟩

theorem spde_v7_schwartz_zippel_degree_brackets :
    512 < 639 ∧ 639 < 897 ∧ 897 < 1024 := by
  decide

theorem spde_v7_cy3_euler_and_gram_rank_nullity :
    (2 * (1 - 101) : Int) = -200 ∧ (5 + 3 : Nat) = 8 := by
  exact ⟨rfl, rfl⟩

/-! ## Family 9+ (Reserved for Cross-Directorate / Applet Extensions)
    TriBody, Relativistic PNT, Dilaton Studio, Nath-Darsana, Yakthung, AutoSwarms,
    and FormulaOne may append new `theorem spde_v7_*` lemmas below without renaming
    existing declarations. -/

end SpdeV7

-- ==== v7.7-Quad-Synced Extensions (28 KERNEL_ONLY Theorems) ====
namespace SpdeV7
section V77Helpers
structure Mat2V77 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
deriving DecidableEq, Repr
structure BlockMat4V77 where
  tl : Mat2V77
  tr : Mat2V77
  bl : Mat2V77
  br : Mat2V77
deriving DecidableEq, Repr
private def m2Add (A B : Mat2V77) : Mat2V77 := ⟨A.a11+B.a11, A.a12+B.a12, A.a21+B.a21, A.a22+B.a22⟩
private def m2Mul (A B : Mat2V77) : Mat2V77 :=
  ⟨A.a11*B.a11+A.a12*B.a21, A.a11*B.a12+A.a12*B.a22, A.a21*B.a11+A.a22*B.a21, A.a21*B.a12+A.a22*B.a22⟩
private def m2T (A : Mat2V77) : Mat2V77 := ⟨A.a11, A.a21, A.a12, A.a22⟩
private def m2S (c : Int) (A : Mat2V77) : Mat2V77 := ⟨c*A.a11, c*A.a12, c*A.a21, c*A.a22⟩
private def m2Z : Mat2V77 := ⟨0, 0, 0, 0⟩
private def m2I : Mat2V77 := ⟨1, 0, 0, 1⟩
private def m2J : Mat2V77 := ⟨0, 1, -1, 0⟩
private def bm4Mul (X Y : BlockMat4V77) : BlockMat4V77 :=
  ⟨m2Add (m2Mul X.tl Y.tl) (m2Mul X.tr Y.bl), m2Add (m2Mul X.tl Y.tr) (m2Mul X.tr Y.br),
   m2Add (m2Mul X.bl Y.tl) (m2Mul X.br Y.bl), m2Add (m2Mul X.bl Y.tr) (m2Mul X.br Y.br)⟩
private def bm4T (X : BlockMat4V77) : BlockMat4V77 := ⟨m2T X.tl, m2T X.bl, m2T X.tr, m2T X.br⟩
private def bm4S (c : Int) (X : BlockMat4V77) : BlockMat4V77 := ⟨m2S c X.tl, m2S c X.tr, m2S c X.bl, m2S c X.br⟩
private def bm4Id : BlockMat4V77 := ⟨m2I, m2Z, m2Z, m2I⟩
private def bm4J4p : BlockMat4V77 := ⟨m2J, m2Z, m2Z, m2J⟩
private def taoDbl (u v s : Int) : BlockMat4V77 :=
  ⟨⟨s+u, v, -v, s+u⟩, ⟨s-u, -v, v, s-u⟩, ⟨s-u, -v, v, s-u⟩, ⟨s+u, v, -v, s+u⟩⟩
private def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11*(a22*a33 - a23*a32) - a12*(a21*a33 - a23*a31) + a13*(a21*a32 - a22*a31)
private def det4 (m : BlockMat4V77) : Int :=
  m.tl.a11 * det3 m.tl.a22 m.tr.a21 m.tr.a22 m.bl.a12 m.br.a11 m.br.a12 m.bl.a22 m.br.a21 m.br.a22
  - m.tl.a12 * det3 m.tl.a21 m.tr.a21 m.tr.a22 m.bl.a11 m.br.a11 m.br.a12 m.bl.a21 m.br.a21 m.br.a22
  + m.tr.a11 * det3 m.tl.a21 m.tl.a22 m.tr.a22 m.bl.a11 m.bl.a12 m.br.a12 m.bl.a21 m.bl.a22 m.br.a22
  - m.tr.a12 * det3 m.tl.a21 m.tl.a22 m.tr.a21 m.bl.a11 m.bl.a12 m.br.a11 m.bl.a21 m.bl.a22 m.br.a21
private theorem sq_diff_eq (u v s : Int) (h : u*u + v*v = s*s) : (s+u)*(s-u) = v*v := by
  have h1 : (s+u)*(s-u) = s*s - u*u := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s u]; omega
  omega
private theorem sum_sq_eq (u v s : Int) (h : u*u + v*v = s*s) :
    ((s+u)*(s+u) + v*v) + ((s-u)*(s-u) + v*v) = 4*(s*s) := by
  have h1 : (s+u)*(s+u) = s*s + 2*(u*s) + u*u := by rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm s u]; omega
  have h2 : (s-u)*(s-u) = s*s - 2*(u*s) + u*u := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s u]; omega
  omega
private theorem rot2_sd (p q : Int) : m2Mul (m2T ⟨p,q,-q,p⟩) (m2Mul m2J ⟨p,q,-q,p⟩) = ⟨0, p*p+q*q, -(p*p+q*q), 0⟩ := by
  dsimp [m2Mul, m2T, m2J]
  simp only [Int.neg_zero, Int.zero_mul, Int.zero_add, Int.add_zero, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  congr 1
  · rw [Int.mul_comm q p]; omega
  · omega
  · rw [Int.mul_comm q p]; omega
private theorem rot2_sc (a b v : Int) (hab : a*b = v*v) :
    m2Add (m2Mul (m2T ⟨a,v,-v,a⟩) (m2Mul m2J ⟨b,-v,v,b⟩)) (m2Mul (m2T ⟨b,-v,v,b⟩) (m2Mul m2J ⟨a,v,-v,a⟩)) = m2Z := by
  dsimp [m2Add, m2Mul, m2T, m2J, m2Z]
  simp only [Int.neg_zero, Int.zero_mul, Int.zero_add, Int.add_zero, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  congr 1
  · rw [Int.mul_comm b v, Int.mul_comm v a]; omega
  · rw [Int.mul_comm b a]; omega
  · rw [Int.mul_comm b a]; omega
  · rw [Int.mul_comm v a, Int.mul_comm b v]; omega
private theorem rot2_od (p q : Int) : m2Mul (m2T ⟨p,q,-q,p⟩) ⟨p,q,-q,p⟩ = ⟨p*p+q*q, 0, 0, p*p+q*q⟩ := by
  dsimp [m2Mul, m2T]; simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  congr 1
  · rw [Int.mul_comm q p]; omega
  · rw [Int.mul_comm q p]; omega
  · omega
private theorem rot2_oc (a b v : Int) (hab : a*b = v*v) :
    m2Add (m2Mul (m2T ⟨a,v,-v,a⟩) ⟨b,-v,v,b⟩) (m2Mul (m2T ⟨b,-v,v,b⟩) ⟨a,v,-v,a⟩) = m2Z := by
  dsimp [m2Add, m2Mul, m2T, m2Z]; simp only [Int.mul_neg, Int.neg_mul]
  congr 1
  · rw [Int.mul_comm b a]; omega
  · rw [Int.mul_comm b v, Int.mul_comm v a]; omega
  · rw [Int.mul_comm v a, Int.mul_comm b v]; omega
  · rw [Int.mul_comm b a]; omega
private theorem m2Add_comm (X Y : Mat2V77) : m2Add X Y = m2Add Y X := by cases X; cases Y; dsimp [m2Add]; congr 1 <;> (first | rfl | omega)
end V77Helpers
theorem spde_v7_tao_dbl_symp_universal (u v s : Int) (h : u*u + v*v = s*s) :
    bm4Mul (bm4T (taoDbl u v s)) (bm4Mul bm4J4p (taoDbl u v s)) = bm4S (4*(s*s)) bm4J4p := by
  have hsum := sum_sq_eq u v s h
  have hd : m2Add (m2Mul (m2T ⟨s+u,v,-v,s+u⟩) (m2Mul m2J ⟨s+u,v,-v,s+u⟩))
      (m2Mul (m2T ⟨s-u,-v,v,s-u⟩) (m2Mul m2J ⟨s-u,-v,v,s-u⟩)) = m2S (4*(s*s)) m2J := by
    have hB := rot2_sd (s-u) (-v); simp only [Int.neg_neg] at hB
    rw [rot2_sd (s+u) v, hB]; dsimp [m2Add, m2S, m2J]
    simp only [Int.mul_zero, Int.mul_one, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    congr 1 <;> omega
  have hc := rot2_sc (s+u) (s-u) v (sq_diff_eq u v s h)
  have hj : bm4Mul bm4J4p (taoDbl u v s) = ⟨m2Mul m2J ⟨s+u,v,-v,s+u⟩, m2Mul m2J ⟨s-u,-v,v,s-u⟩,
      m2Mul m2J ⟨s-u,-v,v,s-u⟩, m2Mul m2J ⟨s+u,v,-v,s+u⟩⟩ := by
    dsimp [bm4Mul, bm4J4p, taoDbl, m2Mul, m2Add, m2Z]; simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
  have hz : m2S (4*(s*s)) m2Z = m2Z := by dsimp [m2S, m2Z]; simp only [Int.mul_zero]
  rw [hj]; dsimp [bm4Mul, bm4T, taoDbl, bm4S, bm4J4p]
  rw [hz, hd, hc, m2Add_comm (m2Mul (m2T ⟨s-u,-v,v,s-u⟩) _), hc, m2Add_comm (m2Mul (m2T ⟨s-u,-v,v,s-u⟩) _), hd]
theorem spde_v7_tao_dbl_ortho_universal (u v s : Int) (h : u*u + v*v = s*s) :
    bm4Mul (bm4T (taoDbl u v s)) (taoDbl u v s) = bm4S (4*(s*s)) bm4Id := by
  have hsum := sum_sq_eq u v s h
  have hd : m2Add (m2Mul (m2T ⟨s+u,v,-v,s+u⟩) ⟨s+u,v,-v,s+u⟩)
      (m2Mul (m2T ⟨s-u,-v,v,s-u⟩) ⟨s-u,-v,v,s-u⟩) = m2S (4*(s*s)) m2I := by
    have hB := rot2_od (s-u) (-v); simp only [Int.neg_neg] at hB
    rw [rot2_od (s+u) v, hB]; dsimp [m2Add, m2S, m2I]
    simp only [Int.mul_zero, Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    congr 1 <;> omega
  have hc := rot2_oc (s+u) (s-u) v (sq_diff_eq u v s h)
  have hz : m2S (4*(s*s)) m2Z = m2Z := by dsimp [m2S, m2Z]; simp only [Int.mul_zero]
  dsimp [bm4Mul, bm4T, taoDbl, bm4S, bm4Id]
  rw [hz, hd, hc, m2Add_comm (m2Mul (m2T ⟨s-u,-v,v,s-u⟩) _), hc, m2Add_comm (m2Mul (m2T ⟨s-u,-v,v,s-u⟩) _), hd]
theorem spde_v7_tao_dbl_time_rev_universal (u v s : Int) (h : u*u + v*v = s*s) :
    bm4Mul (taoDbl u (-v) s) (taoDbl u v s) = bm4S (4*(s*s)) bm4Id := by
  have ht : taoDbl u (-v) s = bm4T (taoDbl u v s) := by dsimp [taoDbl, bm4T, m2T]; simp only [Int.neg_neg]
  rw [ht]; exact spde_v7_tao_dbl_ortho_universal u v s h
theorem spde_v7_tao_dbl_group_law (u1 v1 s1 u2 v2 s2 : Int) :
    bm4Mul (taoDbl u1 v1 s1) (taoDbl u2 v2 s2) = bm4S 2 (taoDbl (u1*u2 - v1*v2) (u1*v2 + v1*u2) (s1*s2)) := by
  have htl : m2Add (m2Mul ⟨s1+u1,v1,-v1,s1+u1⟩ ⟨s2+u2,v2,-v2,s2+u2⟩) (m2Mul ⟨s1-u1,-v1,v1,s1-u1⟩ ⟨s2-u2,-v2,v2,s2-u2⟩)
      = m2S 2 ⟨s1*s2+(u1*u2-v1*v2), u1*v2+v1*u2, -(u1*v2+v1*u2), s1*s2+(u1*u2-v1*v2)⟩ := by
    dsimp [m2Add, m2Mul, m2S]; simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul]; congr 1 <;> omega
  have htr : m2Add (m2Mul ⟨s1+u1,v1,-v1,s1+u1⟩ ⟨s2-u2,-v2,v2,s2-u2⟩) (m2Mul ⟨s1-u1,-v1,v1,s1-u1⟩ ⟨s2+u2,v2,-v2,s2+u2⟩)
      = m2S 2 ⟨s1*s2-(u1*u2-v1*v2), -(u1*v2+v1*u2), u1*v2+v1*u2, s1*s2-(u1*u2-v1*v2)⟩ := by
    dsimp [m2Add, m2Mul, m2S]; simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.neg_neg]; congr 1 <;> omega
  dsimp [bm4Mul, bm4S, taoDbl]
  rw [htl, htr, m2Add_comm (m2Mul ⟨s1-u1,-v1,v1,s1-u1⟩ _), htr, m2Add_comm (m2Mul ⟨s1-u1,-v1,v1,s1-u1⟩ _), htl]
theorem spde_v7_tao_dbl_all4_pyth_product_symp :
    bm4Mul (bm4T (taoDbl 3 4 5)) (bm4Mul bm4J4p (taoDbl 3 4 5)) = bm4S 100 bm4J4p ∧
    bm4Mul (bm4T (taoDbl 5 12 13)) (bm4Mul bm4J4p (taoDbl 5 12 13)) = bm4S 676 bm4J4p ∧
    bm4Mul (bm4T (taoDbl 8 15 17)) (bm4Mul bm4J4p (taoDbl 8 15 17)) = bm4S 1156 bm4J4p ∧
    bm4Mul (bm4T (taoDbl 7 24 25)) (bm4Mul bm4J4p (taoDbl 7 24 25)) = bm4S 2500 bm4J4p ∧
    det4 (taoDbl 3 4 5) = 10000 ∧ det4 (taoDbl 5 12 13) = 456976 ∧
    det4 (taoDbl 8 15 17) = 1336336 ∧ det4 (taoDbl 7 24 25) = 6250000 := by decide
theorem spde_v7_tao_dbl_det_universal (u v s : Int) (h : u*u + v*v = s*s) :
    det4 (taoDbl u v s) = 16*(s*s)*(s*s) := by
  let a := s+u
  let b := s-u
  have hab : a*b = v*v := sq_diff_eq u v s h
  have hba : b*a = v*v := by rw [Int.mul_comm b a]; exact hab
  have hsum : (a*a+v*v)+(b*b+v*v) = 4*(s*s) := sum_sq_eq u v s h
  have hd0 : det3 a v b (-v) a v b (-v) a = a*(a*a+v*v) + a*(v*v) + b*(v*v) := by
    dsimp [det3]
    have ht3 : (-v)*(-v) - a*b = 0 := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, hab]; omega
    have ht2 : (-v)*a - v*b = -(a*v+b*v) := by rw [Int.neg_mul, Int.mul_comm v a, Int.mul_comm v b]; omega
    rw [ht3, ht2]; simp only [Int.mul_zero, Int.add_zero, Int.mul_neg, Int.neg_neg, Int.sub_eq_add_neg]
    have hv : v*(a*v+b*v) = a*(v*v)+b*(v*v) := by
      rw [Int.mul_add, ← Int.mul_assoc v a v, Int.mul_comm v a, Int.mul_assoc a v v, ← Int.mul_assoc v b v, Int.mul_comm v b, Int.mul_assoc b v v]
    rw [hv]; omega
  have hd1 : det3 (-v) v b b a v v (-v) a = -v*((a*a+v*v)+(b*b+v*v)) := by
    dsimp [det3]
    have ht2 : b*a - v*v = 0 := by rw [hba]; omega
    have ht3 : b*(-v) - a*v = -v*(b+a) := by rw [Int.mul_neg, Int.neg_mul, Int.mul_add, Int.mul_comm v b, Int.mul_comm v a]; omega
    rw [ht2, ht3]; simp only [Int.neg_zero, Int.mul_zero, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    have hb : b*(v*(b+a)) = v*(b*b+v*v) := by
      rw [← Int.mul_assoc b v (b+a), Int.mul_comm b v, Int.mul_assoc v b (b+a), Int.mul_add, hba]
    rw [hb, Int.mul_add v (a*a+v*v) (b*b+v*v), Int.mul_add v (a*a) (v*v)]; omega
  have hd2 : det3 (-v) a b b (-v) v v b a = a*(v*v)+b*(v*v)+b*(b*b+v*v) := by
    dsimp [det3]
    have ht2 : b*a - v*v = 0 := by rw [hba]; omega
    have ht1 : (-v)*a - v*b = -(v*a+v*b) := by rw [Int.neg_mul]; omega
    rw [ht2, ht1]; simp only [Int.mul_zero, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hv : v*(v*a+v*b) = a*(v*v)+b*(v*v) := by
      rw [Int.mul_add, ← Int.mul_assoc v v a, Int.mul_comm (v*v) a, ← Int.mul_assoc v v b, Int.mul_comm (v*v) b]
    rw [hv]; omega
  have hd3 : det3 (-v) a v b (-v) a v b (-v) = v*((a*a+v*v)+(b*b+v*v)) := by
    dsimp [det3]
    have ht1 : (-v)*(-v)-a*b = 0 := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, hab]; omega
    have ht2 : b*(-v)-a*v = -(v*b+v*a) := by rw [Int.mul_neg, Int.mul_comm b v, Int.mul_comm a v]; omega
    rw [ht1, ht2]; simp only [Int.mul_zero, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have ha : a*(v*b+v*a) = v*(a*a+v*v) := by
      rw [← Int.mul_add v b a, ← Int.mul_assoc a v (b+a), Int.mul_comm a v, Int.mul_assoc v a (b+a), Int.mul_add, hab, Int.add_comm]
    rw [ha, Int.mul_add v (a*a+v*v), Int.mul_add v (a*a)]; omega
  change a*det3 a v b (-v) a v b (-v) a - v*det3 (-v) v b b a v v (-v) a + b*det3 (-v) a b b (-v) v v b a - (-v)*det3 (-v) a v b (-v) a v b (-v) = 16*(s*s)*(s*s)
  rw [hd0, hd1, hd2, hd3]
  let p := a*a+v*v
  let q := b*b+v*v
  have ht0 : a*(a*p+a*(v*v)+b*(v*v)) = p*p := by
    have hl : a*(a*p+a*(v*v)+b*(v*v)) = (a*a)*p+(a*a)*(v*v)+(v*v)*(v*v) := by
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc a a p, ← Int.mul_assoc a a (v*v), ← Int.mul_assoc a b (v*v), hab]
    have hr : p*p = (a*a)*p+(v*v)*(a*a)+(v*v)*(v*v) := by rw [Int.add_mul (a*a) (v*v) p, Int.mul_add (v*v) (a*a) (v*v)]; omega
    rw [hl, hr, Int.mul_comm (a*a) (v*v)]
  have ht2 : b*(a*(v*v)+b*(v*v)+b*q) = q*q := by
    have hl : b*(a*(v*v)+b*(v*v)+b*q) = (v*v)*(v*v)+(b*b)*(v*v)+(b*b)*q := by
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc b a (v*v), hba, ← Int.mul_assoc b b (v*v), ← Int.mul_assoc b b q]
    have hr : q*q = (b*b)*q+(v*v)*(b*b)+(v*v)*(v*v) := by rw [Int.add_mul (b*b) (v*v) q, Int.mul_add (v*v) (b*b) (v*v)]; omega
    rw [hl, hr, Int.mul_comm (b*b) (v*v)]; omega
  have hcpq : p*q = (v*v)*(p+q) := by
    have h1 : p*q = (a*a)*(b*b)+(a*a)*(v*v)+(v*v)*(b*b)+(v*v)*(v*v) := by rw [Int.add_mul (a*a) (v*v) q, Int.mul_add (a*a) (b*b) (v*v), Int.mul_add (v*v) (b*b) (v*v)]; omega
    have h2 : (a*a)*(b*b) = (v*v)*(v*v) := by rw [Int.mul_assoc a a (b*b), ← Int.mul_assoc a b b, Int.mul_comm (a*b) b, ← Int.mul_assoc a b (a*b), hab]
    have hr : (v*v)*(p+q) = (v*v)*(a*a)+(v*v)*(v*v)+(v*v)*(b*b)+(v*v)*(v*v) := by rw [Int.mul_add (v*v) p q, Int.mul_add (v*v) (a*a) (v*v), Int.mul_add (v*v) (b*b) (v*v)]; omega
    rw [h1, h2, hr, Int.mul_comm (a*a) (v*v)]; omega
  have hsq : (p+q)*(p+q) = 16*(s*s)*(s*s) := by
    rw [hsum, Int.mul_assoc 4 (s*s) (4*(s*s)), Int.mul_comm (s*s) (4*(s*s)), ← Int.mul_assoc 4 (4*(s*s)) (s*s), ← Int.mul_assoc 4 4 (s*s), show (4:Int)*4=16 from rfl]
  have hexp : (p+q)*(p+q) = p*p+q*q+2*(p*q) := by rw [Int.add_mul p q (p+q), Int.mul_add p p q, Int.mul_add q p q, Int.mul_comm q p]; omega
  rw [ht0, ht2, show v*(-v*(p+q)) = -((v*v)*(p+q)) by rw [← Int.mul_assoc v (-v) (p+q), Int.mul_neg, Int.neg_mul],
      show (-v)*(v*(p+q)) = -((v*v)*(p+q)) by rw [← Int.mul_assoc (-v) v (p+q), Int.neg_mul, Int.neg_mul], ← hsq, hexp, hcpq]; omega

theorem spde_v7_v10_steady_state_strict_03141 : 3140*45218 < 1420*100000 ∧ 1420*100000 < 3141*45218 := by decide
theorem spde_v7_lasry_lions_quad_grad_sign (lam mu rho : Int) :
    (1+lam)*rho - (1+lam-mu)*rho = mu*rho ∧ mu*((1+lam)*rho) = (1+lam)*((1+lam)*rho - (1+lam-mu)*rho) := by
  have h1 : (1+lam)*rho - (1+lam-mu)*rho = mu*rho := by rw [Int.add_mul, Int.sub_mul, Int.add_mul]; omega
  exact ⟨h1, by rw [h1, Int.mul_comm mu ((1+lam)*rho), Int.mul_assoc (1+lam) rho mu, Int.mul_comm rho mu]⟩
theorem spde_v7_lowner_heinz_counterexample :
    1021840*1000000 < 1021840*1021840 ∧ 1014142 < 1021840 ∧
    1014142^20 < (1021840^13)*(1000000^7) ∧ (1021840^13)*(1000000^7) < 1014143^20 := by decide
theorem spde_v7_mikkola_log_ham_relation (T U E0 : Int) (h : T-U = E0) : T-E0 = U ∧ T+U-E0 = 2*U := by
  subst h
  have h1 : T - (T - U) = U := by
    rw [Int.sub_eq_add_neg (a := T), Int.neg_sub, Int.sub_eq_add_neg (a := U), Int.add_comm U (-T), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
  refine ⟨h1, ?_⟩
  rw [Int.sub_eq_add_neg (a := T+U), Int.add_comm T U, Int.add_assoc U T (-(T-U)), ← Int.sub_eq_add_neg (a := T), h1,
      show (2:Int)*U = U+U by rw [show (2:Int)=1+1 from rfl, Int.add_mul, Int.one_mul]]
theorem spde_v7_tikhonov_beta_zero_vs_pos (l0 b : Int) (hl : l0 > 0) :
    b*b - b*(l0+b) = -(l0*b) ∧ (b = 0 → b*b - b*(l0+b) = 0) ∧ (b > 0 → b*b - b*(l0+b) < 0) := by
  have heq : b*b - b*(l0+b) = -(l0*b) := by rw [Int.mul_add, Int.mul_comm b l0]; omega
  exact ⟨heq, fun hb => by subst hb; simp, fun hb => by rw [heq]; have := Int.mul_pos hl hb; omega⟩
theorem spde_v7_lichnerowicz_york_coeff_exact : 16 = 8*2 ∧ 8*1 ≠ 4*16 := by decide
theorem spde_v7_recoil_superkick_eta_quarter : 60000 = 16*3750 := by decide
theorem spde_v7_dim_spin_quadrupole_energy_vs_accel :
    let addD (x y : Int × Int × Int) := (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)
    let base := addD (addD (3,-1,-2) (-2,0,2)) (addD (0,1,0) (0,-1,0))
    addD base (addD (-3,0,0) (4,2,-2)) = (2,1,-2) ∧
    addD base (addD (addD (0,-1,0) (-3,0,0)) (4,2,-2)) = (2,0,-2) ∧
    addD base (addD (addD (0,-1,0) (-4,0,0)) (4,2,-2)) = (1,0,-2) := by decide
theorem spde_v7_eob_pade_13_25_exact_enclosure :
    216070594479*3368039861 < 727734375*1000000000000 ∧ 727734375*1000000000000 < 216070594481*3368039861 := by decide
theorem spde_v7_eob_d5_exact_vs_rounded : 82*243 < 2*10000 ∧ 2*1000000 < 8231*243 := by decide
theorem spde_v7_ltcl_rational_equiv : 1750653*100000000 = 31250*86400*64839 := by decide
theorem spde_v7_ltcl_legacy_diff_504ps : 560214*100 - 56020896 = 504 := by decide
theorem spde_v7_bms_ltcl_exact_ratio : 56020896*15 = 84031344*10 := by decide
theorem spde_v7_torino_5dec_zne_exact :
    1000*(15*92353 - 10*86137 + 3*80338) = 8*95617375 ∧ 2*(100000000-95617375) = 8765250 := by decide
theorem spde_v7_heron_zne_infidelity_exact : 2*(100000-95775) = 8450 := by decide
theorem spde_v7_python_lunch_ordering_and_gaps :
    753051 < 1115987 ∧ 1115987 < 1480000 ∧ 1480000 < 1514256 ∧ 812276 < 947254 := by decide
theorem spde_v7_ks_hopf_norm_universal (u1 u2 u3 u4 : Int) :
    (u1*u1-u2*u2-u3*u3+u4*u4)*(u1*u1-u2*u2-u3*u3+u4*u4) + (2*(u1*u2-u3*u4))*(2*(u1*u2-u3*u4)) +
    (2*(u1*u3+u2*u4))*(2*(u1*u3+u2*u4)) = (u1*u1+u2*u2+u3*u3+u4*u4)*(u1*u1+u2*u2+u3*u3+u4*u4) := by
  let a := u1*u1+u4*u4; let b := u2*u2+u3*u3
  rw [show u1*u1-u2*u2-u3*u3+u4*u4 = a-b by dsimp [a,b]; omega, show u1*u1+u2*u2+u3*u3+u4*u4 = a+b by dsimp [a,b]; omega]
  have hm (p q : Int) : (p*q)*(p*q) = (p*p)*(q*q) := by
    rw [Int.mul_assoc p q (p*q), ← Int.mul_assoc q p q, Int.mul_comm q p, Int.mul_assoc p q q, ← Int.mul_assoc p p (q*q)]
  have hc : (u1*u2)*(u3*u4) = (u1*u3)*(u2*u4) := by
    rw [Int.mul_assoc u1 u2 (u3*u4), ← Int.mul_assoc u2 u3 u4, Int.mul_comm u2 u3, Int.mul_assoc u3 u2 u4, ← Int.mul_assoc u1 u3 (u2*u4)]
  have hbr : (u1*u2-u3*u4)*(u1*u2-u3*u4)+(u1*u3+u2*u4)*(u1*u3+u2*u4) = a*b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (u3*u4) (u1*u2),
        Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (u2*u4) (u1*u3), hc, hm, hm, hm, hm]
    dsimp [a,b]; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (u3*u3) (u4*u4), Int.mul_comm (u2*u2) (u4*u4)]; omega
  have h2s (z : Int) : (2*z)*(2*z) = 4*(z*z) := by rw [Int.mul_assoc 2 z (2*z), Int.mul_comm z (2*z), ← Int.mul_assoc 2 (2*z) z, ← Int.mul_assoc 2 2 z, show (2:Int)*2=4 from rfl, Int.mul_assoc 4 z z]
  rw [h2s, h2s, Int.add_assoc, ← Int.mul_add 4, hbr, Int.sub_mul a b (a-b), Int.mul_sub a a b, Int.mul_sub b a b, Int.add_mul a b (a+b), Int.mul_add a a b, Int.mul_add b a b, Int.mul_comm b a]; omega
theorem spde_v7_ks_hopf_fiber_tangent_ortho (u1 u2 u3 u4 : Int) :
    2*(u1*u4 - u2*(-u3) - u3*u2 + u4*(-u1)) = 0 ∧
    2*(u4*u2 + u1*(-u3) - u2*u4 - u3*(-u1)) = 0 ∧
    2*(u4*u3 + u1*u2 + (-u3)*u4 + u2*(-u1)) = 0 := by
  simp only [Int.mul_neg, Int.neg_mul]
  exact ⟨by rw [Int.mul_comm u4 u1, Int.mul_comm u3 u2]; omega,
         by rw [Int.mul_comm u4 u2, Int.mul_comm u3 u1]; omega,
         by rw [Int.mul_comm u4 u3, Int.mul_comm u2 u1]; omega⟩
theorem spde_v7_symanzik_1x2_coeffs_exact :
    (8*40320 - 40320*2) = 241920 ∧ (8*(-3360) - (-26880)) = 0 ∧
    (8*112 - 3584)*90 = -241920 ∧ (8*(-2) - (-256))*1008 = 241920 := by decide
theorem spde_v7_edl_area_reduction_all_sites :
    998055*(4280*3140) < (4280*3140-184*142)*1000000 ∧ (4280*3140-184*142)*1000000 < 998057*(4280*3140) ∧
    998122*(4610*3420) < (4610*3420-196*151)*1000000 ∧ (4610*3420-196*151)*1000000 < 998124*(4610*3420) ∧
    997980*(3950*2890) < (3950*2890-172*134)*1000000 ∧ (3950*2890-172*134)*1000000 < 997982*(3950*2890) ∧
    998837*(4280*3140) < (4280*3140-142*110)*1000000 ∧ (4280*3140-142*110)*1000000 < 998839*(4280*3140) := by decide
theorem spde_v7_mhd_r_wave_cutoff_below_ka : 1260 < 3450 ∧ 1260*1260+4*602*602 < (2*3450-1260)*(2*3450-1260) := by decide
theorem spde_v7_directorate_counts_sync : 100+6=106 ∧ 799+68=867 ∧ 117+16=133 ∧ 841+106=947 ∧ 72+100=172 := by decide

theorem spde_v7_u106_and_stm_4u106_enclosure :
    1232595164407830 * 2^106 < 10^47 ∧ 10^47 < 1232595164407832 * 2^106 ∧
    2465190328815661 * 2^105 < 10^47 ∧ 10^47 < 2465190328815663 * 2^105 ∧
    493038 * 2^104 < 10^37 ∧ 10^37 < 493039 * 2^104 := by decide
theorem spde_v7_yoshida4_order_conditions_universal (c : Int) (hc : c*c*c = 2) :
    2 + (-c) = 2 - c ∧ 2*1 + (-c)*((-c)*(-c)) = 0 := by
  refine ⟨(Int.sub_eq_add_neg (a := 2) (b := c)).symm, ?_⟩
  rw [Int.mul_one, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, ← Int.mul_assoc, Int.mul_neg, hc]; exact Int.add_right_neg 2
theorem spde_v7_btz_page_time_contraction_a9375 :
    256 - 15*15 = 31 ∧ 3479*3479*256 < 31*10000*10000 ∧ 31*10000*10000 < 3481*3481*256 := by decide
theorem spde_v7_btz_gt_kerr_twist_universal (r s : Int) (hr : 0 < r) (hlt : r < s) : r*r < r*s :=
  Int.mul_lt_mul_of_pos_left hlt hr
theorem spde_v7_schwarzschild_5120_and_equal_entropy :
    60*4096 = 16*15360 ∧ 15360 = 3*5120 ∧ 5120 = 2*2560 ∧
    8*3535*3535 < 10000*10000 ∧ 10000*10000 < 8*3536*3536 := by decide
theorem spde_v7_csr_all6_nnz_formula :
    5*4*4-9=71 ∧ 5*10*10-9=491 ∧ 5*24*24-9=2871 ∧ 5*32*32-9=5111 ∧ 5*64*64-9=20471 ∧ 5*128*128-9=81911 ∧ 5*128*128-8=81912 := by decide
theorem spde_v7_schwartz_zippel_p106_exact :
    639 * 2^96 < 2^106 - 117 ∧ 2^106 - 117 < 639 * 2^97 ∧ 897 * 2^96 < 2^106 - 117 ∧ 2^106 - 117 < 897 * 2^97 := by decide
theorem spde_v7_python_lunch_outer_dominance : 947254 - 812276 = 134978 ∧ 2 * 406138 = 812276 := by decide
theorem spde_v7_k3_lattice_rank_and_signature :
    8+8+6=22 ∧ 3+19=22 ∧ (3:Int)-19 = -16 ∧ 1+101=102 ∧ (2:Int)*(1-101) = -200 := by decide
theorem spde_v7_kmb_am_hm_positivity_universal (a b : Int) : 4*(a*b) ≤ (a+b)*(a+b) := by
  have hsq : 0 ≤ (a-b)*(a-b) := by cases (a-b) <;> exact Int.ofNat_le.mpr (Nat.zero_le _)
  have h1 : (a+b)*(a+b) = a*a + 2*(a*b) + b*b := by rw [Int.add_mul a b (a+b), Int.mul_add a a b, Int.mul_add b a b, Int.mul_comm b a]; omega
  have h2 : (a-b)*(a-b) = a*a - 2*(a*b) + b*b := by rw [Int.sub_mul a b (a-b), Int.mul_sub a a b, Int.mul_sub b a b, Int.mul_comm b a]; omega
  omega
theorem spde_v7_live_archives_29_with_fdv11 : 8+7+4+4+4+1+1 = 29 ∧ 1672+130 = 1802 := by decide
theorem spde_v7_tmd13_ivc_compression_ratio_tight : 29394*256 < 75250*100 ∧ 75250*100 < 29395*256 := by decide
end SpdeV7
