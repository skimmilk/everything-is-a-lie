/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.WalkerWang3DLinking

/-!
# 3+1D Abelian Walker–Wang Lattice Hamiltonian & Discrete Chern–Simons Wavefunction

Constructs the strictly local commuting-projector 3+1D Abelian Walker–Wang lattice Hamiltonian
`H_WW = ∑_v (1 - A_v) + ∑_p (1 - B_p)` on arbitrary periodic cubic 3-tori `T³(Lx, Ly, Lz)` for
any finite Abelian pre-modular category `𝒜 = (A, θ)` via a minimal free lift `L : FreeLift 𝒜`.

## Main results

1. **Local braided plaquette phase (`wwPhase`):** Exact local group law (`wwPhase_mul`) and exact
   commutativity (`wwPhase_comm`) for all pairs of plaquettes.
2. **Commuting-projector algebra:** `vertexProj_sq`, `vertexProj_comm`, `innerProdWW_vertexProj`,
   `plaqShift_mul`, `plaqShift_comm`, `vertexProj_plaqShift_comm`, `innerProdWW_plaqShift_left`,
   `plaqProj_sq`, `plaqProj_comm`, `vertexProj_plaqProj_comm`, `innerProdWW_plaqProj`,
   `H_WW`, `innerProdWW_H_WW`, and `mem_ker_H_WW_iff_proj`.
3. **Discrete 3D Chern–Simons wavefunction (`omegaWW`):** `omegaWW_shift_plaq`, `omegaWW_shift_ker`,
   `omegaWW_shift_bdry3`, and `omegaWW_shift_canonSlice`.
-/

namespace EverythingIsALie.Gauge.WalkerWang3D

open EverythingIsALie.Gauge.ToricCode3DZN

/-! ### 1. Hilbert Space, Inner Product, and Vertex Projectors -/

abbrev CfgWW (A : Type) (Lx Ly Lz : ℕ) := E Lx Ly Lz → A
abbrev HilbWW (A : Type) (Lx Ly Lz : ℕ) := CfgWW A Lx Ly Lz → ℂ
abbrev OpWW (A : Type) (Lx Ly Lz : ℕ) := Module.End ℂ (HilbWW A Lx Ly Lz)

lemma opWW_ext {A : Type} {Lx Ly Lz : ℕ} {T S : OpWW A Lx Ly Lz}
    (h : ∀ ψ c, T ψ c = S ψ c) : T = S := LinearMap.ext fun ψ => funext (h ψ)

/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_c conj(ψ c) * φ c` on `HilbWW`. -/
def innerProdWW {A : Type} [Fintype A] {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (ψ φ : HilbWW A Lx Ly Lz) : ℂ := ∑ c : CfgWW A Lx Ly Lz, star (ψ c) * φ c

/-- Vertex zero-divergence orthogonal projector `(A_v ψ) c = if div c v = 0 then ψ c else 0`. -/
def vertexProj (A : Type) [AddCommGroup A] [DecidableEq A] (Lx Ly Lz : ℕ) (v : V Lx Ly Lz) :
    OpWW A Lx Ly Lz where
  toFun ψ c := if div c v = 0 then ψ c else 0
  map_add' _ _ := funext fun _ => by dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := funext fun _ => by dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma vertexProj_apply {A : Type} [AddCommGroup A] [DecidableEq A] {Lx Ly Lz : ℕ}
    (v : V Lx Ly Lz) (ψ : HilbWW A Lx Ly Lz) (c : CfgWW A Lx Ly Lz) :
    vertexProj A Lx Ly Lz v ψ c = if div c v = 0 then ψ c else 0 := rfl
theorem vertexProj_sq {A : Type} [AddCommGroup A] [DecidableEq A] {Lx Ly Lz : ℕ} (v : V Lx Ly Lz) :
    vertexProj A Lx Ly Lz v * vertexProj A Lx Ly Lz v = vertexProj A Lx Ly Lz v :=
  opWW_ext fun _ _ => by simp only [Module.End.mul_apply, vertexProj_apply]; split_ifs <;> rfl
theorem vertexProj_comm {A : Type} [AddCommGroup A] [DecidableEq A] {Lx Ly Lz : ℕ} (u v : V Lx Ly Lz) :
    vertexProj A Lx Ly Lz u * vertexProj A Lx Ly Lz v = vertexProj A Lx Ly Lz v * vertexProj A Lx Ly Lz u :=
  opWW_ext fun _ _ => by simp only [Module.End.mul_apply, vertexProj_apply]; split_ifs <;> rfl
lemma div_sub_bdry2_single {A : Type} [AddCommGroup A] {Lx Ly Lz : ℕ}
    (c : CfgWW A Lx Ly Lz) (p : P Lx Ly Lz) (a : A) :
    div (c - bdry2 (Pi.single p a)) = div c := by rw [div_sub, div_bdry2, sub_zero]

section InnerProd
variable {A : Type} [Fintype A] {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

lemma innerProdWW_conj_symm (ψ φ : HilbWW A Lx Ly Lz) : star (innerProdWW ψ φ) = innerProdWW φ ψ := by
  unfold innerProdWW; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]
lemma innerProdWW_add_left (ψ₁ ψ₂ φ : HilbWW A Lx Ly Lz) : innerProdWW (ψ₁ + ψ₂) φ = innerProdWW ψ₁ φ + innerProdWW ψ₂ φ := by simp [innerProdWW, add_mul, Finset.sum_add_distrib]
lemma innerProdWW_sub_left (ψ₁ ψ₂ φ : HilbWW A Lx Ly Lz) : innerProdWW (ψ₁ - ψ₂) φ = innerProdWW ψ₁ φ - innerProdWW ψ₂ φ := by simp [innerProdWW, sub_mul, Finset.sum_sub_distrib]
lemma innerProdWW_add_right (ψ φ₁ φ₂ : HilbWW A Lx Ly Lz) : innerProdWW ψ (φ₁ + φ₂) = innerProdWW ψ φ₁ + innerProdWW ψ φ₂ := by simp [innerProdWW, mul_add, Finset.sum_add_distrib]
lemma innerProdWW_sub_right (ψ φ₁ φ₂ : HilbWW A Lx Ly Lz) : innerProdWW ψ (φ₁ - φ₂) = innerProdWW ψ φ₁ - innerProdWW ψ φ₂ := by simp [innerProdWW, mul_sub, Finset.sum_sub_distrib]
lemma innerProdWW_smul_left (z : ℂ) (ψ φ : HilbWW A Lx Ly Lz) : innerProdWW (z • ψ) φ = star z * innerProdWW ψ φ := by
  simp only [innerProdWW, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma innerProdWW_smul_right (z : ℂ) (ψ φ : HilbWW A Lx Ly Lz) : innerProdWW ψ (z • φ) = z * innerProdWW ψ φ := by
  simp only [innerProdWW, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma innerProdWW_zero_right (ψ : HilbWW A Lx Ly Lz) : innerProdWW ψ 0 = 0 := by simp [innerProdWW]
lemma innerProdWW_sum_left {ι : Type*} (S : Finset ι) (f : ι → HilbWW A Lx Ly Lz) (φ : HilbWW A Lx Ly Lz) :
    innerProdWW (∑ i ∈ S, f i) φ = ∑ i ∈ S, innerProdWW (f i) φ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [innerProdWW]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerProdWW_add_left, ih]
lemma innerProdWW_sum_right {ι : Type*} (S : Finset ι) (ψ : HilbWW A Lx Ly Lz) (f : ι → HilbWW A Lx Ly Lz) :
    innerProdWW ψ (∑ i ∈ S, f i) = ∑ i ∈ S, innerProdWW ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [innerProdWW]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerProdWW_add_right, ih]
lemma innerProdWW_self_re_nonneg (ψ : HilbWW A Lx Ly Lz) : 0 ≤ (innerProdWW ψ ψ).re := by
  unfold innerProdWW; rw [Complex.re_sum]; refine Finset.sum_nonneg fun c _ => ?_
  rw [show (star (ψ c) * ψ c).re = (ψ c).re ^ 2 + (ψ c).im ^ 2 by simp [Complex.mul_re]; ring]; positivity
lemma innerProdWW_self_eq_zero_iff (ψ : HilbWW A Lx Ly Lz) : innerProdWW ψ ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h; have hre : (innerProdWW ψ ψ).re = 0 := by rw [h]; rfl
    unfold innerProdWW at hre; rw [Complex.re_sum] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun c (_ : c ∈ Finset.univ) => by
      rw [show (star (ψ c) * ψ c).re = (ψ c).re ^ 2 + (ψ c).im ^ 2 by simp [Complex.mul_re]; ring]; positivity).mp hre
    funext c; have hc := hall c (Finset.mem_univ c)
    have hsq : (ψ c).re ^ 2 + (ψ c).im ^ 2 = 0 := by
      have : (star (ψ c) * ψ c).re = (ψ c).re ^ 2 + (ψ c).im ^ 2 := by simp [Complex.mul_re]; ring
      linarith
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  · rintro rfl; simp [innerProdWW]
lemma innerProdWW_self_re_pos {ψ : HilbWW A Lx Ly Lz} (hψ : ψ ≠ 0) : 0 < (innerProdWW ψ ψ).re := by
  refine lt_of_le_of_ne (innerProdWW_self_re_nonneg ψ) fun h0 => hψ ?_
  have him : (innerProdWW ψ ψ).im = 0 := by
    unfold innerProdWW; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun c _ => by simp [Complex.mul_im]; ring
  exact (innerProdWW_self_eq_zero_iff ψ).mp (Complex.ext h0.symm him)
theorem innerProdWW_vertexProj [AddCommGroup A] [DecidableEq A] (v : V Lx Ly Lz) (ψ φ : HilbWW A Lx Ly Lz) :
    innerProdWW (vertexProj A Lx Ly Lz v ψ) φ = innerProdWW ψ (vertexProj A Lx Ly Lz v φ) := by
  unfold innerProdWW; exact Finset.sum_congr rfl fun c _ => by simp only [vertexProj_apply]; split_ifs <;> simp
lemma innerProdWW_one_sub_proj_eq {Q : OpWW A Lx Ly Lz} (hsq : Q * Q = Q)
    (hsa : ∀ ψ φ, innerProdWW (Q ψ) φ = innerProdWW ψ (Q φ)) (ψ : HilbWW A Lx Ly Lz) :
    innerProdWW ψ ((1 - Q) ψ) = innerProdWW ((1 - Q) ψ) ((1 - Q) ψ) := by
  have h1 : (1 - Q) * (1 - Q) = 1 - Q := by simp [sub_mul, mul_sub, hsq]
  rw [show innerProdWW ((1 - Q) ψ) ((1 - Q) ψ) = innerProdWW ψ (((1 - Q) * (1 - Q)) ψ) by
    simp [innerProdWW_sub_left, innerProdWW_sub_right, hsa], h1]

end InnerProd

/-! ### 2. Strictly Local Braided Plaquette Phase, Projectors, and Hamiltonian `H_WW` -/

section Hamiltonian
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {𝒜 : AbelianPreModular A}
  (L : FreeLift 𝒜) {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Strictly local 3D Walker–Wang braided plaquette crossing phase `wwPhase L p a c`. -/
def wwPhase (p : P Lx Ly Lz) (a : A) (c : CfgWW A Lx Ly Lz) : ℂ :=
  let aL := L.lift a; let dg := bdry2 (Pi.single p aL)
  let cL : E Lx Ly Lz → FVec L := fun e => L.lift (c e)
  let cL' : E Lx Ly Lz → FVec L := fun e => L.lift ((c + bdry2 (Pi.single p a)) e)
  let dm := cL + dg - cL'
  𝒜.braid a (c (pierceEdge p)) * rhatU L cL dg * star (rhatU L cL dm) * star (rhatU L dg dm) *
    star (L.rhat (div cL (guardVerts p).1) aL) * L.rhat (div cL (guardVerts p).2) aL

lemma norm_wwPhase (p : P Lx Ly Lz) (a : A) (c : CfgWW A Lx Ly Lz) : ‖wwPhase L p a c‖ = 1 := by simp [wwPhase, 𝒜.norm_braid, norm_rhatU, L.norm_rhat]
lemma wwPhase_mul_star (p : P Lx Ly Lz) (a : A) (c : CfgWW A Lx Ly Lz) : wwPhase L p a c * star (wwPhase L p a c) = 1 := by
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq, norm_wwPhase L p a c] using Complex.mul_conj (wwPhase L p a c)
lemma wwPhase_zero (p : P Lx Ly Lz) (c : CfgWW A Lx Ly Lz) : wwPhase L p 0 c = 1 := by
  simp [wwPhase, L.lift_zero, bdry2_zero, 𝒜.braid_zero_left, rhatU_zero_right, L.rhat_zero_right]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma pi_single_lift (p : P Lx Ly Lz) (a : A) :
    (fun q => L.pi ((Pi.single p (L.lift a) : P Lx Ly Lz → FVec L) q)) = Pi.single p a := by
  funext q; by_cases h : q = p <;> simp [h, L.pi_lift]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma dm_mem_ker (p : P Lx Ly Lz) (a : A) (c : CfgWW A Lx Ly Lz) (e : E Lx Ly Lz) :
    L.pi ((fun e' => L.lift (c e')) e + bdry2 (Pi.single p (L.lift a)) e -
      L.lift ((c + bdry2 (Pi.single p a)) e)) = 0 := by
  rw [map_sub, map_add, L.pi_lift, L.pi_lift, ← bdry2_map L.pi, pi_single_lift, Pi.add_apply, sub_self]

private lemma rhatU_ker_flip {m : E Lx Ly Lz → FVec L} (hm : ∀ e, L.pi (m e) = 0)
    (p : P Lx Ly Lz) (x : FVec L) :
    star (rhatU L m (bdry2 (Pi.single p x))) * L.rhat (div m (guardVerts p).1) x *
      star (L.rhat (div m (guardVerts p).2) x) = star (rhatU L (bdry2 (Pi.single p x)) m) := by
  have hker : L.pi (adjUL m p) = 0 := by rw [← adjUL_map L.pi]; simp [adjUL, div, hm]
  rw [rhatU_bdry2_single_right, rhatU_bdry2_single_left, L.rhat_flip_ker (k := adjUL m p) (x := x) hker,
    ← L.rhat_neg_left, ← L.rhat_add_left, ← L.rhat_sub_left]
  congr 1; have := adjUL_add_adjUR m p; linear_combination -this

private lemma rhatU_single_self (p : P Lx Ly Lz) (x y : FVec L) :
    rhatU L (bdry2 (Pi.single p x)) (bdry2 (Pi.single p y)) = 1 := by
  rw [rhatU_bdry2_single_left, adjUL, div_bdry2, Pi.zero_apply, zero_add, bdry2_single_pierceEdge, zero_sub,
    show bdry2 (Pi.single p y) (shift2Edge p) = 0 by
      rcases p with ⟨⟨x₀, y₀, z₀⟩, d⟩; fin_cases d <;> simp [bdry2, shift2Edge, plaqDirs, stepBack],
    neg_zero, L.rhat_zero_right]

private lemma star_rhatU_mul_sub (x a b : E Lx Ly Lz → FVec L) :
    star (rhatU L x a) * star (rhatU L x (b - a)) = star (rhatU L x b) := by
  rw [← star_mul, ← rhatU_add_right, sub_add_cancel]

/-- Exact local plaquette group cocycle law on the two guard vertices of `p`. -/
theorem wwPhase_mul (p : P Lx Ly Lz) (a b : A) {c : CfgWW A Lx Ly Lz}
    (hg : div c (guardVerts p).1 = 0 ∧ div c (guardVerts p).2 = 0) :
    wwPhase L p a c * wwPhase L p b (c + bdry2 (Pi.single p a)) = wwPhase L p (a + b) c := by
  set aL := L.lift a; set bL := L.lift b; set abL := L.lift (a + b); set kab := aL + bL - abL
  have hkab : L.pi kab = 0 := by simp [kab, aL, bL, abL, L.pi_lift]
  set da := bdry2 (Pi.single p aL); set db := bdry2 (Pi.single p bL)
  set dab := bdry2 (Pi.single p abL); set dk := bdry2 (Pi.single p kab)
  have hdk_ker : ∀ e, L.pi (dk e) = 0 := fun e => by
    rw [← bdry2_map L.pi, show (fun q => L.pi ((Pi.single p kab : P Lx Ly Lz → FVec L) q)) = 0 from
      funext fun q => by by_cases h : q = p <;> simp [h, hkab], bdry2_zero, Pi.zero_apply]
  have hdab_eq : dab = da + db - dk := by
    change bdry2 (Pi.single p abL) = bdry2 (Pi.single p aL) + bdry2 (Pi.single p bL) - bdry2 (Pi.single p kab)
    rw [← bdry2_add, ← bdry2_sub]; congr 1; funext q; by_cases h : q = p <;> simp [h, kab]
  set cL : E Lx Ly Lz → FVec L := fun e => L.lift (c e)
  set c₁ := c + bdry2 (Pi.single p a); set c₂ := c₁ + bdry2 (Pi.single p b)
  have hc₂ : c₂ = c + bdry2 (Pi.single p (a + b)) := by
    change c + bdry2 (Pi.single p a) + bdry2 (Pi.single p b) = c + bdry2 (Pi.single p (a + b))
    rw [add_assoc, ← bdry2_add, Pi.single_add]
  set cL₁ : E Lx Ly Lz → FVec L := fun e => L.lift (c₁ e); set cL₂ : E Lx Ly Lz → FVec L := fun e => L.lift (c₂ e)
  set dm₁ := cL + da - cL₁; set dm₂ := cL₁ + db - cL₂; set dm₁₂ := cL + dab - cL₂
  have hdm₁ : ∀ e, L.pi (dm₁ e) = 0 := dm_mem_ker L p a c
  have hdm₂ : ∀ e, L.pi (dm₂ e) = 0 := dm_mem_ker L p b c₁
  have hdm₁₂ : dm₁₂ = dm₁ + dm₂ - dk := by funext e; simp only [dm₁₂, dm₁, dm₂, hdab_eq, Pi.add_apply, Pi.sub_apply]; abel
  have hcL₁ : cL₁ = cL + da - dm₁ := by funext e; simp only [dm₁, Pi.add_apply, Pi.sub_apply]; abel
  have hdiv_cL₁ : ∀ v, div cL₁ v = div cL v - div dm₁ v := fun v => by
    rw [hcL₁, div_sub, div_add, div_bdry2, add_zero, Pi.sub_apply]
  have hdiv_ker : ∀ v, div c v = 0 → L.pi (div cL v) = 0 := fun v hv => by
    rw [← div_map L.pi, show (fun e => L.pi (cL e)) = c from funext fun e => L.pi_lift (c e), hv]
  have hB : 𝒜.braid a (c (pierceEdge p)) * 𝒜.braid b (c₁ (pierceEdge p)) = 𝒜.braid (a + b) (c (pierceEdge p)) := by
    simp only [c₁, Pi.add_apply, bdry2_single_pierceEdge, add_zero, 𝒜.braid_add_left']
  have hdiv_ab : ∀ v, div c v = 0 → L.rhat (div cL v) aL * L.rhat (div cL v) bL = L.rhat (div cL v) abL := fun v hv => by
    rw [← L.rhat_add_right, show aL + bL = abL + kab by simp [kab], L.rhat_add_right,
      L.rhat_ker_ker _ _ (hdiv_ker v hv) hkab, mul_one]
  dsimp only [wwPhase]; rw [← hc₂]
  change 𝒜.braid a (c (pierceEdge p)) * rhatU L cL da * star (rhatU L cL dm₁) * star (rhatU L da dm₁) *
      star (L.rhat (div cL (guardVerts p).1) aL) * L.rhat (div cL (guardVerts p).2) aL *
      (𝒜.braid b (c₁ (pierceEdge p)) * rhatU L cL₁ db * star (rhatU L cL₁ dm₂) * star (rhatU L db dm₂) *
      star (L.rhat (div cL₁ (guardVerts p).1) bL) * L.rhat (div cL₁ (guardVerts p).2) bL) =
    𝒜.braid (a + b) (c (pierceEdge p)) * rhatU L cL dab * star (rhatU L cL dm₁₂) * star (rhatU L dab dm₁₂) *
      star (L.rhat (div cL (guardVerts p).1) abL) * L.rhat (div cL (guardVerts p).2) abL
  clear_value cL₁ cL₂ dm₁ dm₂ dm₁₂
  rw [hdiv_cL₁, hdiv_cL₁, hcL₁, rhatU_sub_left, rhatU_add_left, rhatU_single_self, mul_one,
    rhatU_sub_left, rhatU_add_left, rhatU_ker_ker L hdm₁ hdm₂, star_one, mul_one,
    hdab_eq, hdm₁₂, rhatU_sub_right, rhatU_add_right, rhatU_sub_right, rhatU_add_right,
    rhatU_sub_left, rhatU_add_left, rhatU_sub_right, rhatU_add_right, rhatU_sub_right, rhatU_add_right,
    rhatU_sub_right, rhatU_add_right, rhatU_single_self L p aL kab, rhatU_single_self L p bL kab,
    rhatU_ker_ker L hdk_ker hdm₁, rhatU_ker_ker L hdk_ker hdm₂, rhatU_ker_ker L hdk_ker hdk_ker,
    L.rhat_sub_left, L.rhat_sub_left, ← hB, ← hdiv_ab _ hg.1, ← hdiv_ab _ hg.2]
  simp only [star_mul, star_star, star_one, mul_one]
  have hfl : star (rhatU L dm₁ db) * L.rhat (div dm₁ (guardVerts p).1) bL *
      star (L.rhat (div dm₁ (guardVerts p).2) bL) = star (rhatU L db dm₁) := rhatU_ker_flip L hdm₁ p bL
  have hck := rhatU_mul_star L cL dk
  clear_value aL bL abL kab da db dab dk cL c₁ c₂
  calc _ = (𝒜.braid a (c (pierceEdge p)) * 𝒜.braid b (c₁ (pierceEdge p)) *
        rhatU L cL da * rhatU L cL db * star (rhatU L cL dm₁) * star (rhatU L cL dm₂) *
        star (rhatU L da dm₁) * star (rhatU L da dm₂) * star (rhatU L db dm₂) *
        star (L.rhat (div cL (guardVerts p).1) aL) * star (L.rhat (div cL (guardVerts p).1) bL) *
        L.rhat (div cL (guardVerts p).2) aL * L.rhat (div cL (guardVerts p).2) bL) *
        (star (rhatU L dm₁ db) * L.rhat (div dm₁ (guardVerts p).1) bL * star (L.rhat (div dm₁ (guardVerts p).2) bL)) *
        1 := by ring
    _ = _ := by rw [hfl, ← hck]; ring

/-- Exact off-shell local commutativity of `wwPhase` for all plaquette pairs `p₁, p₂`. -/
theorem wwPhase_comm (p₁ p₂ : P Lx Ly Lz) (a b : A) {c : CfgWW A Lx Ly Lz} :
    wwPhase L p₁ a c * wwPhase L p₂ b (c + bdry2 (Pi.single p₁ a)) =
      wwPhase L p₂ b c * wwPhase L p₁ a (c + bdry2 (Pi.single p₂ b)) := by
  set aL := L.lift a; set bL := L.lift b
  set da := bdry2 (Pi.single p₁ aL); set db := bdry2 (Pi.single p₂ bL)
  set cL : E Lx Ly Lz → FVec L := fun e => L.lift (c e)
  set c₁ := c + bdry2 (Pi.single p₁ a); set c₂ := c + bdry2 (Pi.single p₂ b)
  set c₁₂ := c + bdry2 (Pi.single p₁ a) + bdry2 (Pi.single p₂ b)
  have hc₂₁ : c₂ + bdry2 (Pi.single p₁ a) = c₁₂ := by simp only [c₂, c₁₂]; abel
  set cL₁ : E Lx Ly Lz → FVec L := fun e => L.lift (c₁ e)
  set cL₂ : E Lx Ly Lz → FVec L := fun e => L.lift (c₂ e)
  set cL₁₂ : E Lx Ly Lz → FVec L := fun e => L.lift (c₁₂ e)
  set dm₁ := cL + da - cL₁; set dm₂ := cL + db - cL₂
  set dm₁' := cL₁ + db - cL₁₂; set dm₂' := cL₂ + da - cL₁₂; set dm₁₂ := cL + da + db - cL₁₂
  have hdm₁ : ∀ e, L.pi (dm₁ e) = 0 := dm_mem_ker L p₁ a c
  have hdm₂ : ∀ e, L.pi (dm₂ e) = 0 := dm_mem_ker L p₂ b c
  have hdm₁' : ∀ e, L.pi (dm₁' e) = 0 := dm_mem_ker L p₂ b c₁
  have hdm₂' : ∀ e, L.pi (dm₂' e) = 0 := fun e => by
    simpa only [dm₂', cL₂, cL₁₂, da, Pi.add_apply, Pi.sub_apply, ← hc₂₁] using dm_mem_ker L p₁ a c₂ e
  have h12a : dm₁' = dm₁₂ - dm₁ := by funext e; simp only [dm₁', dm₁₂, dm₁, Pi.add_apply, Pi.sub_apply]; abel
  have h12b : dm₂' = dm₁₂ - dm₂ := by funext e; simp only [dm₂', dm₁₂, dm₂, Pi.add_apply, Pi.sub_apply]; abel
  have hcL₁ : cL₁ = cL + da - dm₁ := by funext e; simp only [dm₁, Pi.add_apply, Pi.sub_apply]; abel
  have hcL₂ : cL₂ = cL + db - dm₂ := by funext e; simp only [dm₂, Pi.add_apply, Pi.sub_apply]; abel
  have hdiv1 : ∀ v, div cL₁ v = div cL v - div dm₁ v := fun v => by rw [hcL₁, div_sub, div_add, div_bdry2, add_zero, Pi.sub_apply]
  have hdiv2 : ∀ v, div cL₂ v = div cL v - div dm₂ v := fun v => by rw [hcL₂, div_sub, div_add, div_bdry2, add_zero, Pi.sub_apply]
  have hlink : 𝒜.braid b (bdry2 (Pi.single p₁ a) (pierceEdge p₂)) * rhatU L da db =
      𝒜.braid a (bdry2 (Pi.single p₂ b) (pierceEdge p₁)) * rhatU L db da := by
    have h1 := rhatK_symm_mul L (Pi.single p₁ aL) (Pi.single p₂ bL)
    have h2 := rhatK_symm_mul L (Pi.single p₂ bL) (Pi.single p₁ aL)
    rw [pi_single_lift, pi_single_lift, bCup_single_left] at h1 h2; rw [← h1, mul_comm, h2]
  have hfl1 : star (rhatU L dm₁ db) * L.rhat (div dm₁ (guardVerts p₂).1) bL *
      star (L.rhat (div dm₁ (guardVerts p₂).2) bL) = star (rhatU L db dm₁) := rhatU_ker_flip L hdm₁ p₂ bL
  have hfl2 : star (rhatU L dm₂ da) * L.rhat (div dm₂ (guardVerts p₁).1) aL *
      star (L.rhat (div dm₂ (guardVerts p₁).2) aL) = star (rhatU L da dm₂) := rhatU_ker_flip L hdm₂ p₁ aL
  have hs1 := star_rhatU_mul_sub L cL dm₁ dm₁₂; have hs2 := star_rhatU_mul_sub L da dm₁ dm₁₂
  have hs3 := star_rhatU_mul_sub L db dm₁ dm₁₂; have hs4 := star_rhatU_mul_sub L cL dm₂ dm₁₂
  have hs5 := star_rhatU_mul_sub L db dm₂ dm₁₂; have hs6 := star_rhatU_mul_sub L da dm₂ dm₁₂
  dsimp only [wwPhase]; rw [hc₂₁]
  change 𝒜.braid a (c (pierceEdge p₁)) * rhatU L cL da * star (rhatU L cL dm₁) * star (rhatU L da dm₁) *
      star (L.rhat (div cL (guardVerts p₁).1) aL) * L.rhat (div cL (guardVerts p₁).2) aL *
      (𝒜.braid b (c₁ (pierceEdge p₂)) * rhatU L cL₁ db * star (rhatU L cL₁ dm₁') * star (rhatU L db dm₁') *
      star (L.rhat (div cL₁ (guardVerts p₂).1) bL) * L.rhat (div cL₁ (guardVerts p₂).2) bL) =
    𝒜.braid b (c (pierceEdge p₂)) * rhatU L cL db * star (rhatU L cL dm₂) * star (rhatU L db dm₂) *
      star (L.rhat (div cL (guardVerts p₂).1) bL) * L.rhat (div cL (guardVerts p₂).2) bL *
      (𝒜.braid a (c₂ (pierceEdge p₁)) * rhatU L cL₂ da * star (rhatU L cL₂ dm₂') * star (rhatU L da dm₂') *
      star (L.rhat (div cL₂ (guardVerts p₁).1) aL) * L.rhat (div cL₂ (guardVerts p₁).2) aL)
  rw [show c₁ (pierceEdge p₂) = c (pierceEdge p₂) + bdry2 (Pi.single p₁ a) (pierceEdge p₂) from rfl,
    show c₂ (pierceEdge p₁) = c (pierceEdge p₁) + bdry2 (Pi.single p₂ b) (pierceEdge p₁) from rfl]
  clear_value aL bL da db cL c₁ c₂ c₁₂ cL₁ cL₂ cL₁₂ dm₁ dm₂ dm₁' dm₂' dm₁₂
  rw [𝒜.braid_add_right, 𝒜.braid_add_right, hdiv1, hdiv1, hdiv2, hdiv2, hcL₁, hcL₂,
    rhatU_sub_left, rhatU_add_left, rhatU_sub_left, rhatU_add_left,
    rhatU_sub_left, rhatU_add_left, rhatU_sub_left, rhatU_add_left,
    rhatU_ker_ker L hdm₁ hdm₁', rhatU_ker_ker L hdm₂ hdm₂',
    L.rhat_sub_left, L.rhat_sub_left, L.rhat_sub_left, L.rhat_sub_left, h12a, h12b]
  simp only [star_mul, star_star, star_one, mul_one]
  calc _ = (𝒜.braid a (c (pierceEdge p₁)) * 𝒜.braid b (c (pierceEdge p₂)) * rhatU L cL da * rhatU L cL db *
        star (L.rhat (div cL (guardVerts p₁).1) aL) * L.rhat (div cL (guardVerts p₁).2) aL *
        star (L.rhat (div cL (guardVerts p₂).1) bL) * L.rhat (div cL (guardVerts p₂).2) bL) *
        (𝒜.braid b (bdry2 (Pi.single p₁ a) (pierceEdge p₂)) * rhatU L da db) *
        (star (rhatU L cL dm₁) * star (rhatU L cL (dm₁₂ - dm₁))) *
        (star (rhatU L da dm₁) * star (rhatU L da (dm₁₂ - dm₁))) *
        ((star (rhatU L dm₁ db) * L.rhat (div dm₁ (guardVerts p₂).1) bL * star (L.rhat (div dm₁ (guardVerts p₂).2) bL)) *
         star (rhatU L db (dm₁₂ - dm₁))) := by ring
    _ = _ := by rw [hlink, hfl1, hs1, hs2, hs3, ← hs4, ← hs5, ← hs6, ← hfl2]; ring

/-- Strictly local guarded braided plaquette shift operator `B_p^a` on `HilbWW`. -/
def plaqShift (p : P Lx Ly Lz) (a : A) : OpWW A Lx Ly Lz where
  toFun ψ c :=
    if div c (guardVerts p).1 = 0 ∧ div c (guardVerts p).2 = 0 then
      wwPhase L p a (c - bdry2 (Pi.single p a)) * ψ (c - bdry2 (Pi.single p a))
    else 0
  map_add' _ _ := funext fun _ => by dsimp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := funext fun _ => by dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> [ring; simp]

lemma plaqShift_apply (p : P Lx Ly Lz) (a : A) (ψ : HilbWW A Lx Ly Lz) (c : CfgWW A Lx Ly Lz) :
    plaqShift L p a ψ c = if div c (guardVerts p).1 = 0 ∧ div c (guardVerts p).2 = 0 then
      wwPhase L p a (c - bdry2 (Pi.single p a)) * ψ (c - bdry2 (Pi.single p a)) else 0 := rfl

theorem plaqShift_mul (p : P Lx Ly Lz) (a b : A) :
    plaqShift L p b * plaqShift L p a = plaqShift L p (a + b) :=
  opWW_ext fun ψ c => by
    simp only [Module.End.mul_apply, plaqShift_apply, div_sub_bdry2_single]
    split_ifs with hg
    · set c₀ := c - bdry2 (Pi.single p (a + b))
      have hc1 : c - bdry2 (Pi.single p b) = c₀ + bdry2 (Pi.single p a) := by
        simp only [c₀, Pi.single_add, bdry2_add]; abel
      have hc2 : c - bdry2 (Pi.single p b) - bdry2 (Pi.single p a) = c₀ := by rw [hc1, add_sub_cancel_right]
      rw [hc2, ← mul_assoc, mul_comm (wwPhase L p b _), hc1,
        wwPhase_mul L p a b (by simpa [c₀, div_sub_bdry2_single] using hg)]
    · simp

theorem plaqShift_comm (p₁ p₂ : P Lx Ly Lz) (a b : A) :
    plaqShift L p₂ b * plaqShift L p₁ a = plaqShift L p₁ a * plaqShift L p₂ b :=
  opWW_ext fun ψ c => by
    simp only [Module.End.mul_apply, plaqShift_apply, div_sub_bdry2_single]
    by_cases h1 : div c (guardVerts p₁).1 = 0 ∧ div c (guardVerts p₁).2 = 0 <;>
      by_cases h2 : div c (guardVerts p₂).1 = 0 ∧ div c (guardVerts p₂).2 = 0 <;>
      simp only [h1, h2, and_self, ↓reduceIte, mul_zero]
    set c₀ := c - bdry2 (Pi.single p₁ a) - bdry2 (Pi.single p₂ b)
    have hc1 : c - bdry2 (Pi.single p₂ b) = c₀ + bdry2 (Pi.single p₁ a) := by simp only [c₀]; abel
    have hc2 : c - bdry2 (Pi.single p₁ a) = c₀ + bdry2 (Pi.single p₂ b) := by simp only [c₀]; abel
    have hc12 : c - bdry2 (Pi.single p₂ b) - bdry2 (Pi.single p₁ a) = c₀ := by simp only [c₀]; abel
    rw [hc12, hc1, hc2, ← mul_assoc, ← mul_assoc]; congr 1
    rw [mul_comm (wwPhase L p₂ b (c₀ + bdry2 (Pi.single p₁ a))),
      mul_comm (wwPhase L p₁ a (c₀ + bdry2 (Pi.single p₂ b))), wwPhase_comm L p₁ p₂ a b]

theorem vertexProj_plaqShift_comm (v : V Lx Ly Lz) (p : P Lx Ly Lz) (a : A) :
    vertexProj A Lx Ly Lz v * plaqShift L p a = plaqShift L p a * vertexProj A Lx Ly Lz v :=
  opWW_ext fun _ _ => by simp only [Module.End.mul_apply, vertexProj_apply, plaqShift_apply, div_sub_bdry2_single]; split_ifs <;> simp

theorem innerProdWW_plaqShift_left (p : P Lx Ly Lz) (a : A) (ψ φ : HilbWW A Lx Ly Lz) :
    innerProdWW (plaqShift L p a ψ) φ = innerProdWW ψ (plaqShift L p (-a) φ) := by
  unfold innerProdWW
  refine (Fintype.sum_equiv (Equiv.addRight (bdry2 (Pi.single p a))) _ _ fun c => ?_).symm
  simp only [Equiv.coe_addRight, plaqShift_apply, Pi.single_neg, bdry2_neg, sub_neg_eq_add, add_sub_cancel_right]
  rw [show div (c + bdry2 (Pi.single p a)) = div c by rw [div_add, div_bdry2, add_zero]]
  by_cases hg : div c (guardVerts p).1 = 0 ∧ div c (guardVerts p).2 = 0
  · rw [if_pos hg, if_pos hg, star_mul]
    have hinv : star (wwPhase L p a c) = wwPhase L p (-a) (c + bdry2 (Pi.single p a)) := by
      have hmul := wwPhase_mul L p a (-a) hg; rw [add_neg_cancel, wwPhase_zero] at hmul
      have hne : wwPhase L p a c ≠ 0 := fun h => zero_ne_one (by rw [h, zero_mul] at hmul; exact hmul)
      exact mul_left_cancel₀ hne (by rw [wwPhase_mul_star, hmul])
    rw [hinv]; ring
  · simp [hg]

/-- Braided plaquette orthogonal projector `B_p = (1 / |A|) ∑_{a ∈ A} B_p^a`. -/
noncomputable def plaqProj (p : P Lx Ly Lz) : OpWW A Lx Ly Lz :=
  ((1 : ℂ) / (Fintype.card A : ℂ)) • ∑ a : A, plaqShift L p a

lemma plaqShift_mul_plaqProj (p : P Lx Ly Lz) (a : A) : plaqShift L p a * plaqProj L p = plaqProj L p := by
  unfold plaqProj; rw [mul_smul_comm, Finset.mul_sum]; congr 1
  simp_rw [plaqShift_mul]; exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem plaqProj_sq (p : P Lx Ly Lz) : plaqProj L p * plaqProj L p = plaqProj L p := by
  have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  conv_lhs => arg 1; rw [plaqProj]
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun a _ => plaqShift_mul_plaqProj L p a,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (R := ℂ), smul_smul,
    show (1 : ℂ) / (Fintype.card A : ℂ) * (Fintype.card A : ℂ) = 1 by field_simp [hA], one_smul]

theorem plaqProj_comm (p₁ p₂ : P Lx Ly Lz) : plaqProj L p₁ * plaqProj L p₂ = plaqProj L p₂ * plaqProj L p₁ := by
  unfold plaqProj; rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.sum_mul]
  congr 1; congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => plaqShift_comm L p₂ p₁ a b

theorem vertexProj_plaqProj_comm (v : V Lx Ly Lz) (p : P Lx Ly Lz) :
    vertexProj A Lx Ly Lz v * plaqProj L p = plaqProj L p * vertexProj A Lx Ly Lz v := by
  unfold plaqProj; rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun a _ => vertexProj_plaqShift_comm L v p a

theorem innerProdWW_plaqProj (p : P Lx Ly Lz) (ψ φ : HilbWW A Lx Ly Lz) :
    innerProdWW (plaqProj L p ψ) φ = innerProdWW ψ (plaqProj L p φ) := by
  simp only [plaqProj, LinearMap.smul_apply, LinearMap.sum_apply, innerProdWW_smul_left,
    innerProdWW_smul_right, innerProdWW_sum_left, innerProdWW_sum_right,
    show star ((1 : ℂ) / (Fintype.card A : ℂ)) = (1 : ℂ) / (Fintype.card A : ℂ) by simp]
  congr 1
  exact (Finset.sum_congr rfl fun a _ => innerProdWW_plaqShift_left L p a ψ φ).trans
    (Fintype.sum_equiv (Equiv.neg A) _ _ fun _ => rfl)

/-- The 3+1D Abelian Walker–Wang lattice Hamiltonian `H_WW = ∑_v (1 - A_v) + ∑_p (1 - B_p)`. -/
noncomputable def H_WW : OpWW A Lx Ly Lz :=
  (∑ v : V Lx Ly Lz, (1 - vertexProj A Lx Ly Lz v)) + (∑ p : P Lx Ly Lz, (1 - plaqProj L p))

theorem innerProdWW_H_WW (ψ φ : HilbWW A Lx Ly Lz) :
    innerProdWW (H_WW L ψ) φ = innerProdWW ψ (H_WW L φ) := by
  simp only [H_WW, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.one_apply,
    innerProdWW_add_left, innerProdWW_add_right, innerProdWW_sum_left, innerProdWW_sum_right,
    innerProdWW_sub_left, innerProdWW_sub_right]
  congr 1
  · exact Finset.sum_congr rfl fun v _ => by rw [innerProdWW_vertexProj]
  · exact Finset.sum_congr rfl fun p _ => by rw [innerProdWW_plaqProj]

/-- Ground-state characterization: `H_WW ψ = 0` iff `A_v ψ = ψ` for all `v` and `B_p ψ = ψ` for all `p`. -/
theorem mem_ker_H_WW_iff_proj (ψ : HilbWW A Lx Ly Lz) :
    ψ ∈ LinearMap.ker (H_WW L) ↔
      (∀ v : V Lx Ly Lz, vertexProj A Lx Ly Lz v ψ = ψ) ∧ (∀ p : P Lx Ly Lz, plaqProj L p ψ = ψ) := by
  rw [LinearMap.mem_ker]; constructor
  · intro h0
    set sV := ∑ v : V Lx Ly Lz, (innerProdWW ((1 - vertexProj A Lx Ly Lz v) ψ) ((1 - vertexProj A Lx Ly Lz v) ψ)).re
    set sP := ∑ p : P Lx Ly Lz, (innerProdWW ((1 - plaqProj L p) ψ) ((1 - plaqProj L p) ψ)).re
    have hre : (innerProdWW ψ (H_WW L ψ)).re = 0 := by rw [h0, innerProdWW_zero_right]; rfl
    have hexp : (innerProdWW ψ (H_WW L ψ)).re = sV + sP := by
      simp only [H_WW, LinearMap.add_apply, LinearMap.sum_apply, innerProdWW_add_right, innerProdWW_sum_right,
        Complex.add_re, Complex.re_sum, sV, sP]
      congr 1
      · exact Finset.sum_congr rfl fun v _ => congrArg Complex.re (innerProdWW_one_sub_proj_eq (vertexProj_sq v) (innerProdWW_vertexProj v) ψ)
      · exact Finset.sum_congr rfl fun p _ => congrArg Complex.re (innerProdWW_one_sub_proj_eq (plaqProj_sq L p) (innerProdWW_plaqProj L p) ψ)
    have hnnV : 0 ≤ sV := Finset.sum_nonneg fun _ _ => innerProdWW_self_re_nonneg _
    have hnnP : 0 ≤ sP := Finset.sum_nonneg fun _ _ => innerProdWW_self_re_nonneg _
    have hV0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => innerProdWW_self_re_nonneg _).mp (show sV = 0 by linarith)
    have hP0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => innerProdWW_self_re_nonneg _).mp (show sP = 0 by linarith)
    refine ⟨fun v => ?_, fun p => ?_⟩
    · by_contra hne; have := innerProdWW_self_re_pos (sub_ne_zero.mpr (Ne.symm hne))
      have hv := hV0 v (Finset.mem_univ v); simp only [LinearMap.sub_apply, Module.End.one_apply] at hv; linarith
    · by_contra hne; have := innerProdWW_self_re_pos (sub_ne_zero.mpr (Ne.symm hne))
      have hp := hP0 p (Finset.mem_univ p); simp only [LinearMap.sub_apply, Module.End.one_apply] at hp; linarith
  · rintro ⟨hV, hP⟩
    simp only [H_WW, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.one_apply,
      hV, hP, sub_self, Finset.sum_const_zero, add_zero]

lemma plaqShift_eq_of_ker_H_WW {ψ : HilbWW A Lx Ly Lz} (hψ : ψ ∈ LinearMap.ker (H_WW L))
    (p : P Lx Ly Lz) (a : A) : plaqShift L p a ψ = ψ := by
  have hP := ((mem_ker_H_WW_iff_proj L ψ).mp hψ).2 p
  calc plaqShift L p a ψ = (plaqShift L p a * plaqProj L p) ψ := by rw [Module.End.mul_apply, hP]
    _ = plaqProj L p ψ := by rw [plaqShift_mul_plaqProj]
    _ = ψ := hP

/-! ### 3. Discrete 3D Chern–Simons Wavefunction `omegaWW` & Exact Shift Laws -/

/-- Discrete 3D Chern–Simons wavefunction `Ω(hL, fL)` for a divergence-free base 1-cycle lift `hL`
and 2-chain lift `fL`. -/
def omegaWW (hL : E Lx Ly Lz → FVec L) (fL : P Lx Ly Lz → FVec L) : ℂ :=
  let c : CfgWW A Lx Ly Lz := fun e => L.pi (hL e + bdry2 fL e)
  let cL : E Lx Ly Lz → FVec L := fun e => L.lift (c e)
  rhatK L fL fL * bCup (𝒜 := 𝒜) (fun p => L.pi (fL p)) (fun e => L.pi (hL e)) *
    rhatU L hL (bdry2 fL) * star (rhatU L cL (hL + bdry2 fL - cL))

lemma norm_omegaWW (hL : E Lx Ly Lz → FVec L) (fL : P Lx Ly Lz → FVec L) : ‖omegaWW L hL fL‖ = 1 := by simp [omegaWW, rhatK, bCup, L.norm_rhat, 𝒜.norm_braid, norm_rhatU]
lemma omegaWW_mul_star (hL : E Lx Ly Lz → FVec L) (fL : P Lx Ly Lz → FVec L) : omegaWW L hL fL * star (omegaWW L hL fL) = 1 := by
  simpa [Complex.star_def, Complex.normSq_eq_norm_sq, norm_omegaWW L hL fL] using Complex.mul_conj (omegaWW L hL fL)
lemma omegaWW_zero (hL : E Lx Ly Lz → FVec L) (h0 : ∀ e, hL e = L.lift (L.pi (hL e))) : omegaWW L hL 0 = 1 := by
  have hm : hL - (fun e => L.lift (L.pi (hL e))) = 0 := funext fun e => by rw [Pi.sub_apply, Pi.zero_apply, ← h0 e, sub_self]
  simp [omegaWW, rhatK, bCup, L.rhat_zero_left, 𝒜.braid_zero_left, bdry2_zero, rhatU_zero_right, hm]

/-- Exact plaquette shift law: `Ω(hL, fL + δ_p aL) = wwPhase L p a c * Ω(hL, fL)`. -/
theorem omegaWW_shift_plaq {hL : E Lx Ly Lz → FVec L} (hh : div hL = 0) (fL : P Lx Ly Lz → FVec L)
    (p : P Lx Ly Lz) (a : A) :
    omegaWW L hL (fL + Pi.single p (L.lift a)) =
      wwPhase L p a (fun e => L.pi (hL e + bdry2 fL e)) * omegaWW L hL fL := by
  set aL : FVec L := L.lift a; set g : P Lx Ly Lz → FVec L := Pi.single p aL; set dg := bdry2 g
  set c : CfgWW A Lx Ly Lz := fun e => L.pi (hL e + bdry2 fL e)
  set c' : CfgWW A Lx Ly Lz := fun e => L.pi (hL e + bdry2 (fL + g) e)
  have hpi_g : (fun q => L.pi (g q)) = Pi.single p a := pi_single_lift L p a
  have hc' : c' = c + bdry2 (Pi.single p a) := by
    funext e; simp only [c', c, bdry2_add, Pi.add_apply, map_add, ← bdry2_map L.pi, hpi_g]; abel
  set cL : E Lx Ly Lz → FVec L := fun e => L.lift (c e); set cL' : E Lx Ly Lz → FVec L := fun e => L.lift (c' e)
  set m := hL + bdry2 fL - cL; set m' := hL + bdry2 (fL + g) - cL'; set dm := cL + dg - cL'
  have hm_ker : ∀ e, L.pi (m e) = 0 := fun e => by simp [m, cL, c, L.pi_lift]
  have hdm_ker : ∀ e, L.pi (dm e) = 0 := fun e => by
    simpa only [dm, cL, cL', dg, g, aL, Pi.add_apply, Pi.sub_apply, hc'] using dm_mem_ker L p a c e
  have hm' : m' = m + dm := by funext e; simp only [m', m, dm, bdry2_add, Pi.add_apply, Pi.sub_apply]; abel
  have hcL' : cL' = cL + dg - dm := by funext e; simp only [dm, Pi.add_apply, Pi.sub_apply]; abel
  have hsum_cm : hL + bdry2 fL = cL + m := by funext e; simp only [m, Pi.add_apply, Pi.sub_apply]; abel
  have hdiv_m : div m = -div cL := by rw [div_sub, div_add, hh, div_bdry2, add_zero, zero_sub]
  have hflip : rhatU L m dg * star (rhatU L dg m) =
      star (L.rhat (div cL (guardVerts p).1) aL) * L.rhat (div cL (guardVerts p).2) aL := by
    have hker : L.pi (adjUL m p) = 0 := by rw [← adjUL_map L.pi]; simp [adjUL, div, hm_ker]
    rw [rhatU_bdry2_single_right, rhatU_bdry2_single_left, L.rhat_flip_ker (k := adjUL m p) (x := aL) hker,
      ← L.rhat_add_left,
      show adjUR m p + adjUL m p = -(div cL (guardVerts p).1 - div cL (guardVerts p).2) by
        rw [add_comm, adjUL_add_adjUR, hdiv_m]; simp [Pi.neg_apply]; abel,
      L.rhat_neg_left, L.rhat_sub_left, star_mul, star_star]; exact mul_comm _ _
  dsimp only [omegaWW, wwPhase]; rw [← hc']
  change rhatK L (fL + g) (fL + g) * bCup (𝒜 := 𝒜) (fun q => L.pi ((fL + g) q)) (fun e => L.pi (hL e)) *
      rhatU L hL (bdry2 (fL + g)) * star (rhatU L cL' m') =
    𝒜.braid a (c (pierceEdge p)) * rhatU L cL dg * star (rhatU L cL dm) * star (rhatU L dg dm) *
      star (L.rhat (div cL (guardVerts p).1) aL) * L.rhat (div cL (guardVerts p).2) aL *
      (rhatK L fL fL * bCup (𝒜 := 𝒜) (fun q => L.pi (fL q)) (fun e => L.pi (hL e)) *
        rhatU L hL (bdry2 fL) * star (rhatU L cL m))
  rw [rhatK_add_left, rhatK_add_right, rhatK_add_right, rhatK_single_self, mul_one,
    show (fun q => L.pi ((fL + g) q)) = (fun q => L.pi (fL q)) + (fun q => L.pi (g q)) from funext fun q => map_add _ _ _,
    bCup_add_left, bdry2_add, rhatU_add_right, hcL', hm',
    rhatU_sub_left, rhatU_add_left, rhatU_add_right, rhatU_add_right, rhatU_add_right,
    rhatU_ker_ker L hdm_ker hm_ker, rhatU_ker_ker L hdm_ker hdm_ker, mul_one, star_one, mul_one]
  have hBU : rhatU L (bdry2 fL) dg * rhatU L hL dg = rhatU L cL dg * rhatU L m dg := by
    rw [← rhatU_add_left, add_comm, hsum_cm, rhatU_add_left]
  have hBtot : bCup (𝒜 := 𝒜) (fun q => L.pi (g q)) (bdry2 (fun q => L.pi (fL q))) *
      bCup (𝒜 := 𝒜) (fun q => L.pi (g q)) (fun e => L.pi (hL e)) = 𝒜.braid a (c (pierceEdge p)) := by
    rw [← bCup_add_right, hpi_g, bCup_single_left]; congr 1; simp only [Pi.add_apply, c, map_add, bdry2_map L.pi, add_comm]
  have hKmul : rhatK L fL g * rhatK L g fL =
      bCup (𝒜 := 𝒜) (fun q => L.pi (g q)) (bdry2 (fun q => L.pi (fL q))) * rhatU L (bdry2 fL) dg :=
    rhatK_symm_mul L fL g
  rw [show rhatU L hL (bdry2 g) = rhatU L hL dg from rfl]
  simp only [star_mul]
  clear_value aL g dg c c' cL cL' m m' dm
  calc _ = (rhatK L fL fL * bCup (𝒜 := 𝒜) (fun q => L.pi (fL q)) (fun e => L.pi (hL e)) *
        rhatU L hL (bdry2 fL) * star (rhatU L cL m)) * (rhatK L fL g * rhatK L g fL) *
        bCup (𝒜 := 𝒜) (fun q => L.pi (g q)) (fun e => L.pi (hL e)) * rhatU L hL dg *
        star (rhatU L cL dm) * star (rhatU L dg m) * star (rhatU L dg dm) := by ring
    _ = (rhatK L fL fL * bCup (𝒜 := 𝒜) (fun q => L.pi (fL q)) (fun e => L.pi (hL e)) *
        rhatU L hL (bdry2 fL) * star (rhatU L cL m)) *
        (bCup (𝒜 := 𝒜) (fun q => L.pi (g q)) (bdry2 (fun q => L.pi (fL q))) *
         bCup (𝒜 := 𝒜) (fun q => L.pi (g q)) (fun e => L.pi (hL e))) *
        (rhatU L (bdry2 fL) dg * rhatU L hL dg) * star (rhatU L cL dm) * star (rhatU L dg m) * star (rhatU L dg dm) := by
      rw [hKmul]; ring
    _ = (rhatK L fL fL * bCup (𝒜 := 𝒜) (fun q => L.pi (fL q)) (fun e => L.pi (hL e)) *
        rhatU L hL (bdry2 fL) * star (rhatU L cL m)) * 𝒜.braid a (c (pierceEdge p)) * rhatU L cL dg *
        (rhatU L m dg * star (rhatU L dg m)) * star (rhatU L cL dm) * star (rhatU L dg dm) := by rw [hBtot, hBU]; ring
    _ = _ := by rw [hflip]; ring

/-- Lift-invariance of `omegaWW`: shifting `fL` by `k ∈ ker π` leaves `omegaWW` unchanged. -/
theorem omegaWW_shift_ker (hL : E Lx Ly Lz → FVec L) (fL k : P Lx Ly Lz → FVec L)
    (hk : ∀ p, L.pi (k p) = 0) : omegaWW L hL (fL + k) = omegaWW L hL fL := by
  have hdk : ∀ e, L.pi (bdry2 k e) = 0 := fun e => by
    rw [← bdry2_map L.pi, show (fun p => L.pi (k p)) = 0 from funext hk, bdry2_zero, Pi.zero_apply]
  set c : CfgWW A Lx Ly Lz := fun e => L.pi (hL e + bdry2 fL e)
  set cL : E Lx Ly Lz → FVec L := fun e => L.lift (c e); set m := hL + bdry2 fL - cL
  have hcL' : (fun e => L.lift (L.pi (hL e + bdry2 (fL + k) e))) = cL := funext fun e => by
    simp [cL, c, bdry2_add, map_add, hdk e]
  have hm : ∀ e, L.pi (m e) = 0 := fun e => by simp [m, cL, c, L.pi_lift]
  have hkk : rhatK L k k = 1 := Finset.prod_eq_one fun p _ => L.rhat_ker_ker _ _ (hk p) (hdk _)
  have hb0 : bCup (𝒜 := 𝒜) (fun p => L.pi (k p)) (fun e => L.pi (hL e)) = 1 := by simp [bCup, hk, 𝒜.braid_zero_left]
  have hb1 : bCup (𝒜 := 𝒜) (fun p => L.pi (k p)) (bdry2 (fun p => L.pi (fL p))) = 1 := by simp [bCup, hk, 𝒜.braid_zero_left]
  have hK := rhatK_symm_mul L fL k; rw [hb1, one_mul] at hK
  have hsum_cm : hL + bdry2 fL = cL + m := by funext e; simp only [m, Pi.add_apply, Pi.sub_apply]; abel
  dsimp only [omegaWW]; rw [hcL']
  change rhatK L (fL + k) (fL + k) * bCup (𝒜 := 𝒜) (fun p => L.pi ((fL + k) p)) (fun e => L.pi (hL e)) *
      rhatU L hL (bdry2 (fL + k)) * star (rhatU L cL (hL + bdry2 (fL + k) - cL)) =
    rhatK L fL fL * bCup (𝒜 := 𝒜) (fun p => L.pi (fL p)) (fun e => L.pi (hL e)) * rhatU L hL (bdry2 fL) * star (rhatU L cL m)
  rw [rhatK_add_left, rhatK_add_right, rhatK_add_right, hkk, mul_one,
    show (fun p => L.pi ((fL + k) p)) = (fun p => L.pi (fL p)) + (fun p => L.pi (k p)) from funext fun _ => map_add _ _ _,
    bCup_add_left, hb0, mul_one, bdry2_add, rhatU_add_right,
    show hL + (bdry2 fL + bdry2 k) - cL = m + bdry2 k by simp only [m]; abel, rhatU_add_right, star_mul]
  calc _ = (rhatK L fL fL * bCup (𝒜 := 𝒜) (fun p => L.pi (fL p)) (fun e => L.pi (hL e)) *
        rhatU L hL (bdry2 fL) * star (rhatU L cL m)) *
        ((rhatK L fL k * rhatK L k fL) * rhatU L hL (bdry2 k) * star (rhatU L cL (bdry2 k))) := by ring
    _ = _ := by
      rw [hK, ← rhatU_add_left, add_comm (bdry2 fL), hsum_cm, rhatU_add_left, rhatU_ker_ker L hm hdk,
        mul_one, rhatU_mul_star, mul_one]

/-- 3-cube invariance of `omegaWW`: shifting `fL` by `bdry3 q` leaves `omegaWW` unchanged. -/
theorem omegaWW_shift_bdry3 {hL : E Lx Ly Lz → FVec L} (hh : div hL = 0) (fL : P Lx Ly Lz → FVec L)
    (q : V Lx Ly Lz → FVec L) : omegaWW L hL (fL + bdry3 q) = omegaWW L hL fL := by
  have h0 : bdry2 (bdry3 q) = 0 := bdry2_bdry3 q
  have hdivA : div (fun e => L.pi (hL e)) = 0 := funext fun v => by rw [div_map, hh]; simp
  have hpi : (fun p => L.pi ((fL + bdry3 q) p)) = (fun p => L.pi (fL p)) + bdry3 (fun v => L.pi (q v)) :=
    funext fun p => by rw [Pi.add_apply, map_add, ← bdry3_map L.pi, Pi.add_apply]
  unfold omegaWW
  simp only [bdry2_add, h0, add_zero, rhatK_add_left, rhatK_add_right, rhatK_bdry3_left, hpi,
    bCup_add_left, bCup_bdry3_left _ hdivA, mul_one]
  rw [show rhatK L fL (bdry3 q) = 1 from Finset.prod_eq_one fun p _ => by rw [h0, Pi.zero_apply, L.rhat_zero_right], mul_one]

/-- **2-Torus Slice Braiding Monodromy of `omegaWW`:** shifting `fL` by `canonSlice` multiplies
`omegaWW` by `B(ax, hx) * B(ay, hy) * B(az, hz)`. -/
theorem omegaWW_shift_canonSlice (hx hy hz : A) (fL : P Lx Ly Lz → FVec L) (ax ay az : A) :
    let hL : E Lx Ly Lz → FVec L := fun e => L.lift (canonCycle hx hy hz e)
    omegaWW L hL (fL + canonSlice (L.lift ax) (L.lift ay) (L.lift az)) =
      𝒜.braid ax hx * 𝒜.braid ay hy * 𝒜.braid az hz * omegaWW L hL fL := by
  intro hL; set s := canonSlice (Lx := Lx) (Ly := Ly) (Lz := Lz) (L.lift ax) (L.lift ay) (L.lift az)
  have h0 : bdry2 s = 0 := bdry2_canonSlice _ _ _
  have hpi_s : (fun p => L.pi (s p)) = canonSlice ax ay az := funext fun ⟨⟨x, y, z⟩, d⟩ => by
    fin_cases d <;> dsimp [s, canonSlice] <;> split_ifs <;> simp [L.pi_lift]
  have hKsf : rhatK L s fL = 1 := by
    have hK := rhatK_symm_mul L s fL
    rw [h0, rhatU_zero_left, mul_one,
      show rhatK L fL s = 1 from Finset.prod_eq_one fun p _ => by rw [h0, Pi.zero_apply, L.rhat_zero_right],
      mul_one, hpi_s, bdry2_canonSlice, show bCup (𝒜 := 𝒜) (fun p => L.pi (fL p)) 0 = 1 by
        simp [bCup, 𝒜.braid_zero_right]] at hK
    exact hK
  have hpi_h : (fun e => L.pi (hL e)) = canonCycle hx hy hz := funext fun e => L.pi_lift _
  unfold omegaWW
  simp only [bdry2_add, h0, add_zero, rhatK_add_left, rhatK_add_right, hKsf,
    show rhatK L fL s = 1 from Finset.prod_eq_one fun p _ => by rw [h0, Pi.zero_apply, L.rhat_zero_right],
    show rhatK L s s = 1 from Finset.prod_eq_one fun p _ => by rw [h0, Pi.zero_apply, L.rhat_zero_right], mul_one,
    show (fun p => L.pi ((fL + s) p)) = (fun p => L.pi (fL p)) + (fun p => L.pi (s p)) from funext fun _ => map_add _ _ _,
    bCup_add_left, hpi_h, hpi_s, bCup_canonSlice_canonCycle]
  ring

end Hamiltonian

end EverythingIsALie.Gauge.WalkerWang3D
