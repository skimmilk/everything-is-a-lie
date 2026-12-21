/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.WalkerWang3DGSDAndGap

/-!
# 3+1D Abelian Walker–Wang Bulk Confinement/Deconfinement, Concrete Benchmarks & Master Theorem

Completes the 3+1D Abelian Walker–Wang lattice formalization on arbitrary periodic 3-tori
`T³(Lx, Ly, Lz)` (`2 ≤ Lx, Ly, Lz`) by proving:

1. **Bulk Confinement vs. Deconfinement (`stringOpX_comm_all_plaq_iff`):** A dressed 1D
   non-contractible ribbon string operator `W_X^a` commutes with all braided plaquette projectors
   `B_p` on the divergence-free subspace `V_div` iff `a ∈ 𝒜.mugerCenter`.
2. **Concrete Pre-Modular & Modular Benchmarks:**
   - Semion `U(1)_2` (`IsModular`, `GSD = 1`).
   - 3-Fermion `SO(8)_1` (`IsModular`, `GSD = 1`).
   - 2D Toric Code `𝒟(ℤ₂)` (`IsModular`, `GSD = 1`).
   - Transparent fermion `sVec = {1, ψ}` (`mugerCenter = ⊤`, `GSD = 8`).
   - Untwisted `Vec_{ℤ_N}` (`mugerCenter = ⊤`, `GSD = N³`).
3. **Master Theorem (`walker_wang_3d_modularity_dichotomy_master`).**
-/

namespace EverythingIsALie.Gauge.WalkerWang3D

open EverythingIsALie.Gauge.ToricCode3DZN

/-! ### 1. Bulk Confinement vs. Deconfinement of Dressed 1D String Operators -/

section StringOperators
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {𝒜 : AbelianPreModular A}
  (L : FreeLift 𝒜) {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Crossing phase for the dressed non-contractible `x`-loop string operator of charge `a`. -/
def stringPhaseX (a : A) (c : CfgWW A Lx Ly Lz) : ℂ :=
  let γ := canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) a 0 0
  let γL : E Lx Ly Lz → FVec L := fun e => L.lift (γ e)
  let cL : E Lx Ly Lz → FVec L := fun e => L.lift (c e)
  let cL' : E Lx Ly Lz → FVec L := fun e => L.lift ((c + γ) e)
  let dm := cL + γL - cL'
  rhatU L γL cL * star (rhatU L cL dm) * star (rhatU L γL dm)

lemma norm_stringPhaseX (a : A) (c : CfgWW A Lx Ly Lz) : ‖stringPhaseX L a c‖ = 1 := by
  simp [stringPhaseX, norm_rhatU]

/-- Dressed 1D ribbon string operator `W_X^a` along the non-contractible `x`-cycle `canonCycle a 0 0`. -/
def stringOpX (a : A) : OpWW A Lx Ly Lz where
  toFun ψ c := stringPhaseX L a (c - canonCycle a 0 0) * ψ (c - canonCycle a 0 0)
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' _ _ := funext fun _ => by simp [smul_eq_mul]; ring

theorem vertexProj_stringOpX_comm (v : V Lx Ly Lz) (a : A) :
    vertexProj A Lx Ly Lz v * stringOpX L a = stringOpX L a * vertexProj A Lx Ly Lz v :=
  opWW_ext fun ψ c => by
    simp only [Module.End.mul_apply, vertexProj_apply, stringOpX, LinearMap.coe_mk, AddHom.coe_mk,
      div_sub, div_canonCycle, sub_zero]; split_ifs <;> simp

/-- Exact braiding commutation relation between `B_p^b` and `W_X^a` on all of `HilbWW`. -/
theorem plaqShift_stringOpX_comm (p : P Lx Ly Lz) (a b : A) :
    plaqShift L p b * stringOpX L a =
      𝒜.braid b (canonCycle a 0 0 (pierceEdge p)) • (stringOpX L a * plaqShift L p b) := by
  refine opWW_ext fun ψ c => ?_
  set γ := canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) a 0 0
  simp only [Module.End.mul_apply, plaqShift_apply, stringOpX, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, div_sub, div_canonCycle, sub_zero]
  by_cases hg : div c (guardVerts p).1 = 0 ∧ div c (guardVerts p).2 = 0
  · rw [if_pos hg, if_pos hg]
    set c₀ := c - γ - bdry2 (Pi.single p b)
    have hc1 : c - bdry2 (Pi.single p b) = c₀ + γ := by simp only [c₀]; abel
    have hc2 : c - γ = c₀ + bdry2 (Pi.single p b) := by simp only [c₀]; abel
    have hc12 : c - bdry2 (Pi.single p b) - γ = c₀ := by simp only [c₀]; abel
    rw [show c - canonCycle a 0 0 = c - γ from rfl, hc12, hc1, hc2, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 1
    set γL : E Lx Ly Lz → FVec L := canonCycleL L a 0 0
    have hdiv_γL : div γL = 0 := div_canonCycleL L a 0 0
    set bL := L.lift b; set db := bdry2 (Pi.single p bL)
    set cL₀ : E Lx Ly Lz → FVec L := fun e => L.lift (c₀ e)
    set cL₁ : E Lx Ly Lz → FVec L := fun e => L.lift ((c₀ + γ) e)
    set cL₂ : E Lx Ly Lz → FVec L := fun e => L.lift ((c₀ + bdry2 (Pi.single p b)) e)
    set cL₁₂ : E Lx Ly Lz → FVec L := fun e => L.lift (c e)
    have hcsum1 : c₀ + γ + bdry2 (Pi.single p b) = c := by simp only [c₀]; abel
    have hcsum2 : c₀ + bdry2 (Pi.single p b) + γ = c := by simp only [c₀]; abel
    set dmγ := cL₀ + γL - cL₁; set dmb := cL₀ + db - cL₂
    set dmγ' := cL₂ + γL - cL₁₂; set dmb' := cL₁ + db - cL₁₂; set dm₁₂ := cL₀ + γL + db - cL₁₂
    have hdmγ : ∀ e, L.pi (dmγ e) = 0 := fun e => by simp [dmγ, cL₀, cL₁, γL, γ, canonCycleL, L.pi_lift]
    have hdmb : ∀ e, L.pi (dmb e) = 0 := fun e => by
      simp [dmb, cL₀, cL₂, db, ← bdry2_map L.pi, show (fun q => L.pi ((Pi.single p bL : P Lx Ly Lz → FVec L) q)) =
        Pi.single p b from funext fun q => by by_cases hq : q = p <;> simp [hq, bL, L.pi_lift], L.pi_lift]
    have hdmγ' : ∀ e, L.pi (dmγ' e) = 0 := fun e => by
      have := congrFun hcsum2 e; simp [dmγ', cL₂, cL₁₂, γL, γ, canonCycleL, L.pi_lift, ← this]
    have hdmb' : ∀ e, L.pi (dmb' e) = 0 := fun e => by
      have := congrFun hcsum1 e
      simp [dmb', cL₁, cL₁₂, db, ← bdry2_map L.pi, show (fun q => L.pi ((Pi.single p bL : P Lx Ly Lz → FVec L) q)) =
        Pi.single p b from funext fun q => by by_cases hq : q = p <;> simp [hq, bL, L.pi_lift], L.pi_lift, ← this]
    have h12γ : dmb' = dm₁₂ - dmγ := by funext e; simp only [dmb', dm₁₂, dmγ, Pi.add_apply, Pi.sub_apply]; abel
    have h12b : dmγ' = dm₁₂ - dmb := by funext e; simp only [dmγ', dm₁₂, dmb, Pi.add_apply, Pi.sub_apply]; abel
    have hcL₁ : cL₁ = cL₀ + γL - dmγ := by funext e; simp only [dmγ, Pi.add_apply, Pi.sub_apply]; abel
    have hcL₂ : cL₂ = cL₀ + db - dmb := by funext e; simp only [dmb, Pi.add_apply, Pi.sub_apply]; abel
    have hdiv1 : ∀ v, div cL₁ v = div cL₀ v - div dmγ v := fun v => by rw [hcL₁, div_sub, div_add, hdiv_γL, add_zero, Pi.sub_apply]
    have hfl : star (rhatU L dmγ db) * L.rhat (div dmγ (guardVerts p).1) bL *
        star (L.rhat (div dmγ (guardVerts p).2) bL) = star (rhatU L db dmγ) := by
      have hker : L.pi (adjUL dmγ p) = 0 := by rw [← adjUL_map L.pi]; simp [adjUL, div, hdmγ]
      rw [rhatU_bdry2_single_right, rhatU_bdry2_single_left, L.rhat_flip_ker (k := adjUL dmγ p) (x := bL) hker,
        ← L.rhat_neg_left, ← L.rhat_add_left, ← L.rhat_sub_left]
      congr 1; have := adjUL_add_adjUR dmγ p; linear_combination -this
    have hss : ∀ x a' b' : E Lx Ly Lz → FVec L,
        star (rhatU L x a') * star (rhatU L x (b' - a')) = star (rhatU L x b') := fun x a' b' => by
      rw [← star_mul, ← rhatU_add_right, sub_add_cancel]
    have hs1 := hss cL₀ dmγ dm₁₂; have hs2 := hss γL dmγ dm₁₂; have hs3 := hss db dmγ dm₁₂
    have hs4 := hss cL₀ dmb dm₁₂; have hs5 := hss db dmb dm₁₂; have hs6 := hss γL dmb dm₁₂
    dsimp only [wwPhase, stringPhaseX]; rw [hcsum1, hcsum2]
    change 𝒜.braid b ((c₀ + γ) (pierceEdge p)) * rhatU L cL₁ db * star (rhatU L cL₁ dmb') * star (rhatU L db dmb') *
        star (L.rhat (div cL₁ (guardVerts p).1) bL) * L.rhat (div cL₁ (guardVerts p).2) bL *
        (rhatU L γL cL₀ * star (rhatU L cL₀ dmγ) * star (rhatU L γL dmγ)) =
      𝒜.braid b (γ (pierceEdge p)) * (rhatU L γL cL₂ * star (rhatU L cL₂ dmγ') * star (rhatU L γL dmγ')) *
        (𝒜.braid b (c₀ (pierceEdge p)) * rhatU L cL₀ db * star (rhatU L cL₀ dmb) * star (rhatU L db dmb) *
        star (L.rhat (div cL₀ (guardVerts p).1) bL) * L.rhat (div cL₀ (guardVerts p).2) bL)
    clear_value γL bL db cL₀ cL₁ cL₂ cL₁₂ dmγ dmb dmγ' dmb' dm₁₂
    rw [Pi.add_apply, 𝒜.braid_add_right, hdiv1, hdiv1, hcL₁, hcL₂,
      rhatU_sub_left, rhatU_add_left, rhatU_sub_left, rhatU_add_left, rhatU_ker_ker L hdmγ hdmb',
      rhatU_sub_right, rhatU_add_right, rhatU_sub_left, rhatU_add_left, rhatU_ker_ker L hdmb hdmγ',
      L.rhat_sub_left, L.rhat_sub_left, h12γ, h12b]
    simp only [star_mul, star_star, star_one, mul_one]
    calc _ = (𝒜.braid b (c₀ (pierceEdge p)) * 𝒜.braid b (γ (pierceEdge p)) * rhatU L cL₀ db * rhatU L γL db *
          rhatU L γL cL₀ * star (L.rhat (div cL₀ (guardVerts p).1) bL) * L.rhat (div cL₀ (guardVerts p).2) bL) *
          (star (rhatU L cL₀ dmγ) * star (rhatU L cL₀ (dm₁₂ - dmγ))) *
          (star (rhatU L γL dmγ) * star (rhatU L γL (dm₁₂ - dmγ))) *
          ((star (rhatU L dmγ db) * L.rhat (div dmγ (guardVerts p).1) bL * star (L.rhat (div dmγ (guardVerts p).2) bL)) *
           star (rhatU L db (dm₁₂ - dmγ))) := by ring
      _ = _ := by rw [hfl, hs1, hs2, hs3, ← hs4, ← hs5, ← hs6]; ring
  · rw [if_neg hg, if_neg hg, mul_zero, mul_zero]

/-- **Bulk Confinement vs. Deconfinement Theorem:** a non-contractible string operator `W_X^a`
commutes with all braided plaquette projectors `B_p` on the divergence-free subspace `V_div`
if and only if `a` lies in the Müger center `Z₂(𝒜)`. -/
theorem stringOpX_comm_all_plaq_iff (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) (a : A) :
    (∀ (p : P Lx Ly Lz) (ψ : HilbWW A Lx Ly Lz), (∀ v, vertexProj A Lx Ly Lz v ψ = ψ) →
      plaqProj L p (stringOpX L a ψ) = stringOpX L a (plaqProj L p ψ)) ↔ a ∈ 𝒜.mugerCenter := by
  constructor
  · intro hcomm
    let ψ₀ := gsVecWW L hLx hLy hLz 0
    have hψ₀ : ψ₀ ∈ LinearMap.ker (H_WW L) := gsVecWW_mem_ker L hLx hLy hLz 0
    have hV₀ : ∀ v, vertexProj A Lx Ly Lz v ψ₀ = ψ₀ := ((mem_ker_H_WW_iff_proj L ψ₀).mp hψ₀).1
    let p₀ : P Lx Ly Lz := ((0, -1, -1), 0)
    have hpierce : canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) a 0 0 (pierceEdge p₀) = a := by
      simp [p₀, pierceEdge, stepBack, canonCycle]
    have heq := hcomm p₀ ψ₀ hV₀
    rw [((mem_ker_H_WW_iff_proj L ψ₀).mp hψ₀).2 p₀] at heq
    have hlhs : plaqProj L p₀ (stringOpX L a ψ₀) =
        (((1 : ℂ) / (Fintype.card A : ℂ)) * ∑ b : A, 𝒜.braid b a) • stringOpX L a ψ₀ := by
      simp only [plaqProj, LinearMap.smul_apply, LinearMap.sum_apply]
      have hterm : ∀ b : A, plaqShift L p₀ b (stringOpX L a ψ₀) = 𝒜.braid b a • stringOpX L a ψ₀ := fun b => by
        have h1 := congrFun (congrArg DFunLike.coe (plaqShift_stringOpX_comm L p₀ a b)) ψ₀
        simpa only [Module.End.mul_apply, LinearMap.smul_apply, hpierce, plaqShift_eq_of_ker_H_WW L hψ₀ p₀ b] using h1
      simp_rw [hterm, ← Finset.sum_smul, smul_smul]
    rw [hlhs, 𝒜.sum_braid_eq] at heq
    by_contra hnot
    rw [if_neg hnot, mul_zero, zero_smul] at heq
    have hv := congrFun heq (canonCycle a 0 0)
    simp only [Pi.zero_apply, stringOpX, LinearMap.coe_mk, AddHom.coe_mk, sub_self] at hv
    have h1 : gsVecWW L hLx hLy hLz 0 0 = 1 := by
      have h0 : gsVecWW L hLx hLy hLz 0 (canonCycle 0 0 0) = 1 := by
        simpa using gsVecWW_apply_canonCycle L hLx hLy hLz 0 0
      rwa [canonCycle_zero_eq (A := A) (Lx := Lx) (Ly := Ly) (Lz := Lz)] at h0
    have hnorm : ‖stringPhaseX L a (0 : CfgWW A Lx Ly Lz) * ψ₀ 0‖ = 1 := by simp [ψ₀, h1, norm_stringPhaseX]
    rw [← hv, norm_zero] at hnorm; exact zero_ne_one hnorm
  · intro ha p ψ _
    have hbr : ∀ b : A, 𝒜.braid b (canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) a 0 0 (pierceEdge p)) = 1 := fun b => by
      rcases p with ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> simp [pierceEdge, stepBack, canonCycle, 𝒜.braid_zero_right]
      split_ifs
      · rw [𝒜.braid_symm]; exact ha b
      · exact 𝒜.braid_zero_right b
    have h1 : plaqProj L p * stringOpX L a = stringOpX L a * plaqProj L p := by
      unfold plaqProj; rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun b _ => by rw [plaqShift_stringOpX_comm, hbr b, one_smul]
    exact congrFun (congrArg DFunLike.coe h1) ψ

end StringOperators

/-! ### 2. Concrete Pre-Modular & Modular Category Benchmarks -/

private def signC (z : ℤ) : ℂ := (z : ℂ)
private lemma signC_mul (x y : ℤ) : signC x * signC y = signC (x * y) := by simp [signC]
private lemma star_signC (x : ℤ) : star (signC x) = signC x := by simp [signC]
private lemma signC_eq_one (x : ℤ) : signC x = 1 ↔ x = 1 := by dsimp only [signC]; exact Int.cast_eq_one

/-- Semion `U(1)_2` modular category: `A = ℤ₂`, `θ(0) = 1`, `θ(1) = i`. -/
def semionCategory : AbelianPreModular (ZMod 2) where
  theta a := if a = 0 then 1 else Complex.I
  theta_zero := by simp
  norm_theta a := by split_ifs <;> simp
  theta_neg a := by
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    rw [hneg]
  braid_add_left a a' b := by
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hz2 a with rfl | rfl <;> rcases hz2 a' with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
      simp [h10, h11]

theorem semionCategory_isModular : semionCategory.IsModular := by
  rw [AbelianPreModular.IsModular, eq_bot_iff]; intro a ha
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hz2 a with rfl | rfl
  · exact AddSubgroup.mem_bot.mpr rfl
  · exfalso; have h1 := ha 1
    simp [semionCategory, AbelianPreModular.braid, h10, h11] at h1
    norm_num at h1

/-- 3-Fermion `SO(8)_1` modular category: `A = ℤ₂ × ℤ₂`, `θ(0,0) = 1`, `θ(x) = -1` for `x ≠ 0`. -/
def threeFermionCategory : AbelianPreModular (ZMod 2 × ZMod 2) where
  theta a := signC (if a = (0, 0) then 1 else -1)
  theta_zero := by rw [Prod.zero_eq_mk]; simp [signC]
  norm_theta a := by split_ifs <;> simp [signC]
  theta_neg a := by
    have hneg : ∀ x : ZMod 2 × ZMod 2, -x = x := by decide
    rw [hneg]
  braid_add_left a a' b := by
    simp only [star_signC, signC_mul]
    exact congrArg signC (by revert a a' b; decide)

theorem threeFermionCategory_isModular : threeFermionCategory.IsModular := by
  rw [AbelianPreModular.IsModular, eq_bot_iff]; rintro ⟨a1, a2⟩ ha
  have hcheck : ∀ x : ZMod 2 × ZMod 2, x ≠ (0, 0) →
      ∃ y : ZMod 2 × ZMod 2,
        let t : ZMod 2 × ZMod 2 → ℤ := fun u => if u = (0, 0) then 1 else -1
        t (x + y) * t x * t y ≠ 1 := by decide
  by_contra hne
  obtain ⟨y, hy⟩ := hcheck (a1, a2) (by simpa [AddSubgroup.mem_bot] using hne)
  have h1 := ha y
  simp only [threeFermionCategory, AbelianPreModular.braid, star_signC, signC_mul, signC_eq_one] at h1
  exact hy h1

/-- 2D Toric Code `𝒟(ℤ₂)` modular category: `A = ℤ₂ × ℤ₂`, `θ(1,1) = -1`, else `1`. -/
def toricCode2DCategory : AbelianPreModular (ZMod 2 × ZMod 2) where
  theta a := signC (if a = (1, 1) then -1 else 1)
  theta_zero := by
    rw [show (if ((0 : ZMod 2 × ZMod 2)) = (1, 1) then (-1 : ℤ) else 1) = 1 by decide]; simp [signC]
  norm_theta a := by split_ifs <;> simp [signC]
  theta_neg a := by
    have hneg : ∀ x : ZMod 2 × ZMod 2, -x = x := by decide
    rw [hneg]
  braid_add_left a a' b := by
    simp only [star_signC, signC_mul]
    exact congrArg signC (by revert a a' b; decide)

theorem toricCode2DCategory_isModular : toricCode2DCategory.IsModular := by
  rw [AbelianPreModular.IsModular, eq_bot_iff]; rintro ⟨a1, a2⟩ ha
  have hcheck : ∀ x : ZMod 2 × ZMod 2, x ≠ (0, 0) →
      ∃ y : ZMod 2 × ZMod 2,
        let t : ZMod 2 × ZMod 2 → ℤ := fun u => if u = (1, 1) then -1 else 1
        t (x + y) * t x * t y ≠ 1 := by decide
  by_contra hne
  obtain ⟨y, hy⟩ := hcheck (a1, a2) (by simpa [AddSubgroup.mem_bot] using hne)
  have h1 := ha y
  simp only [toricCode2DCategory, AbelianPreModular.braid, star_signC, signC_mul, signC_eq_one] at h1
  exact hy h1

/-- Transparent fermion category `sVec = {1, ψ}`: `A = ℤ₂`, `θ(0) = 1`, `θ(1) = -1`, `B ≡ 1`. -/
def sVecCategory : AbelianPreModular (ZMod 2) where
  theta a := signC (if a = 0 then 1 else -1)
  theta_zero := by simp [signC]
  norm_theta a := by split_ifs <;> simp [signC]
  theta_neg a := by
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    rw [hneg]
  braid_add_left a a' b := by
    simp only [star_signC, signC_mul]
    exact congrArg signC (by revert a a' b; decide)

theorem sVecCategory_mugerCenter : sVecCategory.mugerCenter = ⊤ := by
  rw [eq_top_iff]; intro a _ b
  simp only [sVecCategory, AbelianPreModular.braid, star_signC, signC_mul, signC_eq_one]
  exact (show ∀ x y : ZMod 2, ((if x + y = 0 then (1 : ℤ) else -1) *
      (if x = 0 then 1 else -1)) * (if y = 0 then 1 else -1) = 1 by decide) a b

/-- Untwisted `Vec_{ℤ_N}` category (`θ ≡ 1`, `B ≡ 1`): yields the exact 3+1D `ℤ_N` toric code. -/
def vecZNCategory (N : ℕ) [NeZero N] : AbelianPreModular (ZMod N) where
  theta _ := 1
  theta_zero := rfl
  norm_theta _ := norm_one
  theta_neg _ := rfl
  braid_add_left _ _ _ := by simp

theorem vecZNCategory_mugerCenter (N : ℕ) [NeZero N] : (vecZNCategory N).mugerCenter = ⊤ := by
  rw [eq_top_iff]; intro a _ b; simp [vecZNCategory, AbelianPreModular.braid]

theorem walkerWang_semion_gsd_eq_one {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift semionCategory) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 1 :=
  walkerWang_gsd_eq_one_of_modular _ hLx hLy hLz semionCategory_isModular

theorem walkerWang_threeFermion_gsd_eq_one {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift threeFermionCategory) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 1 :=
  walkerWang_gsd_eq_one_of_modular _ hLx hLy hLz threeFermionCategory_isModular

theorem walkerWang_toricCode2D_gsd_eq_one {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift toricCode2DCategory) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 1 :=
  walkerWang_gsd_eq_one_of_modular _ hLx hLy hLz toricCode2DCategory_isModular

private lemma card_mugerCenter_of_eq_top {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    {𝒜 : AbelianPreModular A} (htop : 𝒜.mugerCenter = ⊤) :
    Fintype.card 𝒜.mugerCenter = Fintype.card A :=
  Fintype.card_eq.mpr ⟨Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun a => ⟨⟨a, by rw [htop]; trivial⟩, rfl⟩⟩⟩

theorem walkerWang_sVec_gsd_eq_eight {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift sVecCategory) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 8 := by
  rw [walkerWang_gsd_eq_mugerCenter_cube _ hLx hLy hLz, card_mugerCenter_of_eq_top sVecCategory_mugerCenter, ZMod.card]
  norm_num

theorem walkerWang_vecZN_gsd_eq_cube (N : ℕ) [NeZero N] {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift (vecZNCategory N)) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = N ^ 3 := by
  rw [walkerWang_gsd_eq_mugerCenter_cube _ hLx hLy hLz, card_mugerCenter_of_eq_top (vecZNCategory_mugerCenter N), ZMod.card]

/-! ### 3. Master Bulk Modularity Dichotomy Theorem -/

/-- **Master Theorem: 3+1D Abelian Walker–Wang Bulk Modularity Dichotomy & Spectral Gap.** -/
theorem walker_wang_3d_modularity_dichotomy_master {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    (∀ {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (𝒜 : AbelianPreModular A) (L : FreeLift 𝒜),
      Module.finrank ℂ (LinearMap.ker (H_WW L (Lx := Lx) (Ly := Ly) (Lz := Lz))) = (Fintype.card 𝒜.mugerCenter) ^ 3 ∧
      (𝒜.IsModular → Module.finrank ℂ (LinearMap.ker (H_WW L (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 1) ∧
      (∀ a ∈ 𝒜.mugerCenter, 𝒜.theta (2 • a) = 1 ∧ (𝒜.theta a = 1 ∨ 𝒜.theta a = -1)) ∧
      (∀ ψ : HilbWW A Lx Ly Lz, (∀ φ ∈ LinearMap.ker (H_WW L), innerProdWW φ ψ = 0) →
        (innerProdWW ψ ψ).re ≤ (innerProdWW ψ (H_WW L ψ)).re) ∧
      (∀ (ψ : HilbWW A Lx Ly Lz) (E : ℝ), H_WW L ψ = (E : ℂ) • ψ → ψ ∉ LinearMap.ker (H_WW L) → (1 : ℝ) ≤ E) ∧
      (∃ ψ : HilbWW A Lx Ly Lz, ψ ≠ 0 ∧ H_WW L ψ = 0) ∧
      (Nontrivial A → ∃ ψ : HilbWW A Lx Ly Lz, ψ ≠ 0 ∧ ψ ∉ LinearMap.ker (H_WW L) ∧ H_WW L ψ = (4 : ℂ) • ψ) ∧
      (∀ a : A, (∀ (p : P Lx Ly Lz) (ψ : HilbWW A Lx Ly Lz), (∀ v, vertexProj A Lx Ly Lz v ψ = ψ) →
        plaqProj L p (stringOpX L a ψ) = stringOpX L a (plaqProj L p ψ)) ↔ a ∈ 𝒜.mugerCenter)) ∧
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift semionCategory) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift threeFermionCategory) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift toricCode2DCategory) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift sVecCategory) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 8 ∧
    (∀ (N : ℕ) [NeZero N],
      Module.finrank ℂ (LinearMap.ker (H_WW (canonicalFreeLift (vecZNCategory N)) (Lx := Lx) (Ly := Ly) (Lz := Lz))) = N ^ 3) :=
  ⟨fun 𝒜 L => ⟨walkerWang_gsd_eq_mugerCenter_cube L hLx hLy hLz,
    walkerWang_gsd_eq_one_of_modular L hLx hLy hLz,
    fun _ ha => 𝒜.mugerCenter_spin_boson_or_fermion ha,
    fun _ horth => walkerWang_rayleigh_gap_ge_one L horth,
    fun _ _ heig hnot => walkerWang_spectral_gap_ge_one L heig hnot,
    walkerWang_exists_ground_state L hLx hLy hLz,
    fun _ => walkerWang_exists_excited_eigenstate L hLx hLy hLz,
    fun a => stringOpX_comm_all_plaq_iff L hLx hLy hLz a⟩,
   walkerWang_semion_gsd_eq_one hLx hLy hLz,
   walkerWang_threeFermion_gsd_eq_one hLx hLy hLz,
   walkerWang_toricCode2D_gsd_eq_one hLx hLy hLz,
   walkerWang_sVec_gsd_eq_eight hLx hLy hLz,
   fun N _ => walkerWang_vecZN_gsd_eq_cube N hLx hLy hLz⟩

end EverythingIsALie.Gauge.WalkerWang3D
