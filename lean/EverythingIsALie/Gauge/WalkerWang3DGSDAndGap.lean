/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.WalkerWang3DHamiltonian

/-!
# 3+1D Abelian Walker–Wang Exact Bulk Ground-State Degeneracy (`GSD = |Z₂(𝒜)|³`) & Gap (`Δ ≥ 1`)

Establishes the exact bulk topological ground-state degeneracy and unconditional volume-uniform
spectral gap of the 3+1D Abelian Walker–Wang lattice Hamiltonian `H_WW` on arbitrary periodic
cubic 3-tori `T³(Lx, Ly, Lz)` (`2 ≤ Lx, Ly, Lz`) for every finite Abelian pre-modular category
`𝒜 = (A, θ)`:

1. **Exact Bulk Ground-State Degeneracy (`walkerWang_gsd_eq_mugerCenter_cube`):**
   `Module.finrank ℂ (LinearMap.ker (H_WW L)) = (Fintype.card 𝒜.mugerCenter) ^ 3`, with immediate
   invertible-bulk corollary `walkerWang_gsd_eq_one_of_modular` (`IsModular 𝒜 → GSD = 1`).
2. **Unconditional Volume-Uniform Spectral Gap (`walkerWang_rayleigh_gap_ge_one`,
   `walkerWang_spectral_gap_ge_one`):** `Δ ≥ 1` on every `T³(Lx, Ly, Lz)`, together with explicit
   nonzero ground-state (`E = 0`) and excited-eigenstate (`E = 4`) witnesses.
-/

namespace EverythingIsALie.Gauge.WalkerWang3D

open EverythingIsALie.Gauge.ToricCode3DZN

/-- Finite-type instance on the Müger center `𝒜.mugerCenter` of any finite Abelian pre-modular category. -/
noncomputable instance mugerCenterFintype {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (𝒜 : AbelianPreModular A) : Fintype 𝒜.mugerCenter := Fintype.ofFinite _

/-! ### 1. Exact Bulk Ground-State Degeneracy (`GSD = |Z₂(𝒜)|³`) -/

section GSD
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {𝒜 : AbelianPreModular A}
  (L : FreeLift 𝒜) {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Pointwise free-lift of `canonCycle hx hy hz`; equals `canonCycle (L.lift hx) (L.lift hy) (L.lift hz)`. -/
def canonCycleL (hx hy hz : A) : E Lx Ly Lz → FVec L := fun e => L.lift (canonCycle hx hy hz e)

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma canonCycleL_eq (hx hy hz : A) :
    canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz = canonCycle (L.lift hx) (L.lift hy) (L.lift hz) := by
  funext ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> dsimp [canonCycleL, canonCycle] <;> split_ifs <;> simp [L.lift_zero]

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma div_canonCycleL (hx hy hz : A) : div (canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz) = 0 := by
  rw [canonCycleL_eq]; exact div_canonCycle _ _ _

omit [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma canonCycleL_lift_pi (hx hy hz : A) (e : E Lx Ly Lz) :
    canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz e =
      L.lift (L.pi (canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz e)) := by
  simp [canonCycleL, L.pi_lift]

omit [Fintype A] [DecidableEq A] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
lemma canonCycle_zero_eq : canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) (0 : A) 0 0 = 0 := by
  funext ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> simp [canonCycle]

omit [Fintype A] [DecidableEq A] [NeZero Lx] in
private lemma fluxX_sub (c d : CfgWW A Lx Ly Lz) : fluxX (c - d) = fluxX c - fluxX d := by
  simp [fluxX, Finset.sum_sub_distrib]
omit [Fintype A] [DecidableEq A] [NeZero Ly] in
private lemma fluxY_sub (c d : CfgWW A Lx Ly Lz) : fluxY (c - d) = fluxY c - fluxY d := by
  simp [fluxY, Finset.sum_sub_distrib]
omit [Fintype A] [DecidableEq A] [NeZero Lz] in
private lemma fluxZ_sub (c d : CfgWW A Lx Ly Lz) : fluxZ (c - d) = fluxZ c - fluxZ d := by
  simp [fluxZ, Finset.sum_sub_distrib]

/-- Every ground state `ψ ∈ ker H_WW` evolves across a homology sector by `omegaWW L hL fL`. -/
theorem ker_H_WW_apply_add_bdry2 {ψ : HilbWW A Lx Ly Lz} (hψ : ψ ∈ LinearMap.ker (H_WW L))
    {hL : E Lx Ly Lz → FVec L} (hh : div hL = 0) (h0 : ∀ e, hL e = L.lift (L.pi (hL e)))
    (fL : P Lx Ly Lz → FVec L) :
    ψ (fun e => L.pi (hL e + bdry2 fL e)) = omegaWW L hL fL * ψ (fun e => L.pi (hL e)) := by
  set f : P Lx Ly Lz → A := fun p => L.pi (fL p); set fL0 : P Lx Ly Lz → FVec L := fun p => L.lift (f p)
  have hk : ∀ p, L.pi ((fL - fL0) p) = 0 := fun p => by simp [fL0, f, L.pi_lift]
  have hfeq : fL = fL0 + (fL - fL0) := by abel
  have hom : omegaWW L hL fL = omegaWW L hL fL0 := by rw [hfeq, omegaWW_shift_ker L hL fL0 _ hk]
  have hpi_eq : (fun e => L.pi (hL e + bdry2 fL e)) = (fun e => L.pi (hL e + bdry2 fL0 e)) := by
    funext e; rw [hfeq, bdry2_add, Pi.add_apply, map_add, map_add,
      show L.pi (bdry2 (fL - fL0) e) = 0 by
        rw [← bdry2_map L.pi, show (fun p => L.pi ((fL - fL0) p)) = 0 from funext hk, bdry2_zero, Pi.zero_apply],
      add_zero, ← map_add]
  rw [hom, hpi_eq]
  have hind : ∀ S : Finset (P Lx Ly Lz),
      let gL : P Lx Ly Lz → FVec L := fun p => if p ∈ S then L.lift (f p) else 0
      ψ (fun e => L.pi (hL e + bdry2 gL e)) = omegaWW L hL gL * ψ (fun e => L.pi (hL e)) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte]
      rw [show (fun _ : P Lx Ly Lz => (0 : FVec L)) = 0 from rfl, bdry2_zero, omegaWW_zero L hL h0, one_mul]; simp
    | @insert p S hp ih =>
      dsimp only; set gS : P Lx Ly Lz → FVec L := fun q => if q ∈ S then L.lift (f q) else 0
      set sp : P Lx Ly Lz → FVec L := Pi.single p (L.lift (f p))
      have hpi_sp : (fun q => L.pi (sp q)) = Pi.single p (f p) := funext fun q => by
        by_cases hq : q = p <;> simp [sp, hq, L.pi_lift]
      have hg_ins : (fun q => if q ∈ insert p S then L.lift (f q) else 0) = gS + sp := by
        funext q; by_cases hq : q = p
        · subst hq; simp [gS, sp, hp]
        · simp [gS, sp, hq]
      rw [hg_ins, omegaWW_shift_plaq L hh gS p (f p), mul_assoc, ← ih]
      set cS : CfgWW A Lx Ly Lz := fun e => L.pi (hL e + bdry2 gS e)
      set cI : CfgWW A Lx Ly Lz := fun e => L.pi (hL e + bdry2 (gS + sp) e)
      have hcI : cI = cS + bdry2 (Pi.single p (f p)) := by
        funext e; simp only [cI, cS, bdry2_add, Pi.add_apply, map_add, ← bdry2_map L.pi, hpi_sp]; abel
      have hdiv_cI : div cI = 0 := by
        have h1 : div (fun e => L.pi (hL e)) = 0 := funext fun v => by rw [div_map, hh]; simp
        have h2 : cI = (fun e => L.pi (hL e)) + bdry2 (fun q => L.pi ((gS + sp) q)) := by
          funext e; rw [show cI e = L.pi (hL e) + L.pi (bdry2 (gS + sp) e) from map_add _ _ _, ← bdry2_map L.pi]; rfl
        rw [h2, div_add, h1, div_bdry2, add_zero]
      have hsh := congrFun (plaqShift_eq_of_ker_H_WW L hψ p (f p)) cI
      rw [plaqShift_apply, if_pos ⟨congrFun hdiv_cI _, congrFun hdiv_cI _⟩, hcI, add_sub_cancel_right] at hsh
      rw [hcI]; exact hsh.symm
  simpa [fL0] using hind Finset.univ

/-- Path-independence of `omegaWW` in any transparent flux sector `(hx, hy, hz) ∈ (Z₂(𝒜))³`. -/
lemma omegaWW_eq_of_same_bdry2 (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    {hx hy hz : A} (hhx : hx ∈ 𝒜.mugerCenter) (hhy : hy ∈ 𝒜.mugerCenter) (hhz : hz ∈ 𝒜.mugerCenter)
    {f₁ f₂ : P Lx Ly Lz → A} (hf : bdry2 f₁ = bdry2 f₂) :
    omegaWW L (canonCycleL L hx hy hz) (fun p => L.lift (f₁ p)) =
      omegaWW L (canonCycleL L hx hy hz) (fun p => L.lift (f₂ p)) := by
  have hdiff : bdry2 (f₂ - f₁) = 0 := by rw [bdry2_sub, hf, sub_self]
  obtain ⟨q, hq⟩ := exists_bdry3_of_bdry2_zero hLx hLy hLz hdiff
  set ax := hol2X (f₂ - f₁); set ay := hol2Y (f₂ - f₁); set az := hol2Z (f₂ - f₁)
  set hL := canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz
  set fL₁ : P Lx Ly Lz → FVec L := fun p => L.lift (f₁ p)
  set fL₂ : P Lx Ly Lz → FVec L := fun p => L.lift (f₂ p)
  set sL := canonSlice (Lx := Lx) (Ly := Ly) (Lz := Lz) (L.lift ax) (L.lift ay) (L.lift az)
  set qL : V Lx Ly Lz → FVec L := fun v => L.lift (q v)
  set k := fL₂ - (fL₁ + sL + bdry3 qL)
  have hk : ∀ p, L.pi (k p) = 0 := fun p => by
    have hp := congrFun hq p
    have hps : L.pi (sL p) = canonSlice ax ay az p := by
      rcases p with ⟨⟨x, y, z⟩, d⟩; fin_cases d <;> dsimp [sL, canonSlice] <;> split_ifs <;> simp [L.pi_lift]
    have hpq : L.pi (bdry3 qL p) = bdry3 q p := by
      rw [← bdry3_map L.pi, show (fun v => L.pi (qL v)) = q from funext fun _ => L.pi_lift _]
    simp only [k, Pi.sub_apply, Pi.add_apply, map_sub, map_add, fL₂, fL₁, L.pi_lift, hps, hpq]
    simp only [Pi.sub_apply, Pi.add_apply] at hp
    rw [show f₂ p - (f₁ p + canonSlice ax ay az p + bdry3 q p) = (f₂ p - f₁ p) - (canonSlice ax ay az p + bdry3 q p) by abel,
      hp, sub_self]
  have hbx : 𝒜.braid ax hx = 1 := by rw [𝒜.braid_symm]; exact hhx ax
  have hby : 𝒜.braid ay hy = 1 := by rw [𝒜.braid_symm]; exact hhy ay
  have hbz : 𝒜.braid az hz = 1 := by rw [𝒜.braid_symm]; exact hhz az
  rw [show fL₂ = (fL₁ + sL + bdry3 qL) + k by simp only [k]; abel,
    omegaWW_shift_ker L hL _ k hk, omegaWW_shift_bdry3 L (div_canonCycleL L hx hy hz) _ qL]
  have hsh := omegaWW_shift_canonSlice L (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz fL₁ ax ay az
  dsimp only at hsh; change omegaWW L _ fL₁ = omegaWW L (fun e => L.lift (canonCycle hx hy hz e)) (fL₁ + sL)
  rw [hsh, hbx, hby, hbz, one_mul, one_mul, one_mul]; rfl

/-- Explicit ground-state basis vector `|Ψ_h⟩` for each transparent flux triple `h ∈ (Z₂(𝒜))³`. -/
noncomputable def gsVecWW (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (h : 𝒜.mugerCenter × 𝒜.mugerCenter × 𝒜.mugerCenter) : HilbWW A Lx Ly Lz := fun c =>
  if hc : div c = 0 ∧ fluxX c = h.1.val ∧ fluxY c = h.2.1.val ∧ fluxZ c = h.2.2.val then
    let f := Classical.choose (exists_bdry2_of_div_zero hLx hLy hLz hc.1)
    omegaWW L (canonCycleL L h.1.val h.2.1.val h.2.2.val) (fun p => L.lift (f p))
  else 0

lemma gsVecWW_apply_add_bdry2 (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (h : 𝒜.mugerCenter × 𝒜.mugerCenter × 𝒜.mugerCenter) (f : P Lx Ly Lz → A) :
    gsVecWW L hLx hLy hLz h (canonCycle h.1.val h.2.1.val h.2.2.val + bdry2 f) =
      omegaWW L (canonCycleL L h.1.val h.2.1.val h.2.2.val) (fun p => L.lift (f p)) := by
  set c := canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) h.1.val h.2.1.val h.2.2.val + bdry2 f
  have hc : div c = 0 ∧ fluxX c = h.1.val ∧ fluxY c = h.2.1.val ∧ fluxZ c = h.2.2.val :=
    ⟨by rw [div_add, div_canonCycle, div_bdry2, add_zero],
     by rw [fluxX_add, fluxX_canonCycle, fluxX_bdry2, add_zero],
     by rw [fluxY_add, fluxY_canonCycle, fluxY_bdry2, add_zero],
     by rw [fluxZ_add, fluxZ_canonCycle, fluxZ_bdry2, add_zero]⟩
  dsimp only [gsVecWW]; rw [dif_pos hc]
  have hf' := Classical.choose_spec (exists_bdry2_of_div_zero hLx hLy hLz hc.1)
  have hbd : bdry2 (Classical.choose (exists_bdry2_of_div_zero hLx hLy hLz hc.1)) = bdry2 f := by
    apply add_left_cancel (a := canonCycle (Lx := Lx) (Ly := Ly) (Lz := Lz) h.1.val h.2.1.val h.2.2.val)
    calc canonCycle h.1.val h.2.1.val h.2.2.val + bdry2 (Classical.choose _)
        = canonCycle (fluxX c) (fluxY c) (fluxZ c) + bdry2 (Classical.choose _) := by
          congr 1; exact (show canonCycle (fluxX c) (fluxY c) (fluxZ c) = canonCycle h.1.val h.2.1.val h.2.2.val by
            rw [hc.2.1, hc.2.2.1, hc.2.2.2]).symm
      _ = c := hf'.symm
      _ = canonCycle h.1.val h.2.1.val h.2.2.val + bdry2 f := rfl
  exact omegaWW_eq_of_same_bdry2 L hLx hLy hLz h.1.2 h.2.1.2 h.2.2.2 hbd

lemma gsVecWW_apply_canonCycle (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (h h' : 𝒜.mugerCenter × 𝒜.mugerCenter × 𝒜.mugerCenter) :
    gsVecWW L hLx hLy hLz h (canonCycle h'.1.val h'.2.1.val h'.2.2.val) = if h' = h then 1 else 0 := by
  by_cases heq : h' = h
  · subst heq
    have h0 := gsVecWW_apply_add_bdry2 L hLx hLy hLz h' 0
    rw [bdry2_zero, add_zero] at h0; rw [if_pos rfl, h0]
    rw [show (fun p : P Lx Ly Lz => L.lift ((0 : P Lx Ly Lz → A) p)) = 0 from funext fun _ => L.lift_zero]
    exact omegaWW_zero L (canonCycleL L h'.1.val h'.2.1.val h'.2.2.val) (canonCycleL_lift_pi L _ _ _)
  · rw [if_neg heq]; dsimp only [gsVecWW]; rw [dif_neg]
    rintro ⟨_, hx, hy, hz⟩; rw [fluxX_canonCycle] at hx; rw [fluxY_canonCycle] at hy; rw [fluxZ_canonCycle] at hz
    exact heq (Prod.ext (Subtype.ext hx) (Prod.ext (Subtype.ext hy) (Subtype.ext hz)))

theorem gsVecWW_mem_ker (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (h : 𝒜.mugerCenter × 𝒜.mugerCenter × 𝒜.mugerCenter) :
    gsVecWW L hLx hLy hLz h ∈ LinearMap.ker (H_WW L) := by
  rw [mem_ker_H_WW_iff_proj]
  refine ⟨fun v => funext fun c => ?_, fun p => ?_⟩
  · rw [vertexProj_apply]; dsimp only [gsVecWW]
    split_ifs with h1 h2 h2
    · rfl
    · rfl
    · exact absurd (congrFun h2.1 v) h1
    · rfl
  · have hsh : ∀ a : A, plaqShift L p a (gsVecWW L hLx hLy hLz h) = gsVecWW L hLx hLy hLz h := fun a => funext fun c => by
      rw [plaqShift_apply]
      by_cases hc : div c = 0 ∧ fluxX c = h.1.val ∧ fluxY c = h.2.1.val ∧ fluxZ c = h.2.2.val
      · rw [if_pos ⟨congrFun hc.1 _, congrFun hc.1 _⟩]
        obtain ⟨f, hf⟩ := exists_bdry2_of_div_zero hLx hLy hLz hc.1
        rw [hc.2.1, hc.2.2.1, hc.2.2.2] at hf
        set f' := f - Pi.single p a
        have hc' : c - bdry2 (Pi.single p a) = canonCycle h.1.val h.2.1.val h.2.2.val + bdry2 f' := by
          rw [hf, bdry2_sub]; abel
        rw [hc', gsVecWW_apply_add_bdry2 L hLx hLy hLz h f', hf, gsVecWW_apply_add_bdry2 L hLx hLy hLz h f]
        set hL := canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) h.1.val h.2.1.val h.2.2.val
        set f'L : P Lx Ly Lz → FVec L := fun q => L.lift (f' q)
        set fL : P Lx Ly Lz → FVec L := fun q => L.lift (f q)
        set sp : P Lx Ly Lz → FVec L := Pi.single p (L.lift a)
        have hpi_c' : (fun e => L.pi (hL e + bdry2 f'L e)) = canonCycle h.1.val h.2.1.val h.2.2.val + bdry2 f' := by
          funext e; rw [map_add, ← bdry2_map L.pi, show (fun q => L.pi (f'L q)) = f' from funext fun _ => L.pi_lift _]
          simp [hL, canonCycleL, L.pi_lift]
        have hk : ∀ q, L.pi ((fL - (f'L + sp)) q) = 0 := fun q => by
          by_cases hq : q = p <;> simp [fL, f'L, f', sp, hq, L.pi_lift]
        rw [← hpi_c', ← omegaWW_shift_plaq L (div_canonCycleL L _ _ _) f'L p a,
          show fL = (f'L + sp) + (fL - (f'L + sp)) by abel, omegaWW_shift_ker L hL _ _ hk]
      · have hc' : ¬ (div (c - bdry2 (Pi.single p a)) = 0 ∧ fluxX (c - bdry2 (Pi.single p a)) = h.1.val ∧
            fluxY (c - bdry2 (Pi.single p a)) = h.2.1.val ∧ fluxZ (c - bdry2 (Pi.single p a)) = h.2.2.val) := by
          simpa [div_sub, div_bdry2, fluxX_sub, fluxX_bdry2, fluxY_sub, fluxY_bdry2, fluxZ_sub, fluxZ_bdry2] using hc
        have h0 : gsVecWW L hLx hLy hLz h c = 0 := by dsimp only [gsVecWW]; exact dif_neg hc
        have h0' : gsVecWW L hLx hLy hLz h (c - bdry2 (Pi.single p a)) = 0 := by dsimp only [gsVecWW]; exact dif_neg hc'
        rw [h0, h0']; split_ifs <;> simp
    have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [plaqProj, LinearMap.smul_apply, LinearMap.sum_apply, hsh, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul (R := ℂ), smul_smul,
      show (1 : ℂ) / (Fintype.card A : ℂ) * (Fintype.card A : ℂ) = 1 by field_simp [hA], one_smul]

/-- Any ground state vanishes on every non-transparent flux sector `(hx, hy, hz) ∉ (Z₂(𝒜))³`. -/
lemma ker_H_WW_canonCycle_eq_zero_of_not_muger {ψ : HilbWW A Lx Ly Lz} (hψ : ψ ∈ LinearMap.ker (H_WW L))
    {hx hy hz : A} (hnot : ¬ (hx ∈ 𝒜.mugerCenter ∧ hy ∈ 𝒜.mugerCenter ∧ hz ∈ 𝒜.mugerCenter)) :
    ψ (canonCycle hx hy hz) = 0 := by
  have hmono : ∀ ax ay az : A,
      𝒜.braid ax hx * 𝒜.braid ay hy * 𝒜.braid az hz * ψ (canonCycle hx hy hz) = ψ (canonCycle hx hy hz) := fun ax ay az => by
    set hL := canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) hx hy hz
    set sL := canonSlice (Lx := Lx) (Ly := Ly) (Lz := Lz) (L.lift ax) (L.lift ay) (L.lift az)
    have hstep := ker_H_WW_apply_add_bdry2 L hψ (div_canonCycleL L hx hy hz) (canonCycleL_lift_pi L hx hy hz) sL
    rw [bdry2_canonSlice, show (fun e => L.pi (hL e + (0 : E Lx Ly Lz → FVec L) e)) = canonCycle hx hy hz from
        funext fun e => by simp [hL, canonCycleL, L.pi_lift],
      show (fun e => L.pi (hL e)) = canonCycle hx hy hz from funext fun e => by simp [hL, canonCycleL, L.pi_lift],
      show sL = 0 + sL by simp] at hstep
    have hsh : omegaWW L hL (0 + sL) = 𝒜.braid ax hx * 𝒜.braid ay hy * 𝒜.braid az hz * omegaWW L hL 0 :=
      omegaWW_shift_canonSlice L hx hy hz 0 ax ay az
    rw [hsh, omegaWW_zero L hL (canonCycleL_lift_pi L hx hy hz), mul_one] at hstep
    exact hstep.symm
  by_contra hne
  apply hnot
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
  · have h1 := hmono a 0 0; rw [𝒜.braid_zero_left, 𝒜.braid_zero_left, mul_one, mul_one, 𝒜.braid_symm] at h1
    exact mul_right_cancel₀ hne (h1.trans (one_mul _).symm)
  · have h1 := hmono 0 a 0; rw [𝒜.braid_zero_left, 𝒜.braid_zero_left, one_mul, mul_one, 𝒜.braid_symm] at h1
    exact mul_right_cancel₀ hne (h1.trans (one_mul _).symm)
  · have h1 := hmono 0 0 a; rw [𝒜.braid_zero_left, 𝒜.braid_zero_left, one_mul, one_mul, 𝒜.braid_symm] at h1
    exact mul_right_cancel₀ hne (h1.trans (one_mul _).symm)

/-- Explicit `ℂ`-linear isomorphism `ker (H_WW L) ≃ₗ[ℂ] ((Z₂(𝒜))³ → ℂ)`. -/
noncomputable def kerHWWEquiv (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    LinearMap.ker (H_WW L (Lx := Lx) (Ly := Ly) (Lz := Lz)) ≃ₗ[ℂ]
      ((𝒜.mugerCenter × 𝒜.mugerCenter × 𝒜.mugerCenter) → ℂ) where
  toFun ψ h := ψ.val (canonCycle h.1.val h.2.1.val h.2.2.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun α := ⟨∑ h : 𝒜.mugerCenter × 𝒜.mugerCenter × 𝒜.mugerCenter, α h • gsVecWW L hLx hLy hLz h,
    Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (gsVecWW_mem_ker L hLx hLy hLz h)⟩
  left_inv := fun ⟨ψ, hψ⟩ => Subtype.ext <| funext fun c => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hdiv : div c = 0
    · by_cases htr : fluxX c ∈ 𝒜.mugerCenter ∧ fluxY c ∈ 𝒜.mugerCenter ∧ fluxZ c ∈ 𝒜.mugerCenter
      · let h0 : 𝒜.mugerCenter × 𝒜.mugerCenter × 𝒜.mugerCenter :=
          (⟨fluxX c, htr.1⟩, ⟨fluxY c, htr.2.1⟩, ⟨fluxZ c, htr.2.2⟩)
        rw [Finset.sum_eq_single h0 (fun h _ hne => by
          have : gsVecWW L hLx hLy hLz h c = 0 := by
            dsimp only [gsVecWW]; rw [dif_neg]; rintro ⟨_, hx, hy, hz⟩
            exact hne (Prod.ext (Subtype.ext hx.symm) (Prod.ext (Subtype.ext hy.symm) (Subtype.ext hz.symm)))
          rw [this, mul_zero]) (by simp)]
        obtain ⟨f, hf⟩ := exists_bdry2_of_div_zero hLx hLy hLz hdiv
        have hc : c = canonCycle h0.1.val h0.2.1.val h0.2.2.val + bdry2 f := hf
        rw [hc, gsVecWW_apply_add_bdry2 L hLx hLy hLz h0 f]
        set hL := canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) h0.1.val h0.2.1.val h0.2.2.val
        set fL : P Lx Ly Lz → FVec L := fun p => L.lift (f p)
        have hstep := ker_H_WW_apply_add_bdry2 L hψ (div_canonCycleL L h0.1.val h0.2.1.val h0.2.2.val)
          (canonCycleL_lift_pi L h0.1.val h0.2.1.val h0.2.2.val) fL
        have hpi1 : (fun e => L.pi (hL e + bdry2 fL e)) = canonCycle h0.1.val h0.2.1.val h0.2.2.val + bdry2 f := by
          funext e; rw [map_add, ← bdry2_map L.pi, show (fun p => L.pi (fL p)) = f from funext fun _ => L.pi_lift _]
          simp [hL, canonCycleL, L.pi_lift]
        have hpi2 : (fun e => L.pi (hL e)) = canonCycle h0.1.val h0.2.1.val h0.2.2.val :=
          funext fun e => by simp [hL, canonCycleL, L.pi_lift]
        rw [hpi1, hpi2] at hstep; rw [hstep, mul_comm]
      · rw [Finset.sum_eq_zero fun h _ => by
          have : gsVecWW L hLx hLy hLz h c = 0 := by
            dsimp only [gsVecWW]; rw [dif_neg]; rintro ⟨_, hx, hy, hz⟩
            exact htr ⟨hx ▸ h.1.2, hy ▸ h.2.1.2, hz ▸ h.2.2.2⟩
          rw [this, mul_zero]]
        obtain ⟨f, hf⟩ := exists_bdry2_of_div_zero hLx hLy hLz hdiv
        set hL := canonCycleL L (Lx := Lx) (Ly := Ly) (Lz := Lz) (fluxX c) (fluxY c) (fluxZ c)
        set fL : P Lx Ly Lz → FVec L := fun p => L.lift (f p)
        have hstep := ker_H_WW_apply_add_bdry2 L hψ (div_canonCycleL L (fluxX c) (fluxY c) (fluxZ c))
          (canonCycleL_lift_pi L (fluxX c) (fluxY c) (fluxZ c)) fL
        have hpi1 : (fun e => L.pi (hL e + bdry2 fL e)) = c := by
          rw [hf]; funext e; rw [map_add, ← bdry2_map L.pi, show (fun p => L.pi (fL p)) = f from funext fun _ => L.pi_lift _]
          simp [hL, canonCycleL, L.pi_lift]
        have hpi2 : (fun e => L.pi (hL e)) = canonCycle (fluxX c) (fluxY c) (fluxZ c) :=
          funext fun e => by simp [hL, canonCycleL, L.pi_lift]
        rw [hpi1, hpi2, ker_H_WW_canonCycle_eq_zero_of_not_muger L hψ htr, mul_zero] at hstep
        exact hstep.symm
    · rw [Finset.sum_eq_zero fun h _ => by
        have : gsVecWW L hLx hLy hLz h c = 0 := by dsimp only [gsVecWW]; rw [dif_neg]; rintro ⟨hd, _⟩; exact hdiv hd
        rw [this, mul_zero]]
      have hex : ∃ v, div c v ≠ 0 := by
        by_contra hall; push Not at hall; exact hdiv (funext hall)
      obtain ⟨v, hv⟩ := hex
      have hV := congrFun (((mem_ker_H_WW_iff_proj L ψ).mp hψ).1 v) c
      rw [vertexProj_apply, if_neg hv] at hV; exact hV
  right_inv := fun α => funext fun h => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gsVecWW_apply_canonCycle L hLx hLy hLz]
    rw [Finset.sum_eq_single h (fun h' _ hne => by simp [Ne.symm hne]) (by simp)]; simp

/-- **Exact Bulk Ground-State Degeneracy Theorem:** on every periodic 3-torus `T³(Lx, Ly, Lz)`
(`2 ≤ Lx, Ly, Lz`) and every finite Abelian pre-modular category `𝒜`, `GSD = |Z₂(𝒜)|³`. -/
theorem walkerWang_gsd_eq_mugerCenter_cube (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    Module.finrank ℂ (LinearMap.ker (H_WW L (Lx := Lx) (Ly := Ly) (Lz := Lz))) =
      (Fintype.card 𝒜.mugerCenter) ^ 3 := by
  rw [(kerHWWEquiv L hLx hLy hLz).finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_prod]
  ring

/-- **Invertible Chiral Bulk Corollary:** any modular input category `𝒜` produces a unique bulk
ground state (`GSD = 1`) on every periodic 3-torus `T³(Lx, Ly, Lz)`. -/
theorem walkerWang_gsd_eq_one_of_modular (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz)
    (hM : 𝒜.IsModular) :
    Module.finrank ℂ (LinearMap.ker (H_WW L (Lx := Lx) (Ly := Ly) (Lz := Lz))) = 1 := by
  rw [walkerWang_gsd_eq_mugerCenter_cube L hLx hLy hLz]
  have h1 : Fintype.card 𝒜.mugerCenter = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, 𝒜.mugerCenter.zero_mem⟩, fun ⟨a, ha⟩ => Subtype.ext ?_⟩
    rw [hM] at ha; exact (AddSubgroup.mem_bot.mp ha)
  rw [h1, one_pow]

end GSD

/-! ### 2. Unconditional Volume-Uniform Spectral Gap (`Δ ≥ 1`) & Exactness Witnesses -/

section SpectralGap
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {𝒜 : AbelianPreModular A}
  (L : FreeLift 𝒜) {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

omit [AddCommGroup A] [Fintype A] [DecidableEq A] [NeZero Lx] [NeZero Ly] [NeZero Lz] in
private lemma comm_noncommProd_left {ι : Type*} (S : Finset ι) (f : ι → OpWW A Lx Ly Lz)
    (hpair : (S : Set ι).Pairwise (Function.onFun Commute f)) (T : OpWW A Lx Ly Lz)
    (hT : ∀ i ∈ S, T * f i = f i * T) : T * S.noncommProd f hpair = S.noncommProd f hpair * T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hpair' : (S : Set ι).Pairwise (Function.onFun Commute f) :=
      fun _ hi _ hj hij => hpair (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    rw [Finset.noncommProd_insert_of_notMem S a f hpair ha, ← mul_assoc, hT a (Finset.mem_insert_self a S),
      mul_assoc, ih hpair' (fun i hi => hT i (Finset.mem_insert_of_mem hi)), ← mul_assoc]

omit [AddCommGroup A] [DecidableEq A] in
private lemma comm_proj_one_sub_prod_le_sum {ι : Type*} (S : Finset ι) (Q : ι → OpWW A Lx Ly Lz)
    (hsq : ∀ i, Q i * Q i = Q i) (hsa : ∀ i ψ φ, innerProdWW (Q i ψ) φ = innerProdWW ψ (Q i φ))
    (hcm : ∀ i j, Q i * Q j = Q j * Q i) (ψ : HilbWW A Lx Ly Lz) :
    (innerProdWW ψ ((1 - S.noncommProd Q (fun i _ j _ _ => hcm i j)) ψ)).re ≤
      (innerProdWW ψ ((∑ i ∈ S, (1 - Q i)) ψ)).re := by
  classical
  induction S using Finset.induction_on generalizing ψ with
  | empty =>
    have h0 : (∅ : Finset ι).noncommProd Q (fun i _ j _ _ => hcm i j) = 1 := Finset.noncommProd_empty Q _
    rw [h0, sub_self, Finset.sum_empty, LinearMap.zero_apply, innerProdWW_zero_right, Complex.zero_re]
  | insert a S ha ih =>
    have hpair : ((insert a S : Finset ι) : Set ι).Pairwise (Function.onFun Commute Q) := fun i _ j _ _ => hcm i j
    have hpair' : (S : Set ι).Pairwise (Function.onFun Commute Q) := fun i _ j _ _ => hcm i j
    set prodS := S.noncommProd Q hpair'
    have hprod : (insert a S).noncommProd Q hpair = Q a * prodS := Finset.noncommProd_insert_of_notMem S a Q hpair ha
    have hcommP : Q a * prodS = prodS * Q a := comm_noncommProd_left S Q hpair' (Q a) fun i _ => hcm a i
    have hsplit : (1 - Q a * prodS) = (1 - Q a) + Q a * (1 - prodS) * Q a := by
      calc (1 - Q a * prodS) = (1 - Q a) + (Q a - Q a * prodS) := by abel
        _ = (1 - Q a) + (Q a * Q a - Q a * Q a * prodS) := by rw [hsq a]
        _ = (1 - Q a) + Q a * (1 - prodS) * Q a := by
          rw [mul_sub, sub_mul, mul_one]; congr 2; conv_lhs => rw [mul_assoc, hcommP, ← mul_assoc]
    have hstep1 : (innerProdWW ψ ((1 - (insert a S).noncommProd Q hpair) ψ)).re =
        (innerProdWW ψ ((1 - Q a) ψ)).re + (innerProdWW (Q a ψ) ((1 - prodS) (Q a ψ))).re := by
      rw [hprod, hsplit, LinearMap.add_apply, innerProdWW_add_right, Complex.add_re]
      congr 1; rw [Module.End.mul_apply, Module.End.mul_apply, ← hsa a]
    have hmono : ∀ i : ι, (innerProdWW (Q a ψ) ((1 - Q i) (Q a ψ))).re ≤ (innerProdWW ψ ((1 - Q i) ψ)).re := fun i => by
      have hsub : (1 - Q i) = Q a * (1 - Q i) * Q a + (1 - Q a) * (1 - Q i) * (1 - Q a) := by
        have h1 : Q a * (1 - Q i) = (1 - Q i) * Q a := by rw [mul_sub, sub_mul, mul_one, one_mul, hcm a i]
        have h2 : (1 - Q a) * (1 - Q i) = (1 - Q i) * (1 - Q a) := by simp only [sub_mul, mul_sub, one_mul, mul_one, hcm a i]; abel
        have h3 : (1 - Q a) * (1 - Q a) = 1 - Q a := by simp [sub_mul, mul_sub, hsq a]
        calc 1 - Q i = (Q a + (1 - Q a)) * (1 - Q i) := by simp
          _ = Q a * (1 - Q i) + (1 - Q a) * (1 - Q i) := add_mul _ _ _
          _ = Q a * Q a * (1 - Q i) + (1 - Q a) * (1 - Q a) * (1 - Q i) := by rw [hsq a, h3]
          _ = Q a * (1 - Q i) * Q a + (1 - Q a) * (1 - Q i) * (1 - Q a) := by
            congr 1
            · conv_lhs => rw [mul_assoc, h1, ← mul_assoc]
            · conv_lhs => rw [mul_assoc, h2, ← mul_assoc]
      have h1P : innerProdWW ψ (((1 - Q a) * (1 - Q i) * (1 - Q a)) ψ) =
          innerProdWW ((1 - Q i) ((1 - Q a) ψ)) ((1 - Q i) ((1 - Q a) ψ)) := by
        have h1sa : ∀ φ, innerProdWW ψ ((1 - Q a) φ) = innerProdWW ((1 - Q a) ψ) φ := fun φ => by
          simp [innerProdWW_sub_left, innerProdWW_sub_right, hsa a]
        rw [Module.End.mul_apply, Module.End.mul_apply, h1sa]
        exact innerProdWW_one_sub_proj_eq (hsq i) (hsa i) ((1 - Q a) ψ)
      have hre : (innerProdWW ψ ((1 - Q i) ψ)).re =
          (innerProdWW (Q a ψ) ((1 - Q i) (Q a ψ))).re +
          (innerProdWW ((1 - Q i) ((1 - Q a) ψ)) ((1 - Q i) ((1 - Q a) ψ))).re := by
        conv_lhs => rw [hsub]
        rw [LinearMap.add_apply, innerProdWW_add_right, Complex.add_re, h1P, Module.End.mul_apply,
          Module.End.mul_apply, ← hsa a]
      have hnn := innerProdWW_self_re_nonneg ((1 - Q i) ((1 - Q a) ψ))
      linarith
    have hsum_le : (innerProdWW (Q a ψ) ((∑ i ∈ S, (1 - Q i)) (Q a ψ))).re ≤
        (innerProdWW ψ ((∑ i ∈ S, (1 - Q i)) ψ)).re := by
      simp only [LinearMap.sum_apply, innerProdWW_sum_right, Complex.re_sum]
      exact Finset.sum_le_sum fun i _ => hmono i
    rw [hstep1, Finset.sum_insert ha, LinearMap.add_apply, innerProdWW_add_right, Complex.add_re]
    linarith [ih (Q a ψ)]

/-- **Unconditional Volume-Uniform Rayleigh Gap (`Δ ≥ 1`):** for every `ψ ⊥ ker H_WW` on any
periodic 3-torus `T³(Lx, Ly, Lz)`, `Re ⟨ψ, ψ⟩ ≤ Re ⟨ψ, H_WW ψ⟩`. -/
theorem walkerWang_rayleigh_gap_ge_one {ψ : HilbWW A Lx Ly Lz}
    (horth : ∀ φ ∈ LinearMap.ker (H_WW L), innerProdWW φ ψ = 0) :
    (innerProdWW ψ ψ).re ≤ (innerProdWW ψ (H_WW L ψ)).re := by
  let Q : V Lx Ly Lz ⊕ P Lx Ly Lz → OpWW A Lx Ly Lz
    | Sum.inl v => vertexProj A Lx Ly Lz v
    | Sum.inr p => plaqProj L p
  have hsq : ∀ i, Q i * Q i = Q i := fun i => by cases i with | inl v => exact vertexProj_sq v | inr p => exact plaqProj_sq L p
  have hsa : ∀ i φ₁ φ₂, innerProdWW (Q i φ₁) φ₂ = innerProdWW φ₁ (Q i φ₂) := fun i => by
    cases i with | inl v => exact innerProdWW_vertexProj v | inr p => exact innerProdWW_plaqProj L p
  have hcm : ∀ i j, Q i * Q j = Q j * Q i := fun i j => by
    cases i <;> cases j
    · exact vertexProj_comm _ _
    · exact vertexProj_plaqProj_comm L _ _
    · exact (vertexProj_plaqProj_comm L _ _).symm
    · exact plaqProj_comm L _ _
  have hsum : (∑ i : V Lx Ly Lz ⊕ P Lx Ly Lz, (1 - Q i)) = H_WW L := by rw [Fintype.sum_sum_type]; rfl
  set prodAll := Finset.univ.noncommProd Q (fun i _ j _ _ => hcm i j)
  have hP_fix : ∀ i, Q i * prodAll = prodAll := fun i => by
    have hins : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
    have hfac : prodAll = Q i * (Finset.univ.erase i).noncommProd Q (fun _ _ _ _ _ => hcm _ _) := by
      have h1 := Finset.noncommProd_insert_of_notMem (Finset.univ.erase i) i Q
        (fun _ _ _ _ _ => hcm _ _) (Finset.notMem_erase i Finset.univ)
      simpa only [hins] using h1
    rw [hfac, ← mul_assoc, hsq i]
  have hP_mem : prodAll ψ ∈ LinearMap.ker (H_WW L) := by
    rw [mem_ker_H_WW_iff_proj]
    exact ⟨fun v => by simpa [Q] using congrFun (congrArg DFunLike.coe (hP_fix (Sum.inl v))) ψ,
           fun p => by simpa [Q] using congrFun (congrArg DFunLike.coe (hP_fix (Sum.inr p))) ψ⟩
  have hP0 : innerProdWW ψ (prodAll ψ) = 0 := by
    rw [← innerProdWW_conj_symm, horth (prodAll ψ) hP_mem, star_zero]
  have hbound := comm_proj_one_sub_prod_le_sum Finset.univ Q hsq hsa hcm ψ
  rw [hsum, LinearMap.sub_apply, Module.End.one_apply, innerProdWW_sub_right, hP0, sub_zero] at hbound
  exact hbound

/-- **Unconditional Volume-Uniform Eigenvalue Gap (`Δ ≥ 1`):** every excited eigenstate
`H_WW ψ = E ψ` with `ψ ∉ ker H_WW` satisfies `1 ≤ E`. -/
theorem walkerWang_spectral_gap_ge_one {ψ : HilbWW A Lx Ly Lz} {E : ℝ}
    (heig : H_WW L ψ = (E : ℂ) • ψ) (hnot : ψ ∉ LinearMap.ker (H_WW L)) : (1 : ℝ) ≤ E := by
  have hψ0 : ψ ≠ 0 := fun h => hnot (h ▸ Submodule.zero_mem _)
  have hE0 : E ≠ 0 := fun h => hnot (by rw [LinearMap.mem_ker, heig, h, Complex.ofReal_zero, zero_smul])
  have horth : ∀ φ ∈ LinearMap.ker (H_WW L), innerProdWW φ ψ = 0 := fun φ hφ => by
    have h1 : (E : ℂ) * innerProdWW φ ψ = 0 := by
      rw [← innerProdWW_smul_right, ← heig, ← innerProdWW_H_WW, LinearMap.mem_ker.mp hφ]; simp [innerProdWW]
    exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hE0)
  have hgap := walkerWang_rayleigh_gap_ge_one L horth
  rw [heig, innerProdWW_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hgap
  have hpos := innerProdWW_self_re_pos hψ0
  nlinarith

/-- Nonzero ground-state witness: `|Ψ_0⟩ ∈ ker H_WW` with `|Ψ_0⟩ ≠ 0`. -/
theorem walkerWang_exists_ground_state (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    ∃ ψ : HilbWW A Lx Ly Lz, ψ ≠ 0 ∧ H_WW L ψ = 0 := by
  refine ⟨gsVecWW L hLx hLy hLz 0, ?_, LinearMap.mem_ker.mp (gsVecWW_mem_ker L hLx hLy hLz 0)⟩
  intro h0
  have hv := congrFun h0 (canonCycle 0 0 0)
  have h1 := gsVecWW_apply_canonCycle L hLx hLy hLz 0 0
  rw [if_pos rfl] at h1; exact one_ne_zero (h1.symm.trans hv)

omit [DecidableEq A] in
private lemma exists_nontrivial_char [Nontrivial A] :
    ∃ χ : A → ℂ, χ 0 = 1 ∧ (∀ a b, χ (a + b) = χ a * χ b) ∧ (∑ a : A, χ a) = 0 := by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  have he0 : e a₀ ≠ 0 := fun h => ha₀ (e.injective (h.trans (map_zero e).symm))
  have hex : ∃ i : ι, e a₀ i ≠ 0 := by by_contra hall; push Not at hall; exact he0 (DFinsupp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hni : 1 < n i₀ := hn i₀
  have : NeZero (n i₀) := ⟨by omega⟩
  let χ : A → ℂ := fun a => Complex.exp (2 * Real.pi * Complex.I * ((e a i₀).val : ℂ) / (n i₀ : ℂ))
  have hχ_mul : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    dsimp only [χ]; rw [← Complex.exp_add, map_add, DirectSum.add_apply, Complex.exp_eq_exp_iff_exists_int]
    set q : ℕ := ((e a i₀).val + (e b i₀).val) / n i₀
    have hdiv : ((e a i₀ + e b i₀).val : ℂ) = ((e a i₀).val : ℂ) + ((e b i₀).val : ℂ) - (q : ℂ) * (n i₀ : ℂ) := by
      have hN : (e a i₀ + e b i₀).val + q * n i₀ = (e a i₀).val + (e b i₀).val := by
        rw [ZMod.val_add, add_comm]; simpa [q, mul_comm] using (Nat.div_add_mod ((e a i₀).val + (e b i₀).val) (n i₀))
      have hC : ((e a i₀ + e b i₀).val : ℂ) + (q : ℂ) * (n i₀ : ℂ) = ((e a i₀).val : ℂ) + ((e b i₀).val : ℂ) := by
        exact_mod_cast hN
      linear_combination hC
    have hn0 : (n i₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨-(q : ℤ), ?_⟩
    rw [hdiv]; push_cast; field_simp [hn0]; ring
  have hχ0 : χ 0 = 1 := by simp [χ]
  have hχne : χ a₀ ≠ 1 := by
    intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hn0 : (n i₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((e a₀ i₀).val : ℂ) = (k : ℂ) * (n i₀ : ℂ) := by
      have h' : ((e a₀ i₀).val : ℂ) / (n i₀ : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hk)
      exact (div_eq_iff hn0).mp h'
    have hZ : ((e a₀ i₀).val : ℤ) = k * (n i₀ : ℤ) := by exact_mod_cast hdiv
    have hlt := ZMod.val_lt (e a₀ i₀)
    have hpos : 0 < (e a₀ i₀).val := Nat.pos_of_ne_zero fun hz => hi₀ (by rw [← ZMod.natCast_zmod_val (e a₀ i₀), hz, Nat.cast_zero])
    have : k = 0 ∨ 1 ≤ k ∨ k ≤ -1 := by omega
    rcases this with rfl | hge | hle <;> nlinarith
  have hsum : (∑ a : A, χ a) = 0 := by
    have hshift : χ a₀ * (∑ a : A, χ a) = ∑ a : A, χ a := by
      rw [Finset.mul_sum]; simp_rw [← hχ_mul]; exact Fintype.sum_equiv (Equiv.addLeft a₀) _ _ fun _ => rfl
    exact (mul_eq_zero.mp (by linear_combination hshift : (χ a₀ - 1) * (∑ a : A, χ a) = 0)).resolve_left (sub_ne_zero.mpr hχne)
  exact ⟨χ, hχ0, hχ_mul, hsum⟩

private lemma zmod_zero_ne_neg_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : (0 : ZMod N) ≠ -1 := fun h => by
  have h1 : (1 : ZMod N) = 0 := by rw [← neg_eq_zero, ← h]
  have hv := ZMod.val_one_eq_one_mod N
  rw [h1, ZMod.val_zero, Nat.mod_eq_of_lt (by omega : 1 < N)] at hv; exact one_ne_zero hv.symm

/-- **Explicit Excited-State Witness (`E = 4`):** for every nontrivial finite Abelian pre-modular
category `𝒜` and every `2 ≤ Lx, Ly, Lz`, a single-edge character excitation on `|Ψ_0⟩` is a
nonzero eigenstate of `H_WW` with exact energy `E = 4`. -/
theorem walkerWang_exists_excited_eigenstate [Nontrivial A] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hLz : 2 ≤ Lz) :
    ∃ ψ : HilbWW A Lx Ly Lz, ψ ≠ 0 ∧ ψ ∉ LinearMap.ker (H_WW L) ∧ H_WW L ψ = (4 : ℂ) • ψ := by
  obtain ⟨χ, hχ0, hχ_mul, hχ_sum⟩ := exists_nontrivial_char (A := A)
  have hχ_sum_neg : (∑ a : A, χ (-a)) = 0 := (Fintype.sum_equiv (Equiv.neg A) _ _ fun _ => rfl).trans hχ_sum
  let e₀ : E Lx Ly Lz := ((0, 0, 0), 0)
  let ψ₀ := gsVecWW L hLx hLy hLz 0
  have hψ₀ : ψ₀ ∈ LinearMap.ker (H_WW L) := gsVecWW_mem_ker L hLx hLy hLz 0
  let ψ : HilbWW A Lx Ly Lz := fun c => χ (c e₀) * ψ₀ c
  have hψne : ψ ≠ 0 := fun h0 => by
    have hv := congrFun h0 (canonCycle 0 0 0)
    have h1 : gsVecWW L hLx hLy hLz 0 (canonCycle 0 0 0) = 1 := by
      simpa using gsVecWW_apply_canonCycle L hLx hLy hLz 0 0
    simp only [ψ, ψ₀, canonCycle_zero_eq, Pi.zero_apply, hχ0, one_mul] at hv
    rw [← canonCycle_zero_eq (A := A), h1] at hv; exact one_ne_zero hv
  have hV : ∀ v, vertexProj A Lx Ly Lz v ψ = ψ := fun v => funext fun c => by
    rw [vertexProj_apply]; have h1 := congrFun (((mem_ker_H_WW_iff_proj L ψ₀).mp hψ₀).1 v) c
    rw [vertexProj_apply] at h1; dsimp only [ψ]; split_ifs with hv
    · rfl
    · rw [if_neg hv] at h1; rw [← h1, mul_zero]
  have hsh : ∀ p a, plaqShift L p a ψ = χ (-(bdry2 (Pi.single p a) e₀)) • ψ := fun p a => funext fun c => by
    rw [plaqShift_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := congrFun (plaqShift_eq_of_ker_H_WW L hψ₀ p a) c; rw [plaqShift_apply] at h1
    by_cases hg : div c (guardVerts p).1 = 0 ∧ div c (guardVerts p).2 = 0
    · rw [if_pos hg] at h1 ⊢; dsimp only [ψ]
      rw [show (c - bdry2 (Pi.single p a)) e₀ = c e₀ + (-bdry2 (Pi.single p a) e₀) by simp [sub_eq_add_neg],
        hχ_mul, show wwPhase L p a (c - bdry2 (Pi.single p a)) *
          (χ (c e₀) * χ (-bdry2 (Pi.single p a) e₀) * ψ₀ (c - bdry2 (Pi.single p a))) =
          χ (-bdry2 (Pi.single p a) e₀) * (χ (c e₀) * (wwPhase L p a (c - bdry2 (Pi.single p a)) *
            ψ₀ (c - bdry2 (Pi.single p a)))) by ring, h1]
    · rw [if_neg hg] at h1 ⊢; dsimp only [ψ]; rw [← h1, mul_zero, mul_zero]
  let p1 : P Lx Ly Lz := ((0, 0, 0), 2); let p2 : P Lx Ly Lz := ((0, -1, 0), 2)
  let p3 : P Lx Ly Lz := ((0, 0, -1), 1); let p4 : P Lx Ly Lz := ((0, 0, 0), 1)
  have h01y : (0 : ZMod Ly) ≠ -1 := zmod_zero_ne_neg_one hLy
  have h01z : (0 : ZMod Lz) ≠ -1 := zmod_zero_ne_neg_one hLz
  have hS : ({p1, p2, p3, p4} : Finset (P Lx Ly Lz)).card = 4 := by
    simp [p1, p2, p3, p4, h01y, h01z, Ne.symm h01z]
  have hP : ∀ p : P Lx Ly Lz, plaqProj L p ψ = if p ∈ ({p1, p2, p3, p4} : Finset (P Lx Ly Lz)) then 0 else ψ := fun p => by
    have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [plaqProj, LinearMap.smul_apply, LinearMap.sum_apply, hsh, ← Finset.sum_smul, smul_smul]
    have hcoef : ∀ a : A, bdry2 (Pi.single p a) e₀ =
        (if p = p1 then a else 0) - (if p = p2 then a else 0) + (if p = p3 then a else 0) - (if p = p4 then a else 0) := fun a => by
      simp [bdry2, e₀, plaqDirs, stepBack, p1, p2, p3, p4, Pi.single_apply, eq_comm]
    by_cases hp : p ∈ ({p1, p2, p3, p4} : Finset (P Lx Ly Lz))
    · rw [if_pos hp]; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      have hsum0 : (∑ a : A, χ (-bdry2 (Pi.single p a) e₀)) = 0 := by
        rcases hp with rfl | rfl | rfl | rfl
        · simpa [hcoef, p1, p2, p3, p4, h01y, h01z] using hχ_sum_neg
        · simpa [hcoef, p1, p2, p3, p4, h01y, h01z, Ne.symm h01y] using hχ_sum
        · simpa [hcoef, p1, p2, p3, p4, h01y, h01z, Ne.symm h01z] using hχ_sum_neg
        · simpa [hcoef, p1, p2, p3, p4, h01y, h01z] using hχ_sum
      rw [hsum0, mul_zero, zero_smul]
    · rw [if_neg hp]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      have hsum1 : (∑ a : A, χ (-bdry2 (Pi.single p a) e₀)) = (Fintype.card A : ℂ) := by
        simp [hcoef, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hχ0]
      rw [hsum1, show (1 : ℂ) / (Fintype.card A : ℂ) * (Fintype.card A : ℂ) = 1 by field_simp [hA], one_smul]
  have hH : H_WW L ψ = (4 : ℂ) • ψ := by
    simp only [H_WW, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply, Module.End.one_apply,
      hV, sub_self, Finset.sum_const_zero, zero_add, hP]
    rw [Finset.sum_congr rfl fun p _ => show ψ - (if p ∈ ({p1, p2, p3, p4} : Finset _) then 0 else ψ) =
        if p ∈ ({p1, p2, p3, p4} : Finset _) then ψ else 0 by split_ifs <;> simp,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS, ← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  exact ⟨ψ, hψne, fun hk => hψne (by rw [LinearMap.mem_ker, hH] at hk; exact (smul_eq_zero.mp hk).resolve_left (by norm_num)), hH⟩

end SpectralGap

end EverythingIsALie.Gauge.WalkerWang3D
