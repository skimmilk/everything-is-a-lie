/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.TwoGroupLattice3DCohomology

/-!
# 3+1D Discrete 2-Group Lattice Gauge Theory on `T³(Lx, Ly, Lz)`: Local Projectors & Commutativity

Constructs the concrete finite-dimensional Hilbert space `Hilb2G Lx Ly Lz := Cfg2G Lx Ly Lz → ℂ`
and all strictly local Hermitian orthogonal projectors of the 3+1D discrete abelian 2-group
`(G = ℤ₂³, A = ℤ₂, β_c)` lattice gauge theory on `T³(Lx, Ly, Lz)`:

1. **Diagonal & Permutation Operator Primitives:** `diagProj`, `permOp`, and the standard
   Hermitian inner product `innerProd2G` on `Hilb2G Lx Ly Lz`.
2. **Strictly Local 2-Group Projectors:** Plaquette 0-form flatness projectors `B_p = plaqProj2G p`,
   Postnikov-twisted 3-cube 2-form flatness projectors `B_q^c = cubeProj2G c q`, 1-form edge gauge
   projectors `A_e = edgeProj2G e`, local star products `A_star(v) = starEdgeProj v`, and
   Postnikov-dressed 0-form vertex gauge projectors `A_{v, i}^c = vertProj2G c v i`.
3. **Full Pairwise Commutativity & Commuting-Projector Hamiltonian:** Proves Hermiticity,
   idempotence, and full pairwise commutativity `termProj_comm` across all pairs of projectors
   (`[A_{u, i}^c, A_{v, j}^c] = 0`, `[A_{v, i}^c, B_q^c] = 0`, `[A_e, B_q^c] = 0`, etc.), and
   defines the local Hamiltonian `H_2G c` and ground-state subspace `groundSpace2G c`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D

open EverythingIsALie.Gauge EverythingIsALie.TQFT.ToricCode3DZN

/-! ### 1. Hilbert Space, Inner Product, and Diagonal / Permutation Operator Primitives -/

/-- Many-body Hilbert space `ℂ^{(ℤ₂³)^E × ℤ₂^P}` of the 3+1D 2-group lattice gauge theory. -/
abbrev Hilb2G (Lx Ly Lz : ℕ) := Cfg2G Lx Ly Lz → ℂ
/-- Linear operators on `Hilb2G Lx Ly Lz`. -/
abbrev Op2G (Lx Ly Lz : ℕ) := Module.End ℂ (Hilb2G Lx Ly Lz)

lemma op2G_ext {Lx Ly Lz : ℕ} {T₁ T₂ : Op2G Lx Ly Lz}
    (h : ∀ (ψ : Hilb2G Lx Ly Lz) (cfg : Cfg2G Lx Ly Lz), T₁ ψ cfg = T₂ ψ cfg) : T₁ = T₂ :=
  LinearMap.ext fun ψ => funext (h ψ)

instance instDecidableIsLocFlat {Lx Ly Lz : ℕ} (v : V Lx Ly Lz) (g : Cfg1 Lx Ly Lz) :
    Decidable (IsLocFlat v g) := by
  unfold IsLocFlat; infer_instance

section InnerProd
variable {Lx Ly Lz : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_cfg conj(ψ cfg) * φ cfg` on `Hilb2G`. -/
def innerProd2G (ψ φ : Hilb2G Lx Ly Lz) : ℂ := ∑ cfg : Cfg2G Lx Ly Lz, star (ψ cfg) * φ cfg

lemma innerProd2G_conj_symm (ψ φ : Hilb2G Lx Ly Lz) : star (innerProd2G ψ φ) = innerProd2G φ ψ := by
  unfold innerProd2G; rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]
lemma innerProd2G_add_left (ψ₁ ψ₂ φ : Hilb2G Lx Ly Lz) :
    innerProd2G (ψ₁ + ψ₂) φ = innerProd2G ψ₁ φ + innerProd2G ψ₂ φ := by
  simp [innerProd2G, add_mul, Finset.sum_add_distrib]
lemma innerProd2G_sub_left (ψ₁ ψ₂ φ : Hilb2G Lx Ly Lz) :
    innerProd2G (ψ₁ - ψ₂) φ = innerProd2G ψ₁ φ - innerProd2G ψ₂ φ := by
  simp [innerProd2G, sub_mul, Finset.sum_sub_distrib]
lemma innerProd2G_add_right (ψ φ₁ φ₂ : Hilb2G Lx Ly Lz) :
    innerProd2G ψ (φ₁ + φ₂) = innerProd2G ψ φ₁ + innerProd2G ψ φ₂ := by
  simp [innerProd2G, mul_add, Finset.sum_add_distrib]
lemma innerProd2G_sub_right (ψ φ₁ φ₂ : Hilb2G Lx Ly Lz) :
    innerProd2G ψ (φ₁ - φ₂) = innerProd2G ψ φ₁ - innerProd2G ψ φ₂ := by
  simp [innerProd2G, mul_sub, Finset.sum_sub_distrib]
lemma innerProd2G_smul_left (r : ℂ) (ψ φ : Hilb2G Lx Ly Lz) :
    innerProd2G (r • ψ) φ = star r * innerProd2G ψ φ := by
  simp only [innerProd2G, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma innerProd2G_smul_right (r : ℂ) (ψ φ : Hilb2G Lx Ly Lz) :
    innerProd2G ψ (r • φ) = r * innerProd2G ψ φ := by
  simp only [innerProd2G, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
lemma innerProd2G_sum_right {ι : Type*} (S : Finset ι) (ψ : Hilb2G Lx Ly Lz) (f : ι → Hilb2G Lx Ly Lz) :
    innerProd2G ψ (∑ i ∈ S, f i) = ∑ i ∈ S, innerProd2G ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [innerProd2G]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerProd2G_add_right, ih]

lemma innerProd2G_self_re_nonneg (ψ : Hilb2G Lx Ly Lz) : 0 ≤ (innerProd2G ψ ψ).re := by
  unfold innerProd2G; rw [Complex.re_sum]; refine Finset.sum_nonneg fun x _ => ?_
  have h : (star (ψ x) * ψ x).re = (ψ x).re ^ 2 + (ψ x).im ^ 2 := by simp [Complex.mul_re]; ring
  rw [h]; positivity

lemma innerProd2G_self_eq_zero_iff (ψ : Hilb2G Lx Ly Lz) : innerProd2G ψ ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h; have hre : (innerProd2G ψ ψ).re = 0 := by rw [h]; rfl
    unfold innerProd2G at hre; rw [Complex.re_sum] at hre
    have hnn : ∀ x : Cfg2G Lx Ly Lz, 0 ≤ (star (ψ x) * ψ x).re := fun x => by
      have : (star (ψ x) * ψ x).re = (ψ x).re ^ 2 + (ψ x).im ^ 2 := by simp [Complex.mul_re]; ring
      rw [this]; positivity
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hnn x)).mp hre
    funext x; have hx := hall x (Finset.mem_univ x)
    have hsq : (ψ x).re ^ 2 + (ψ x).im ^ 2 = 0 := by
      have : (star (ψ x) * ψ x).re = (ψ x).re ^ 2 + (ψ x).im ^ 2 := by simp [Complex.mul_re]; ring
      linarith
    exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
  · rintro rfl; simp [innerProd2G]

lemma innerProd2G_self_re_pos {ψ : Hilb2G Lx Ly Lz} (hψ : ψ ≠ 0) : 0 < (innerProd2G ψ ψ).re := by
  refine lt_of_le_of_ne (innerProd2G_self_re_nonneg ψ) fun h0 => hψ ?_
  have him : (innerProd2G ψ ψ).im = 0 := by
    unfold innerProd2G; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun x _ => by simp [Complex.mul_im]; ring
  exact (innerProd2G_self_eq_zero_iff ψ).mp (Complex.ext h0.symm him)

end InnerProd

section LocalOperators
variable {Lx Ly Lz : ℕ}

/-- Diagonal orthogonal projector onto configurations satisfying predicate `pred`. -/
def diagProj (pred : Cfg2G Lx Ly Lz → Prop) [DecidablePred pred] : Op2G Lx Ly Lz where
  toFun ψ cfg := if pred cfg then ψ cfg else 0
  map_add' _ _ := by funext x; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by funext x; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

lemma diagProj_sq (P : Cfg2G Lx Ly Lz → Prop) [DecidablePred P] : diagProj P * diagProj P = diagProj P :=
  op2G_ext fun ψ x => by simp only [Module.End.mul_apply, diagProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
lemma diagProj_comm (P Q : Cfg2G Lx Ly Lz → Prop) [DecidablePred P] [DecidablePred Q] :
    diagProj P * diagProj Q = diagProj Q * diagProj P :=
  op2G_ext fun ψ x => by simp only [Module.End.mul_apply, diagProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
lemma diagProj_herm [NeZero Lx] [NeZero Ly] [NeZero Lz] (P : Cfg2G Lx Ly Lz → Prop) [DecidablePred P]
    (ψ φ : Hilb2G Lx Ly Lz) :
    innerProd2G (diagProj P ψ) φ = innerProd2G ψ (diagProj P φ) := by
  unfold innerProd2G; refine Finset.sum_congr rfl fun x _ => ?_
  simp only [diagProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

/-- Involutive configuration-space permutation unitary `(permOp f ψ) x = ψ (f x)`. -/
def permOp (f : Cfg2G Lx Ly Lz → Cfg2G Lx Ly Lz) : Op2G Lx Ly Lz where
  toFun ψ cfg := ψ (f cfg)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permOp_sq {f : Cfg2G Lx Ly Lz → Cfg2G Lx Ly Lz} (hf : ∀ x, f (f x) = x) :
    permOp f * permOp f = 1 := op2G_ext fun ψ x => by simp [permOp, hf]
lemma permOp_herm [NeZero Lx] [NeZero Ly] [NeZero Lz] {f : Cfg2G Lx Ly Lz → Cfg2G Lx Ly Lz}
    (hf : ∀ x, f (f x) = x) (ψ φ : Hilb2G Lx Ly Lz) :
    innerProd2G (permOp f ψ) φ = innerProd2G ψ (permOp f φ) := by
  unfold innerProd2G permOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact Fintype.sum_equiv ⟨f, f, hf, hf⟩ _ _ fun x => by simp [hf]
lemma permOp_comm_diagProj {f : Cfg2G Lx Ly Lz → Cfg2G Lx Ly Lz} {P : Cfg2G Lx Ly Lz → Prop}
    [DecidablePred P] (hP : ∀ x, P (f x) ↔ P x) : permOp f * diagProj P = diagProj P * permOp f :=
  op2G_ext fun ψ x => by
    simp only [Module.End.mul_apply, permOp, diagProj, LinearMap.coe_mk, AddHom.coe_mk, hP]

/-! ### 2. Strictly Local 2-Group Projectors `B_p`, `B_q^c`, `A_e`, `A_{v, i}^c` -/

/-- Plaquette 0-form flatness projector `B_p`. -/
def plaqProj2G (p : P Lx Ly Lz) : Op2G Lx Ly Lz :=
  diagProj fun cfg => ∀ i : Fin 3, d1 (cfg.1 i) p = 0

/-- Postnikov-twisted 3-cube 2-form flatness projector `B_q^c`. -/
def cubeProj2G (c : ZMod 2) (q : Q Lx Ly Lz) : Op2G Lx Ly Lz :=
  diagProj fun cfg => d2 cfg.2 q = betaCube c cfg.1 q

/-- Local plaquette flatness projector `B_loc(v)` around vertex `v`. -/
def locPlaqProj (v : V Lx Ly Lz) : Op2G Lx Ly Lz :=
  diagProj fun cfg => IsLocFlat v cfg.1

/-- 1-form edge gauge-shift involution `(g, b) ↦ (g, b + d₁ δ_e)` and operator `X_e`, projector `A_e`. -/
def edgeShiftMap (e : E Lx Ly Lz) (cfg : Cfg2G Lx Ly Lz) : Cfg2G Lx Ly Lz :=
  (cfg.1, cfg.2 + d1 (Pi.single e (1 : ZMod 2)))

lemma edgeShiftMap_inv (e : E Lx Ly Lz) (cfg : Cfg2G Lx Ly Lz) :
    edgeShiftMap e (edgeShiftMap e cfg) = cfg := by
  rcases cfg with ⟨g, b⟩; refine Prod.ext rfl ?_
  funext p; simp only [edgeShiftMap, Pi.add_apply, add_assoc, z2_add_self, add_zero]

lemma edgeShiftMap_comm (e₁ e₂ : E Lx Ly Lz) (cfg : Cfg2G Lx Ly Lz) :
    edgeShiftMap e₁ (edgeShiftMap e₂ cfg) = edgeShiftMap e₂ (edgeShiftMap e₁ cfg) := by
  rcases cfg with ⟨g, b⟩; refine Prod.ext rfl ?_; simp only [edgeShiftMap]; abel

def edgeShift2G (e : E Lx Ly Lz) : Op2G Lx Ly Lz := permOp (edgeShiftMap e)
noncomputable def edgeProj2G (e : E Lx Ly Lz) : Op2G Lx Ly Lz := ((1 : ℂ) / 2) • (1 + edgeShift2G e)

lemma edgeShift2G_comm (e₁ e₂ : E Lx Ly Lz) : edgeShift2G e₁ * edgeShift2G e₂ = edgeShift2G e₂ * edgeShift2G e₁ :=
  op2G_ext fun ψ x => by simp only [Module.End.mul_apply, edgeShift2G, permOp, LinearMap.coe_mk, AddHom.coe_mk, edgeShiftMap_comm]
lemma edgeShift2G_mul_edgeProj2G (e : E Lx Ly Lz) : edgeShift2G e * edgeProj2G e = edgeProj2G e := by
  unfold edgeProj2G; rw [mul_smul_comm, mul_add, mul_one, edgeShift2G, permOp_sq (edgeShiftMap_inv e), add_comm]
lemma edgeProj2G_sq (e : E Lx Ly Lz) : edgeProj2G e * edgeProj2G e = edgeProj2G e := by
  conv_lhs => arg 1; rw [edgeProj2G]
  rw [smul_mul_assoc, add_mul, one_mul, edgeShift2G_mul_edgeProj2G, ← two_smul ℂ, smul_smul]; norm_num
lemma edgeProj2G_comm (e₁ e₂ : E Lx Ly Lz) : edgeProj2G e₁ * edgeProj2G e₂ = edgeProj2G e₂ * edgeProj2G e₁ := by
  unfold edgeProj2G; rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
  congr 2; simp only [add_mul, mul_add, one_mul, mul_one, edgeShift2G_comm e₁ e₂]; abel
lemma edgeProj2G_herm [NeZero Lx] [NeZero Ly] [NeZero Lz] (e : E Lx Ly Lz) (ψ φ : Hilb2G Lx Ly Lz) :
    innerProd2G (edgeProj2G e ψ) φ = innerProd2G ψ (edgeProj2G e φ) := by
  simp only [edgeProj2G, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    innerProd2G_smul_left, innerProd2G_smul_right, innerProd2G_add_left, innerProd2G_add_right]
  have hhalf : star ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by simp
  rw [hhalf, edgeShift2G, permOp_herm (edgeShiftMap_inv e)]

lemma edgeProj2G_pairwise (S : Finset (E Lx Ly Lz)) :
    (S : Set (E Lx Ly Lz)).Pairwise (Function.onFun Commute fun e => edgeProj2G (Lx := Lx) (Ly := Ly) (Lz := Lz) e) :=
  fun e₁ _ e₂ _ _ => edgeProj2G_comm e₁ e₂

/-- Local star product of the 6 1-form edge projectors incident to vertex `v`: `A_star(v)`. -/
noncomputable def starEdgeProj (v : V Lx Ly Lz) : Op2G Lx Ly Lz :=
  (starEdges v).noncommProd edgeProj2G (edgeProj2G_pairwise (starEdges v))

lemma comm_noncommProd2G {ι : Type*} (S : Finset ι) (f : ι → Op2G Lx Ly Lz)
    (hp : (S : Set ι).Pairwise (Function.onFun Commute f)) (T : Op2G Lx Ly Lz)
    (hT : ∀ i ∈ S, T * f i = f i * T) : T * S.noncommProd f hp = S.noncommProd f hp * T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hp' : (S : Set ι).Pairwise (Function.onFun Commute f) :=
      fun _ hi _ hj hij => hp (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    rw [Finset.noncommProd_insert_of_notMem S a f hp ha, ← mul_assoc, hT a (Finset.mem_insert_self a S),
      mul_assoc, ih hp' (fun i hi => hT i (Finset.mem_insert_of_mem hi)), ← mul_assoc]

lemma sq_noncommProd2G {ι : Type*} (S : Finset ι) (f : ι → Op2G Lx Ly Lz)
    (hp : (S : Set ι).Pairwise (Function.onFun Commute f)) (hsq : ∀ i ∈ S, f i * f i = f i) :
    S.noncommProd f hp * S.noncommProd f hp = S.noncommProd f hp := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hp' : (S : Set ι).Pairwise (Function.onFun Commute f) :=
      fun _ hi _ hj hij => hp (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    have hc : S.noncommProd f hp' * f a = f a * S.noncommProd f hp' :=
      (comm_noncommProd2G S f hp' (f a) fun i hi =>
        hp (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))).symm
    rw [Finset.noncommProd_insert_of_notMem S a f hp ha]
    calc (f a * S.noncommProd f hp') * (f a * S.noncommProd f hp')
        = (f a * f a) * (S.noncommProd f hp' * S.noncommProd f hp') := by rw [mul_assoc, ← mul_assoc _ (f a), hc]; simp [mul_assoc]
      _ = f a * S.noncommProd f hp' := by rw [hsq a (Finset.mem_insert_self a S), ih hp' (fun i hi => hsq i (Finset.mem_insert_of_mem hi))]

lemma herm_noncommProd2G [NeZero Lx] [NeZero Ly] [NeZero Lz] {ι : Type*} (S : Finset ι) (f : ι → Op2G Lx Ly Lz)
    (hp : (S : Set ι).Pairwise (Function.onFun Commute f))
    (hh : ∀ i ∈ S, ∀ ψ φ, innerProd2G (f i ψ) φ = innerProd2G ψ (f i φ)) (ψ φ : Hilb2G Lx Ly Lz) :
    innerProd2G (S.noncommProd f hp ψ) φ = innerProd2G ψ (S.noncommProd f hp φ) := by
  classical
  induction S using Finset.induction_on generalizing ψ φ with
  | empty => simp [Finset.noncommProd_empty]
  | insert a S ha ih =>
    have hp' : (S : Set ι).Pairwise (Function.onFun Commute f) :=
      fun _ hi _ hj hij => hp (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
    have hc : f a * S.noncommProd f hp' = S.noncommProd f hp' * f a :=
      comm_noncommProd2G S f hp' (f a) fun i hi =>
        hp (Finset.mem_insert_self a S) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [Finset.noncommProd_insert_of_notMem S a f hp ha, Module.End.mul_apply,
      hh a (Finset.mem_insert_self a S), ih hp' (fun i hi => hh i (Finset.mem_insert_of_mem hi)),
      ← Module.End.mul_apply, ← hc]

private lemma starEdgeProj_absorb_edge {v : V Lx Ly Lz} {e : E Lx Ly Lz} (he : e ∈ starEdges v) :
    edgeShift2G e * starEdgeProj v = starEdgeProj v := by
  have hins : insert e ((starEdges v).erase e) = starEdges v := Finset.insert_erase he
  have h1 : starEdgeProj v = edgeProj2G e * ((starEdges v).erase e).noncommProd edgeProj2G
      (edgeProj2G_pairwise _) := by
    unfold starEdgeProj
    simpa only [hins] using Finset.noncommProd_insert_of_notMem ((starEdges v).erase e) e edgeProj2G
      (by rw [hins]; exact edgeProj2G_pairwise (starEdges v)) (Finset.notMem_erase e _)
  rw [h1, ← mul_assoc, edgeShift2G_mul_edgeProj2G]

/-- Postnikov-dressed 0-form vertex gauge-shift involution `S_{v, i}^c` and local projector `A_{v, i}^c`. -/
def vertShiftMap (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) (cfg : Cfg2G Lx Ly Lz) : Cfg2G Lx Ly Lz :=
  (shift1Comp cfg.1 i (deltaV v), cfg.2 + zetaComp c cfg.1 i (deltaV v))

lemma vertShiftMap_inv (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) (cfg : Cfg2G Lx Ly Lz) :
    vertShiftMap c v i (vertShiftMap c v i cfg) = cfg := by
  rcases cfg with ⟨g, b⟩
  refine Prod.ext (shift1Comp_self g i (deltaV v)) ?_
  dsimp only [vertShiftMap]; rw [zetaComp_shift1Comp_same]
  funext p; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]

def vertShift2G (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) : Op2G Lx Ly Lz :=
  permOp (vertShiftMap c v i)

/-- Strictly local 0-form vertex projector `A_{v, i}^c = B_loc(v) * A_star(v) * (1 + S_{v, i}^c)/2`. -/
noncomputable def vertProj2G (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) : Op2G Lx Ly Lz :=
  locPlaqProj v * starEdgeProj v * (((1 : ℂ) / 2) • (1 + vertShift2G c v i))

/-! ### 3. Full Pairwise Commutativity, Hermiticity, Idempotence, and Hamiltonian `H_2G c` -/

lemma edgeShift2G_comm_plaq (e : E Lx Ly Lz) (p : P Lx Ly Lz) :
    edgeShift2G e * plaqProj2G p = plaqProj2G p * edgeShift2G e :=
  permOp_comm_diagProj fun _ => Iff.rfl
lemma edgeShift2G_comm_locPlaq (e : E Lx Ly Lz) (v : V Lx Ly Lz) :
    edgeShift2G e * locPlaqProj v = locPlaqProj v * edgeShift2G e :=
  permOp_comm_diagProj fun _ => Iff.rfl
lemma edgeShift2G_comm_cube (e : E Lx Ly Lz) (c : ZMod 2) (q : Q Lx Ly Lz) :
    edgeShift2G e * cubeProj2G c q = cubeProj2G c q * edgeShift2G e :=
  permOp_comm_diagProj fun ⟨g, b⟩ => by simp [edgeShiftMap, d2_add, d2_comp_d1]
lemma edgeProj2G_comm_plaq (e : E Lx Ly Lz) (p : P Lx Ly Lz) :
    edgeProj2G e * plaqProj2G p = plaqProj2G p * edgeProj2G e := by
  unfold edgeProj2G; rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, edgeShift2G_comm_plaq]
lemma edgeProj2G_comm_locPlaq (e : E Lx Ly Lz) (v : V Lx Ly Lz) :
    edgeProj2G e * locPlaqProj v = locPlaqProj v * edgeProj2G e := by
  unfold edgeProj2G; rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, edgeShift2G_comm_locPlaq]
lemma edgeProj2G_comm_cube (e : E Lx Ly Lz) (c : ZMod 2) (q : Q Lx Ly Lz) :
    edgeProj2G e * cubeProj2G c q = cubeProj2G c q * edgeProj2G e := by
  unfold edgeProj2G; rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, edgeShift2G_comm_cube]

lemma vertShift2G_comm_plaq (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) (p : P Lx Ly Lz) :
    vertShift2G c v i * plaqProj2G p = plaqProj2G p * vertShift2G c v i :=
  permOp_comm_diagProj fun ⟨g, b⟩ => by simp [vertShiftMap, d1_shift1Comp]
lemma vertShift2G_comm_locPlaq (c : ZMod 2) (u v : V Lx Ly Lz) (i : Fin 3) :
    vertShift2G c u i * locPlaqProj v = locPlaqProj v * vertShift2G c u i :=
  permOp_comm_diagProj fun ⟨g, b⟩ => by simp [vertShiftMap, IsLocFlat, d1_shift1Comp]
lemma vertShift2G_comm_edgeShift (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) (e : E Lx Ly Lz) :
    vertShift2G c v i * edgeShift2G e = edgeShift2G e * vertShift2G c v i :=
  op2G_ext fun ψ ⟨g, b⟩ => by
    simp only [Module.End.mul_apply, vertShift2G, edgeShift2G, permOp, LinearMap.coe_mk, AddHom.coe_mk,
      vertShiftMap, edgeShiftMap]; congr 1; refine Prod.ext rfl ?_; rw [add_right_comm]
lemma vertShift2G_comm_edgeProj (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) (e : E Lx Ly Lz) :
    vertShift2G c v i * edgeProj2G e = edgeProj2G e * vertShift2G c v i := by
  unfold edgeProj2G; rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, vertShift2G_comm_edgeShift]
lemma vertShift2G_comm_starEdge (c : ZMod 2) (u v : V Lx Ly Lz) (i : Fin 3) :
    vertShift2G c u i * starEdgeProj v = starEdgeProj v * vertShift2G c u i :=
  comm_noncommProd2G _ _ _ _ fun e _ => vertShift2G_comm_edgeProj c u i e

lemma starEdgeProj_comm_diagProj {P : Cfg2G Lx Ly Lz → Prop} [DecidablePred P] (v : V Lx Ly Lz)
    (h : ∀ e, edgeProj2G e * diagProj P = diagProj P * edgeProj2G e) :
    starEdgeProj v * diagProj P = diagProj P * starEdgeProj v :=
  (comm_noncommProd2G _ _ _ _ fun e _ => (h e).symm).symm

/-- **Exact `[A_{v, i}^c, B_q^c] = 0`:** local vertex gauge projectors commute with Postnikov cube projectors. -/
theorem vertProj2G_comm_cube (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) (q : Q Lx Ly Lz) :
    vertProj2G c v i * cubeProj2G c q = cubeProj2G c q * vertProj2G c v i := by
  have hloc : locPlaqProj v * vertShift2G c v i * cubeProj2G c q =
      cubeProj2G c q * (locPlaqProj v * vertShift2G c v i) := by
    refine op2G_ext fun ψ ⟨g, b⟩ => ?_
    simp only [Module.End.mul_apply, locPlaqProj, vertShift2G, cubeProj2G, diagProj, permOp,
      LinearMap.coe_mk, AddHom.coe_mk, vertShiftMap]
    by_cases hfl : IsLocFlat v g
    · have hd2 := congrFun (d2_zetaComp_deltaV c v i g hfl) q
      simp only [Pi.add_apply] at hd2
      have hiff : d2 (b + zetaComp c g i (deltaV v)) q = betaCube c (shift1Comp g i (deltaV v)) q ↔
          d2 b q = betaCube c g q := by
        rw [d2_add, Pi.add_apply, hd2]
        constructor <;> intro h
        · exact z2_eq_of_add_eq_zero (by
            have h1 := congrArg (· + betaCube c (shift1Comp g i (deltaV v)) q) h
            simp only [z2_add_self] at h1; rw [← h1]; ring_nf; simp [z2_two])
        · rw [h]; ring_nf; simp [z2_two]
      simp [hfl, hiff]
    · simp [hfl]
  have hse : starEdgeProj v * cubeProj2G c q = cubeProj2G c q * starEdgeProj v :=
    starEdgeProj_comm_diagProj v fun e => edgeProj2G_comm_cube e c q
  have hlc : locPlaqProj v * cubeProj2G c q = cubeProj2G c q * locPlaqProj v := diagProj_comm _ _
  have hls : locPlaqProj v * starEdgeProj v = starEdgeProj v * locPlaqProj v :=
    (starEdgeProj_comm_diagProj v fun e => edgeProj2G_comm_locPlaq e v).symm
  unfold vertProj2G
  rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_add, mul_one, add_mul, mul_add]
  refine congrArg (((1 : ℂ) / 2) • ·) (congrArg₂ (· + ·) ?_ ?_)
  · rw [mul_assoc, hse, ← mul_assoc, hlc, mul_assoc]
  · calc locPlaqProj v * starEdgeProj v * vertShift2G c v i * cubeProj2G c q
        = starEdgeProj v * (locPlaqProj v * vertShift2G c v i * cubeProj2G c q) := by rw [hls]; simp only [mul_assoc]
      _ = starEdgeProj v * (cubeProj2G c q * (locPlaqProj v * vertShift2G c v i)) := by rw [hloc]
      _ = cubeProj2G c q * (locPlaqProj v * starEdgeProj v * vertShift2G c v i) := by
          rw [← mul_assoc, hse, mul_assoc, ← mul_assoc (starEdgeProj v), ← hls]

private lemma starEdgeProj_d1_inv {v : V Lx Ly Lz} {α : C1 Lx Ly Lz}
    (hsupp : ∀ e, e ∉ starEdges v → α e = 0) (ψ : Hilb2G Lx Ly Lz) (g : Cfg1 Lx Ly Lz) (b : C2 Lx Ly Lz) :
    starEdgeProj v ψ (g, b + d1 α) = starEdgeProj v ψ (g, b) := by
  have hα : α = ∑ e ∈ (starEdges v).filter (fun e => α e = 1), Pi.single e (1 : ZMod 2) := by
    funext e; rw [Finset.sum_apply]
    by_cases he : e ∈ starEdges v
    · by_cases h1 : α e = 1
      · rw [Finset.sum_eq_single e (fun e' _ hne => Pi.single_eq_of_ne (Ne.symm hne) _)
          (fun hnot => absurd (Finset.mem_filter.mpr ⟨he, h1⟩) hnot)]; simp [h1]
      · have h0 : α e = 0 := by rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (α e) with h | h; exact h; exact absurd h h1
        rw [h0, Finset.sum_eq_zero]; intro e' he'
        have hne : e ≠ e' := fun h => h1 (h ▸ (Finset.mem_filter.mp he').2)
        simp [Pi.single_eq_of_ne hne]
    · rw [hsupp e he, Finset.sum_eq_zero]; intro e' he'
      have hne : e ≠ e' := fun h => he (h ▸ (Finset.mem_filter.mp he').1)
      simp [Pi.single_eq_of_ne hne]
  have hind : ∀ S : Finset (E Lx Ly Lz), (∀ e ∈ S, e ∈ starEdges v) →
      ∀ b' : C2 Lx Ly Lz, starEdgeProj v ψ (g, b' + d1 (∑ e ∈ S, Pi.single e (1 : ZMod 2))) =
        starEdgeProj v ψ (g, b') := by
    intro S; classical
    induction S using Finset.induction_on with
    | empty => intro _ b'; simp [d1_zero]
    | insert e S heS ih =>
      intro hsub b'
      rw [Finset.sum_insert heS, d1_add, ← add_assoc,
        ih (fun e' he' => hsub e' (Finset.mem_insert_of_mem he'))]
      have habs := congrFun (LinearMap.congr_fun (starEdgeProj_absorb_edge (hsub e (Finset.mem_insert_self e S))) ψ) (g, b')
      simpa only [Module.End.mul_apply, edgeShift2G, permOp, LinearMap.coe_mk, AddHom.coe_mk, edgeShiftMap] using habs
  rw [hα]; exact hind _ (fun e he => (Finset.mem_filter.mp he).1) b

/-- **Exact `[A_{u, i}^c, A_{v, j}^c] = 0`:** all 0-form vertex projectors mutually commute everywhere. -/
theorem vertProj2G_comm (c : ZMod 2) (u v : V Lx Ly Lz) (i j : Fin 3) :
    vertProj2G c u i * vertProj2G c v j = vertProj2G c v j * vertProj2G c u i := by
  have hshift_comm : locPlaqProj u * locPlaqProj v * starEdgeProj u * vertShift2G c u i * vertShift2G c v j =
      locPlaqProj u * locPlaqProj v * starEdgeProj u * vertShift2G c v j * vertShift2G c u i := by
    refine op2G_ext fun ψ ⟨g, b⟩ => ?_
    simp only [Module.End.mul_apply, locPlaqProj, diagProj, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hu : IsLocFlat u g
    · by_cases hv : IsLocFlat v g
      · simp only [hu, hv, ↓reduceIte]
        have hc1 : starEdgeProj u * (vertShift2G c u i * vertShift2G c v j) =
            vertShift2G c u i * vertShift2G c v j * starEdgeProj u := by
          rw [← mul_assoc, ← vertShift2G_comm_starEdge, mul_assoc, ← vertShift2G_comm_starEdge, ← mul_assoc]
        have hc2 : starEdgeProj u * (vertShift2G c v j * vertShift2G c u i) =
            vertShift2G c v j * vertShift2G c u i * starEdgeProj u := by
          rw [← mul_assoc, ← vertShift2G_comm_starEdge, mul_assoc, ← vertShift2G_comm_starEdge, ← mul_assoc]
        rw [← Module.End.mul_apply (vertShift2G c u i), ← Module.End.mul_apply (starEdgeProj u),
          ← Module.End.mul_apply (vertShift2G c v j), ← Module.End.mul_apply (starEdgeProj u), hc1, hc2]
        simp only [Module.End.mul_apply, vertShift2G, permOp, LinearMap.coe_mk, AddHom.coe_mk, vertShiftMap]
        have h1g : shift1Comp (shift1Comp g i (deltaV u)) j (deltaV v) =
            shift1Comp (shift1Comp g j (deltaV v)) i (deltaV u) := by
          funext k e; simp only [shift1Comp]; split_ifs <;> simp [Pi.add_apply]; abel
        rw [h1g, add_assoc, add_assoc, zetaComp_comm_eq_d1 c u v i j g hu hv, ← add_assoc]
        exact starEdgeProj_d1_inv (commWitness_support_starEdges c u v i j g) ψ _ _
      · simp [hu, hv]
    · simp [hu]
  let P := locPlaqProj u * locPlaqProj v * starEdgeProj u * starEdgeProj v
  have hls : ∀ w₁ w₂ : V Lx Ly Lz, locPlaqProj w₁ * starEdgeProj w₂ = starEdgeProj w₂ * locPlaqProj w₁ := fun w₁ w₂ =>
    (starEdgeProj_comm_diagProj w₂ fun e => edgeProj2G_comm_locPlaq e w₁).symm
  have hss : starEdgeProj u * starEdgeProj v = starEdgeProj v * starEdgeProj u :=
    (comm_noncommProd2G _ _ _ _ fun e _ => (comm_noncommProd2G _ _ _ _ fun e' _ => edgeProj2G_comm e e').symm).symm
  have hP_s : P * (vertShift2G c u i * vertShift2G c v j) = P * (vertShift2G c v j * vertShift2G c u i) := by
    have hsv1 : starEdgeProj v * (vertShift2G c u i * vertShift2G c v j) =
        vertShift2G c u i * vertShift2G c v j * starEdgeProj v := by
      rw [← mul_assoc, ← vertShift2G_comm_starEdge, mul_assoc, ← vertShift2G_comm_starEdge, ← mul_assoc]
    have hsv2 : vertShift2G c v j * vertShift2G c u i * starEdgeProj v =
        starEdgeProj v * (vertShift2G c v j * vertShift2G c u i) := by
      rw [mul_assoc, vertShift2G_comm_starEdge, ← mul_assoc, vertShift2G_comm_starEdge, mul_assoc]
    calc P * (vertShift2G c u i * vertShift2G c v j)
        = (locPlaqProj u * locPlaqProj v * starEdgeProj u * vertShift2G c u i * vertShift2G c v j) * starEdgeProj v := by
          dsimp only [P]; rw [mul_assoc (locPlaqProj u * locPlaqProj v * starEdgeProj u), hsv1]; simp only [mul_assoc]
      _ = (locPlaqProj u * locPlaqProj v * starEdgeProj u * vertShift2G c v j * vertShift2G c u i) * starEdgeProj v := by rw [hshift_comm]
      _ = P * (vertShift2G c v j * vertShift2G c u i) := by
          dsimp only [P]; rw [mul_assoc (locPlaqProj u * locPlaqProj v * starEdgeProj u),
            mul_assoc (locPlaqProj u * locPlaqProj v * starEdgeProj u), hsv2]; simp only [mul_assoc]
  have hfacL : vertProj2G c u i * vertProj2G c v j =
      ((1 : ℂ) / 4) • (P * (1 + vertShift2G c u i + vertShift2G c v j + vertShift2G c u i * vertShift2G c v j)) := by
    unfold vertProj2G
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, show ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = 1 / 4 by norm_num]
    refine congrArg (((1 : ℂ) / 4) • ·) ?_
    have hc1 : (1 + vertShift2G c u i) * (locPlaqProj v * starEdgeProj v) =
        (locPlaqProj v * starEdgeProj v) * (1 + vertShift2G c u i) := by
      rw [add_mul, mul_add, one_mul, mul_one, ← mul_assoc, vertShift2G_comm_locPlaq, mul_assoc, vertShift2G_comm_starEdge, ← mul_assoc]
    calc locPlaqProj u * starEdgeProj u * (1 + vertShift2G c u i) * (locPlaqProj v * starEdgeProj v * (1 + vertShift2G c v j))
        = (locPlaqProj u * starEdgeProj u * (locPlaqProj v * starEdgeProj v)) * ((1 + vertShift2G c u i) * (1 + vertShift2G c v j)) := by
          rw [mul_assoc (locPlaqProj u * starEdgeProj u), ← mul_assoc (1 + vertShift2G c u i), hc1]; simp only [mul_assoc]
      _ = P * (1 + vertShift2G c u i + vertShift2G c v j + vertShift2G c u i * vertShift2G c v j) := by
          have hP : locPlaqProj u * starEdgeProj u * (locPlaqProj v * starEdgeProj v) = P := by
            dsimp only [P]; rw [mul_assoc (locPlaqProj u), ← mul_assoc (starEdgeProj u), ← hls]; simp only [mul_assoc]
          rw [hP]; refine congrArg (P * ·) (by simp only [add_mul, mul_add, one_mul, mul_one]; abel)
  have hfacR : vertProj2G c v j * vertProj2G c u i =
      ((1 : ℂ) / 4) • (P * (1 + vertShift2G c u i + vertShift2G c v j + vertShift2G c v j * vertShift2G c u i)) := by
    unfold vertProj2G
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, show ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = 1 / 4 by norm_num]
    refine congrArg (((1 : ℂ) / 4) • ·) ?_
    have hc1 : (1 + vertShift2G c v j) * (locPlaqProj u * starEdgeProj u) =
        (locPlaqProj u * starEdgeProj u) * (1 + vertShift2G c v j) := by
      rw [add_mul, mul_add, one_mul, mul_one, ← mul_assoc, vertShift2G_comm_locPlaq, mul_assoc, vertShift2G_comm_starEdge, ← mul_assoc]
    calc locPlaqProj v * starEdgeProj v * (1 + vertShift2G c v j) * (locPlaqProj u * starEdgeProj u * (1 + vertShift2G c u i))
        = (locPlaqProj v * starEdgeProj v * (locPlaqProj u * starEdgeProj u)) * ((1 + vertShift2G c v j) * (1 + vertShift2G c u i)) := by
          rw [mul_assoc (locPlaqProj v * starEdgeProj v), ← mul_assoc (1 + vertShift2G c v j), hc1]; simp only [mul_assoc]
      _ = P * (1 + vertShift2G c u i + vertShift2G c v j + vertShift2G c v j * vertShift2G c u i) := by
          have hll : locPlaqProj v * locPlaqProj u = locPlaqProj u * locPlaqProj v := diagProj_comm _ _
          have hP : locPlaqProj v * starEdgeProj v * (locPlaqProj u * starEdgeProj u) = P := by
            calc locPlaqProj v * starEdgeProj v * (locPlaqProj u * starEdgeProj u)
                = locPlaqProj v * (locPlaqProj u * starEdgeProj v) * starEdgeProj u := by
                  rw [mul_assoc (locPlaqProj v), ← mul_assoc (starEdgeProj v), ← hls, ← mul_assoc]
              _ = (locPlaqProj v * locPlaqProj u) * (starEdgeProj v * starEdgeProj u) := by
                  simp only [mul_assoc]
              _ = P := by dsimp only [P]; rw [hll, hss.symm]; simp only [mul_assoc]
          rw [hP]; refine congrArg (P * ·) (by simp only [add_mul, mul_add, one_mul, mul_one]; abel)
  rw [hfacL, hfacR]; refine congrArg (((1 : ℂ) / 4) • ·) (by simp only [mul_add, hP_s])

lemma vertProj2G_sq (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) :
    vertProj2G c v i * vertProj2G c v i = vertProj2G c v i := by
  let S : Op2G Lx Ly Lz := ((1 : ℂ) / 2) • (1 + vertShift2G c v i)
  have hS2 : S * S = S := by
    dsimp only [S]; rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + vertShift2G c v i) * (1 + vertShift2G c v i) = (2 : ℂ) • (1 + vertShift2G c v i) := by
      simp only [add_mul, mul_add, one_mul, mul_one, vertShift2G, permOp_sq (vertShiftMap_inv c v i), two_smul]
      abel
    rw [hmul, smul_smul]; norm_num
  have hS_se : S * starEdgeProj v = starEdgeProj v * S := by
    dsimp only [S]; rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, vertShift2G_comm_starEdge]
  have hS_lp : S * locPlaqProj v = locPlaqProj v * S := by
    dsimp only [S]; rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, vertShift2G_comm_locPlaq]
  have hlp_se : locPlaqProj v * starEdgeProj v = starEdgeProj v * locPlaqProj v :=
    (starEdgeProj_comm_diagProj v fun e => edgeProj2G_comm_locPlaq e v).symm
  have hse2 : starEdgeProj v * starEdgeProj v = starEdgeProj v := sq_noncommProd2G _ _ _ fun e _ => edgeProj2G_sq e
  have hlp2 : locPlaqProj v * locPlaqProj v = locPlaqProj v := diagProj_sq _
  have hS_ls : S * (locPlaqProj v * starEdgeProj v) = (locPlaqProj v * starEdgeProj v) * S := by
    rw [← mul_assoc, hS_lp, mul_assoc, hS_se, ← mul_assoc]
  have hv : vertProj2G c v i = locPlaqProj v * starEdgeProj v * S := rfl
  rw [hv]
  calc locPlaqProj v * starEdgeProj v * S * (locPlaqProj v * starEdgeProj v * S)
      = (locPlaqProj v * starEdgeProj v * (locPlaqProj v * starEdgeProj v)) * (S * S) := by
        rw [mul_assoc (locPlaqProj v * starEdgeProj v) S, ← mul_assoc S (locPlaqProj v * starEdgeProj v), hS_ls]
        simp only [mul_assoc]
    _ = (locPlaqProj v * locPlaqProj v) * (starEdgeProj v * starEdgeProj v) * (S * S) := by
        rw [mul_assoc (locPlaqProj v) (starEdgeProj v), ← mul_assoc (starEdgeProj v) (locPlaqProj v), ← hlp_se]
        simp only [mul_assoc]
    _ = locPlaqProj v * starEdgeProj v * S := by rw [hlp2, hse2, hS2]

lemma vertProj2G_herm [NeZero Lx] [NeZero Ly] [NeZero Lz] (c : ZMod 2) (v : V Lx Ly Lz) (i : Fin 3) (ψ φ : Hilb2G Lx Ly Lz) :
    innerProd2G (vertProj2G c v i ψ) φ = innerProd2G ψ (vertProj2G c v i φ) := by
  let S : Op2G Lx Ly Lz := ((1 : ℂ) / 2) • (1 + vertShift2G c v i)
  have hSh : ∀ u w, innerProd2G (S u) w = innerProd2G u (S w) := fun u w => by
    simp only [S, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
      innerProd2G_smul_left, innerProd2G_smul_right, innerProd2G_add_left, innerProd2G_add_right]
    have hhalf : star ((1 : ℂ) / 2) = (1 : ℂ) / 2 := by simp
    rw [hhalf, vertShift2G, permOp_herm (vertShiftMap_inv c v i)]
  have hseh : ∀ u w, innerProd2G (starEdgeProj v u) w = innerProd2G u (starEdgeProj v w) :=
    herm_noncommProd2G _ _ _ fun e _ => edgeProj2G_herm e
  have hlph : ∀ u w, innerProd2G (locPlaqProj v u) w = innerProd2G u (locPlaqProj v w) :=
    diagProj_herm _
  have hS_se : S * starEdgeProj v = starEdgeProj v * S := by
    dsimp only [S]; rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, vertShift2G_comm_starEdge]
  have hS_lp : S * locPlaqProj v = locPlaqProj v * S := by
    dsimp only [S]; rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, vertShift2G_comm_locPlaq]
  have hlp_se : locPlaqProj v * starEdgeProj v = starEdgeProj v * locPlaqProj v :=
    (starEdgeProj_comm_diagProj v fun e => edgeProj2G_comm_locPlaq e v).symm
  have hv : vertProj2G c v i = locPlaqProj v * starEdgeProj v * S := rfl
  have hrev : S * starEdgeProj v * locPlaqProj v = locPlaqProj v * starEdgeProj v * S := by
    rw [hS_se, mul_assoc, hS_lp, ← mul_assoc, ← hlp_se]
  rw [hv, Module.End.mul_apply, Module.End.mul_apply, hlph, hseh, hSh]
  rw [← Module.End.mul_apply (starEdgeProj v), ← Module.End.mul_apply S, ← mul_assoc, hrev]

/-- Unified index type for all strictly local projector terms of `H_2G c`. -/
abbrev TermIdx (Lx Ly Lz : ℕ) := P Lx Ly Lz ⊕ Q Lx Ly Lz ⊕ E Lx Ly Lz ⊕ (V Lx Ly Lz × Fin 3)

noncomputable def termProj (c : ZMod 2) : TermIdx Lx Ly Lz → Op2G Lx Ly Lz
  | .inl p => plaqProj2G p
  | .inr (.inl q) => cubeProj2G c q
  | .inr (.inr (.inl e)) => edgeProj2G e
  | .inr (.inr (.inr (v, i))) => vertProj2G c v i

theorem termProj_sq (c : ZMod 2) : ∀ α : TermIdx Lx Ly Lz, termProj c α * termProj c α = termProj c α
  | .inl _ => diagProj_sq _
  | .inr (.inl _) => diagProj_sq _
  | .inr (.inr (.inl e)) => edgeProj2G_sq e
  | .inr (.inr (.inr (v, i))) => vertProj2G_sq c v i

theorem termProj_herm [NeZero Lx] [NeZero Ly] [NeZero Lz] (c : ZMod 2) :
    ∀ (α : TermIdx Lx Ly Lz) (ψ φ : Hilb2G Lx Ly Lz), innerProd2G (termProj c α ψ) φ = innerProd2G ψ (termProj c α φ)
  | .inl _, ψ, φ => diagProj_herm _ ψ φ
  | .inr (.inl _), ψ, φ => diagProj_herm _ ψ φ
  | .inr (.inr (.inl e)), ψ, φ => edgeProj2G_herm e ψ φ
  | .inr (.inr (.inr (v, i))), ψ, φ => vertProj2G_herm c v i ψ φ

/-- **Full Pairwise Commutativity of All 2-Group Hamiltonian Projectors.** -/
theorem termProj_comm (c : ZMod 2) (α β : TermIdx Lx Ly Lz) :
    termProj c α * termProj c β = termProj c β * termProj c α := by
  have hv_p : ∀ (v : V Lx Ly Lz) (i : Fin 3) (p : P Lx Ly Lz),
      vertProj2G c v i * plaqProj2G p = plaqProj2G p * vertProj2G c v i := fun v i p => by
    unfold vertProj2G; rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_add, mul_one, add_mul, mul_add]
    have hse : starEdgeProj v * plaqProj2G p = plaqProj2G p * starEdgeProj v :=
      starEdgeProj_comm_diagProj v fun e => edgeProj2G_comm_plaq e p
    have hlp : locPlaqProj v * plaqProj2G p = plaqProj2G p * locPlaqProj v := diagProj_comm _ _
    refine congrArg (((1 : ℂ) / 2) • ·) (congrArg₂ (· + ·) ?_ ?_)
    · rw [mul_assoc, hse, ← mul_assoc, hlp, mul_assoc]
    · rw [mul_assoc, vertShift2G_comm_plaq, ← mul_assoc, mul_assoc (locPlaqProj v), hse, ← mul_assoc, hlp, mul_assoc, mul_assoc, ← mul_assoc (locPlaqProj v)]
  have hv_e : ∀ (v : V Lx Ly Lz) (i : Fin 3) (e : E Lx Ly Lz),
      vertProj2G c v i * edgeProj2G e = edgeProj2G e * vertProj2G c v i := fun v i e => by
    unfold vertProj2G; rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_add, mul_one, add_mul, mul_add]
    have hse : starEdgeProj v * edgeProj2G e = edgeProj2G e * starEdgeProj v :=
      (comm_noncommProd2G _ _ _ _ fun e' _ => edgeProj2G_comm e e').symm
    have hlp := (edgeProj2G_comm_locPlaq e v).symm
    refine congrArg (((1 : ℂ) / 2) • ·) (congrArg₂ (· + ·) ?_ ?_)
    · rw [mul_assoc, hse, ← mul_assoc, hlp, mul_assoc]
    · rw [mul_assoc, vertShift2G_comm_edgeProj, ← mul_assoc, mul_assoc (locPlaqProj v), hse, ← mul_assoc, hlp, mul_assoc, mul_assoc, ← mul_assoc (locPlaqProj v)]
  rcases α with p₁ | q₁ | e₁ | ⟨v₁, i₁⟩ <;> rcases β with p₂ | q₂ | e₂ | ⟨v₂, i₂⟩
  · exact diagProj_comm _ _
  · exact diagProj_comm _ _
  · exact (edgeProj2G_comm_plaq e₂ p₁).symm
  · exact (hv_p v₂ i₂ p₁).symm
  · exact diagProj_comm _ _
  · exact diagProj_comm _ _
  · exact (edgeProj2G_comm_cube e₂ c q₁).symm
  · exact (vertProj2G_comm_cube c v₂ i₂ q₁).symm
  · exact edgeProj2G_comm_plaq e₁ p₂
  · exact edgeProj2G_comm_cube e₁ c q₂
  · exact edgeProj2G_comm e₁ e₂
  · exact (hv_e v₂ i₂ e₁).symm
  · exact hv_p v₁ i₁ p₂
  · exact vertProj2G_comm_cube c v₁ i₁ q₂
  · exact hv_e v₁ i₁ e₂
  · exact vertProj2G_comm c v₁ v₂ i₁ i₂

/-- The strictly local 3+1D 2-group commuting-projector Hamiltonian
`H_2G c = ∑_p (1 - B_p) + ∑_q (1 - B_q^c) + ∑_e (1 - A_e) + ∑_{v, i} (1 - A_{v, i}^c)`. -/
noncomputable def H_2G (c : ZMod 2) (Lx Ly Lz : ℕ) [NeZero Lx] [NeZero Ly] [NeZero Lz] :
    Op2G Lx Ly Lz := ∑ α : TermIdx Lx Ly Lz, (1 - termProj c α)

/-- Ground-state subspace `ker(H_2G c) = {ψ | ∀ α, termProj c α ψ = ψ}`. -/
def groundSpace2G (c : ZMod 2) (Lx Ly Lz : ℕ) :
    Submodule ℂ (Hilb2G Lx Ly Lz) where
  carrier := {ψ | ∀ α : TermIdx Lx Ly Lz, termProj c α ψ = ψ}
  add_mem' hψ hφ α := by rw [map_add, hψ α, hφ α]
  zero_mem' _ := map_zero _
  smul_mem' _ _ hψ α := by rw [map_smul, hψ α]

end LocalOperators

end EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D
