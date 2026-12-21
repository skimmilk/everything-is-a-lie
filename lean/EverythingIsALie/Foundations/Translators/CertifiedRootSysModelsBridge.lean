/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.CertifiedTrilinearSingletRefinement
import EverythingIsALie.Lie.Anomalies.UniversalSUNCubicAnomalyBridge
import EverythingIsALie.Lie.Algebras.Sp2kComplexRootSystem
import EverythingIsALie.Lie.Algebras.SOOddComplexRootSystem
import EverythingIsALie.Lie.Algebras.SOEvenComplexRootSystem

/-!
# Universal `RootSysModel` / `CertifiedPosRoots` Constructors and Classical Algebra Bridges

Provides two universal decidable constructors for binding any split semisimple
`[LieAlgebra.IsKilling K L]` Lie algebra to the certified Racah–Speiser / trilinear singlet
refinement engine (`certifiedTrilinearSingletMult_eq_true_mult`), and instantiates all seven
remaining classical algebras (`SU(3)`, `SU(4)`, `SU(5)`, `Sp(2)`, `SO(7)`, `SO(8)`, `SO(10)`):

1. **Universal Constructors (`rootSysModel_of_cartan`, `certifiedPosRoots_of_check`)**:
   - Derives `RootSysModel.symm_killing` automatically for any connected valid Cartan datum via
     Killing-form symmetry along BFS reachability from node `0`.
   - Derives `CertifiedPosRoots M posRoots` automatically from a decidable check on `posRoots`
     using `reflectSimple_refines` and Mathlib's `RootPairing.Base.IsPos.induction_on_reflect`.
2. **Classical Bridges (`SU(3)`, `SU(4)`, `SU(5)`, `Sp(2)`, `SO(7)`, `SO(8)`, `SO(10)`)**:
   explicit `RootSysModel` and `CertifiedPosRoots` on `SpecialLinear.sl (Fin N) ℂ` (`N = 3, 4, 5`),
   `Symplectic.sp (Fin 2) ℂ`, `SOOddC 3`, `SOEvenC 4`, and `SOEvenC 5`.
3. **Concrete `SimpleHighestWeight` Trilinear Singlet Multiplicity Theorems**:
   instantiates `certifiedTrilinearSingletMult_eq_true_mult` on actual Mathlib modules across all
   seven classical algebras.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

/-! ### 1. Universal Decidable Constructors for `RootSysModel` and `CertifiedPosRoots` -/

section DecidableChecks

/-- One BFS expansion step along nonzero entries of `R.cartan`. -/
def bfsCartanStep (R : RootSys) (vis : List Nat) : List Nat :=
  (List.range R.rank).filter fun j =>
    vis.contains j || vis.any fun i => getInt (getRow R.cartan i) j != 0

/-- Iterated BFS reachability from `vis` in `R.cartan`. -/
def bfsCartanReach (R : RootSys) : Nat → List Nat → List Nat
  | 0, vis => vis
  | n + 1, vis => bfsCartanReach R n (bfsCartanStep R vis)

/-- Decidable check that `R` is a valid, nonempty, connected crystallographic Cartan datum
with nonpositive off-diagonal entries. -/
def isConnectedCartan (R : RootSys) : Bool :=
  R.isValid && decide (0 < R.rank) &&
  ((List.range R.rank).all fun i =>
    (List.range R.rank).all fun j => (i == j) || decide (getInt (getRow R.cartan i) j ≤ 0)) &&
  ((List.range R.rank).all fun j => (bfsCartanReach R R.rank [0]).contains j)

/-- Boolean duplicate-freedom test for lists with `BEq`. -/
def listNodup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodup xs

/-- Linear combination `∑_i coords_i * cartan[i][j]` computing the `j`-th Dynkin coordinate. -/
def coordsCartanSum (R : RootSys) (coords : List Nat) (j : Nat) : Int :=
  (List.range R.rank).foldl (fun acc i =>
    acc + (coords.getD i 0 : Int) * getInt (getRow R.cartan i) j) 0

/-- Decidable check certifying that `posRoots` is a complete, duplicate-free, reflection-closed,
height-reachable positive root list for `R`. Short-circuits zero pairings (`s_j(α) = α`) and
simple-root self-reflections (`s_j(α_j) = -α_j`) to keep kernel checking fast. -/
def checkPosRootsCert (R : RootSys) (posRoots : List PosRoot) : Bool :=
  listNodup (posRoots.map (·.dynkin)) &&
  (posRoots.all fun α =>
    (α.coords.length == R.rank) &&
    (α.dynkin.length == R.rank) &&
    (α.scaled.length == R.rank) &&
    decide (0 < α.coords.sum) &&
    ((List.range R.rank).all fun i =>
      getInt α.scaled i == (α.coords.getD i 0 : Int) * getInt R.symm i) &&
    (α.normSq == dotInt α.dynkin α.scaled) &&
    ((List.range R.rank).all fun j => getInt α.dynkin j == coordsCartanSum R α.coords j) &&
    (((List.range R.rank).any fun i => α.dynkin == getRow R.cartan i) ||
     ((List.range R.rank).any fun j =>
       decide (0 < getInt α.dynkin j) &&
       let y := reflectSimple R.cartan j α.dynkin
       posRoots.any fun β => decide (β.coords.sum < α.coords.sum) && (β.dynkin == y))) &&
    ((List.range R.rank).all fun j =>
      (getInt α.dynkin j == 0) ||
      let y := reflectSimple R.cartan j α.dynkin
      (α.dynkin == vecNeg y) ||
      posRoots.any fun β => (β.dynkin == y) || (β.dynkin == vecNeg y))) &&
  ((List.range R.rank).all fun i =>
    posRoots.any fun α => α.dynkin == getRow R.cartan i)

private lemma listNodup_spec {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, listNodup xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, listNodup_spec h.2⟩

private lemma foldl_add_range (f : Nat → Int) : ∀ (n : Nat) (init : Int),
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i.1
  | 0, init => by simp
  | n + 1, init => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_add_range f n init, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring

private lemma coordsCartanSum_eq_sum (R : RootSys) (coords : List Nat) (j : Nat) :
    coordsCartanSum R coords j =
      ∑ i : Fin R.rank, (coords.getD i.1 0 : Int) * getInt (getRow R.cartan i.1) j := by
  simpa [coordsCartanSum] using
    foldl_add_range (fun i => (coords.getD i 0 : Int) * getInt (getRow R.cartan i) j) R.rank 0

end DecidableChecks

section UniversalConstructors
noncomputable section

open scoped BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.FreudenthalMultiplicity

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

private lemma bfsCartanReach_prop {R : RootSys} {P : Fin R.rank → Prop}
    (hstep : ∀ i j : Fin R.rank, P i → getInt (getRow R.cartan i.1) j.1 ≠ 0 → P j) :
    ∀ (n : Nat) (vis : List Nat),
      (∀ x ∈ vis, ∃ hx : x < R.rank, P ⟨x, hx⟩) →
      ∀ x ∈ bfsCartanReach R n vis, ∃ hx : x < R.rank, P ⟨x, hx⟩
  | 0, _, hvis, x, hx => hvis x hx
  | n + 1, vis, hvis, x, hx =>
    bfsCartanReach_prop hstep n (bfsCartanStep R vis) (fun j hj => by
      simp only [bfsCartanStep, List.mem_filter, List.mem_range, Bool.or_eq_true,
        List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, bne_iff_ne] at hj
      rcases hj.2 with hmem | ⟨i, hi, hne⟩
      · exact hvis j hmem
      · obtain ⟨hi_lt, hPi⟩ := hvis i hi
        exact ⟨hj.1, hstep ⟨i, hi_lt⟩ ⟨j, hj.1⟩ hPi hne⟩) x hx

/-- Universal `RootSysModel` constructor: given a base `b`, a simple-root listing `f`, support
characterization `hsupp`, a decidable check `isConnectedCartan R = true`, and Cartan matrix
entries `hcartan`, derives injectivity of `f`, `idxEquiv`, and `symm_killing` automatically. -/
def rootSysModel_of_cartan {R : RootSys} (b : (rootSystem H).Base)
    (f : Fin R.rank → H.root)
    (hsupp : ∀ r : H.root, r ∈ b.support ↔ ∃ i : Fin R.rank, f i = r)
    (hvalid : isConnectedCartan R = true)
    (hcartan : ∀ i j : Fin R.rank,
      (getInt (getRow R.cartan i.1) j.1 : K) =
        (rootSystem H).coroot' (f j) ((rootSystem H).root (f i))) :
    RootSysModel b R := by
  have hv_all := hvalid
  simp only [isConnectedCartan, RootSys.isValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, List.contains_eq_mem] at hv_all
  obtain ⟨⟨⟨⟨⟨hclen, hslen⟩, hrows⟩, hrpos⟩, hoff⟩, hconn⟩ := hv_all
  have hrow_len : ∀ i : Fin R.rank, (getRow R.cartan i.1).length = R.rank := fun i => (hrows i.1 i.2).1.1.1
  have hsymm_pos : ∀ i : Fin R.rank, 0 < getInt R.symm i.1 := fun i => (hrows i.1 i.2).1.1.2
  have hdiag : ∀ i : Fin R.rank, getInt (getRow R.cartan i.1) i.1 = 2 := fun i => (hrows i.1 i.2).1.2
  have hsymm_eq : ∀ i j : Fin R.rank, getInt (getRow R.cartan i.1) j.1 * getInt R.symm j.1 =
      getInt (getRow R.cartan j.1) i.1 * getInt R.symm i.1 := fun i j => (hrows i.1 i.2).2 j.1 j.2
  have hfinj : Function.Injective f := fun i j hij => by
    by_contra hne
    have hle := (hoff i.1 i.2 j.1 j.2).resolve_left (fun h => hne (Fin.ext h))
    have h2 : (getInt (getRow R.cartan i.1) j.1 : K) = (2 : K) := by
      rw [hcartan i j, ← hij, ← hcartan i i, hdiag i]; norm_num
    have h2z : getInt (getRow R.cartan i.1) j.1 = 2 := Int.cast_injective (α := K) (by simpa using h2)
    omega
  let idxEquiv : Fin R.rank ≃ b.support :=
    Equiv.ofBijective (fun i => ⟨f i, (hsupp (f i)).mpr ⟨i, rfl⟩⟩)
      ⟨fun _ _ h => hfinj (congrArg Subtype.val h), fun ⟨r, hr⟩ => by obtain ⟨i, rfl⟩ := (hsupp r).mp hr; exact ⟨i, rfl⟩⟩
  let i0 : Fin R.rank := ⟨0, hrpos⟩; let B := killingDualForm H
  let c₀ : K := B ((rootSystem H).root (f i0)) ((rootSystem H).root (f i0)) / (getInt R.symm 0 : K)
  have hd0_ne : (getInt R.symm 0 : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (hsymm_pos i0))
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero (IsKilling.root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root (f i0))) hd0_ne
  have hstep : ∀ i j : Fin R.rank,
      (getInt R.symm i.1 : K) * c₀ = B ((rootSystem H).root (f i)) ((rootSystem H).root (f i)) →
      getInt (getRow R.cartan i.1) j.1 ≠ 0 →
      (getInt R.symm j.1 : K) * c₀ = B ((rootSystem H).root (f j)) ((rootSystem H).root (f j)) := fun i j hPi hne => by
    have h1 := invariantForm_two_mul_root_apply (killingInvariantForm H) (f j) ((rootSystem H).root (f i))
    have h2 := invariantForm_two_mul_root_apply (killingInvariantForm H) (f i) ((rootSystem H).root (f j))
    change 2 * B ((rootSystem H).root (f j)) ((rootSystem H).root (f i)) =
      (rootSystem H).coroot' (f j) ((rootSystem H).root (f i)) * B ((rootSystem H).root (f j)) ((rootSystem H).root (f j)) at h1
    change 2 * B ((rootSystem H).root (f i)) ((rootSystem H).root (f j)) =
      (rootSystem H).coroot' (f i) ((rootSystem H).root (f j)) * B ((rootSystem H).root (f i)) ((rootSystem H).root (f i)) at h2
    have hsym : (getInt (getRow R.cartan i.1) j.1 : K) * B ((rootSystem H).root (f j)) ((rootSystem H).root (f j)) =
        (getInt (getRow R.cartan j.1) i.1 : K) * B ((rootSystem H).root (f i)) ((rootSystem H).root (f i)) := by
      rw [hcartan i j, hcartan j i, ← h1, ← h2, killingDualForm_symm]
    have hsK : (getInt (getRow R.cartan i.1) j.1 : K) * (getInt R.symm j.1 : K) =
        (getInt (getRow R.cartan j.1) i.1 : K) * (getInt R.symm i.1 : K) := by exact_mod_cast hsymm_eq i j
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hne) (by rw [← mul_assoc, hsK, mul_assoc, hPi, ← hsym])
  have hall : ∀ i : Fin R.rank,
      (getInt R.symm i.1 : K) * c₀ = B ((rootSystem H).root (f i)) ((rootSystem H).root (f i)) := fun i =>
    (bfsCartanReach_prop hstep R.rank [0] (fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact ⟨hrpos, mul_div_cancel₀ _ hd0_ne⟩) i.1 (hconn i.1 i.2)).2
  exact ⟨idxEquiv, hclen, hrow_len, hslen, hcartan, hsymm_pos, ⟨c₀, hc₀_ne, hall⟩⟩

/-- Universal `CertifiedPosRoots` constructor: certifies `posRoots` against ANY `RootSysModel b R`
purely from the decidable check `checkPosRootsCert R posRoots = true`. -/
def certifiedPosRoots_of_check {R : RootSys} {b : (rootSystem H).Base}
    (M : RootSysModel b R) (posRoots : List PosRoot)
    (hcheck : checkPosRootsCert R posRoots = true) :
    CertifiedPosRoots M posRoots := by
  classical
  letI := (rootSystem H).indexNeg
  have hc := hcheck
  simp only [checkPosRootsCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨hnd_map, hall⟩, hsimples⟩ := hc
  have hnd_dynkin : (posRoots.map (·.dynkin)).Nodup := listNodup_spec hnd_map
  have hnd : posRoots.Nodup := hnd_dynkin.of_map
  have hcoords_len : ∀ α ∈ posRoots, α.coords.length = R.rank := fun α hα => (hall α hα).1.1.1.1.1.1.1.1
  have hdynkin_len : ∀ α ∈ posRoots, α.dynkin.length = R.rank := fun α hα => (hall α hα).1.1.1.1.1.1.1.2
  have hscaled_len : ∀ α ∈ posRoots, α.scaled.length = R.rank := fun α hα => (hall α hα).1.1.1.1.1.1.2
  have hsum_pos : ∀ α ∈ posRoots, 0 < α.coords.sum := fun α hα => (hall α hα).1.1.1.1.1.2
  have hscaled : ∀ α ∈ posRoots, ∀ i : Fin R.rank,
      getInt α.scaled i.1 = (α.coords.getD i.1 0 : Int) * getInt R.symm i.1 := fun α hα i =>
    (hall α hα).1.1.1.1.2 i.1 i.2
  have hnormSq : ∀ α ∈ posRoots, α.normSq = dotInt α.dynkin α.scaled := fun α hα =>
    (hall α hα).1.1.1.2
  have hdynkin_coords : ∀ α ∈ posRoots, ∀ j : Fin R.rank,
      getInt α.dynkin j.1 = ∑ i : Fin R.rank, (α.coords.getD i.1 0 : Int) * getInt (getRow R.cartan i.1) j.1 :=
    fun α hα j => ((hall α hα).1.1.2 j.1 j.2).trans (coordsCartanSum_eq_sum R α.coords j.1)
  have hreach : ∀ α ∈ posRoots,
      (∃ i : Fin R.rank, α.dynkin = getRow R.cartan i.1) ∨
      (∃ j : Fin R.rank, ∃ β ∈ posRoots, β.coords.sum < α.coords.sum ∧
        β.dynkin = reflectSimple R.cartan j.1 α.dynkin) := fun α hα => by
    rcases (hall α hα).1.2 with ⟨i, hi, heq⟩ | ⟨j, hj, _, β, hβ, hlt, heq⟩
    · exact Or.inl ⟨⟨i, hi⟩, heq⟩
    · exact Or.inr ⟨⟨j, hj⟩, β, hβ, hlt, heq⟩
  have hrefl_closed : ∀ α ∈ posRoots, ∀ j : Fin R.rank,
      ∃ β ∈ posRoots,
        β.dynkin = reflectSimple R.cartan j.1 α.dynkin ∨
        β.dynkin = vecNeg (reflectSimple R.cartan j.1 α.dynkin) := fun α hα j => by
    rcases (hall α hα).2 j.1 j.2 with h0 | hnegSelf | ⟨β, hβ, hβeq⟩
    · refine ⟨α, hα, Or.inl ?_⟩
      refine list_eq_of_getInt_eq (hdynkin_len α hα)
        (by simp [reflectSimple, vecSubScaled, hdynkin_len α hα, M.row_len j]) fun l => ?_
      rw [reflectSimple, getInt_vecSubScaled (by rw [hdynkin_len α hα]; exact l.2)
        (by rw [M.row_len j]; exact l.2), h0]; simp
    · exact ⟨α, hα, Or.inr hnegSelf⟩
    · exact ⟨β, hβ, hβeq⟩
  have hwt_coords : ∀ α ∈ posRoots,
      wtOfDynkin M α.dynkin =
        ∑ i : Fin R.rank, (α.coords.getD i.1 0 : K) • (rootSystem H).root (M.idxEquiv i).1 :=
    fun α hα => dual_ext_coroot' M fun j => by
      rw [wtOfDynkin_coroot', map_sum, hdynkin_coords α hα j, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, ← M.cartan_eq i j]; push_cast; rfl
  have hex_root : ∀ n : Nat, ∀ α ∈ posRoots, α.coords.sum = n →
      ∃ r : H.root, (rootSystem H).root r = wtOfDynkin M α.dynkin := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro α hα hsum
      rcases hreach α hα with ⟨i, heq⟩ | ⟨j, β, hβ, hlt, heq⟩
      · exact ⟨(M.idxEquiv i).1, by rw [heq, wtOfDynkin_row M i]⟩
      · obtain ⟨r, hr⟩ := ih β.coords.sum (hsum ▸ hlt) β hβ rfl
        refine ⟨(rootSystem H).reflectionPerm (M.idxEquiv j).1 r, ?_⟩
        rw [RootPairing.root_reflectionPerm, hr, heq,
          reflectSimple_refines M j.2 (hdynkin_len α hα)]
        change (rootSystem H).reflection (M.idxEquiv j).1
          ((rootSystem H).reflection (M.idxEquiv j).1 (wtOfDynkin M α.dynkin)) = _
        exact Module.involutive_reflection _ _
  have hisPos_of_eq : ∀ {α : PosRoot} (hα : α ∈ posRoots) {r : H.root},
      (rootSystem H).root r = wtOfDynkin M α.dynkin → b.IsPos r := fun {α} hα {r} hr => by
    rw [RootPairing.Base.isPos_iff]
    let g : H.root → ℤ := fun γ =>
      if hγ : γ ∈ b.support then (α.coords.getD (M.idxEquiv.symm ⟨γ, hγ⟩).1 0 : ℤ) else 0
    have hsum_r : (rootSystem H).root r = ∑ γ ∈ b.support, g γ • (rootSystem H).root γ := by
      rw [hr, hwt_coords α hα]; symm
      rw [← Finset.sum_coe_sort b.support (fun γ : H.root => g γ • (rootSystem H).root γ)]
      refine Fintype.sum_equiv M.idxEquiv.symm _ _ fun γ => ?_
      have hη : (⟨γ.1, γ.2⟩ : b.support) = γ := rfl
      simp only [g, γ.2, ↓reduceDIte, hη, Equiv.apply_symm_apply]
      rw [← Int.cast_smul_eq_zsmul K, Int.cast_natCast]
    rw [b.height_eq_sum hsum_r]
    have hsum_g : ∑ γ ∈ b.support, g γ = (α.coords.sum : ℤ) := by
      rw [← Finset.sum_coe_sort b.support g, ← sum_getD_eq_list_sum (hcoords_len α hα), Nat.cast_sum]
      refine Fintype.sum_equiv M.idxEquiv.symm _ _ fun γ => by simp [g, γ.2]
    rw [hsum_g]; exact Int.natCast_pos.mpr (hsum_pos α hα)
  have hex_posRoot : ∀ α ∈ posRoots,
      ∃ r : {r // r ∈ WeylDimension.posRoots b}, (rootSystem H).root r.1 = wtOfDynkin M α.dynkin :=
    fun α hα => by
      obtain ⟨r, hr⟩ := hex_root α.coords.sum α hα rfl
      exact ⟨⟨r, mem_posRoots.mpr (hisPos_of_eq hα hr)⟩, hr⟩
  have hsurj_pm : ∀ r : H.root, b.IsPos r →
      ∃ α ∈ posRoots, (rootSystem H).root r = wtOfDynkin M α.dynkin ∨
        (rootSystem H).root r = -wtOfDynkin M α.dynkin := fun r hr => by
    refine hr.induction_on_reflect (p := fun r => ∃ α ∈ posRoots,
      (rootSystem H).root r = wtOfDynkin M α.dynkin ∨
      (rootSystem H).root r = -wtOfDynkin M α.dynkin) ?_ ?_
    · intro s hs
      let k := M.idxEquiv.symm ⟨s, hs⟩
      obtain ⟨α, hα, heq⟩ := hsimples k.1 k.2
      refine ⟨α, hα, Or.inl ?_⟩
      rw [heq, wtOfDynkin_row M k]; simp [k]
    · intro u s ⟨α, hα, hu⟩ hs
      let j := M.idxEquiv.symm ⟨s, hs⟩
      have hsj : (M.idxEquiv j).1 = s := by simp [j]
      have hylen : (reflectSimple R.cartan j.1 α.dynkin).length = R.rank := by
        simp [reflectSimple, vecSubScaled, hdynkin_len α hα, M.row_len j]
      have href_wt : (rootSystem H).reflection s (wtOfDynkin M α.dynkin) =
          wtOfDynkin M (reflectSimple R.cartan j.1 α.dynkin) := by
        rw [← hsj]; exact (reflectSimple_refines M j.2 (hdynkin_len α hα)).symm
      obtain ⟨β, hβ, hβeq⟩ := hrefl_closed α hα j
      refine ⟨β, hβ, ?_⟩
      rw [RootPairing.root_reflectionPerm]
      rcases hu with hu | hu <;> rcases hβeq with hβeq | hβeq
      · left; rw [hu, href_wt, ← hβeq]
      · right; rw [hu, href_wt, hβeq, wtOfDynkin_neg M hylen, neg_neg]
      · right; rw [hu, map_neg, href_wt, ← hβeq]
      · left; rw [hu, map_neg, href_wt, hβeq, wtOfDynkin_neg M hylen]
  let toFun : {α // α ∈ posRoots} → {r // r ∈ WeylDimension.posRoots b} :=
    fun α => (hex_posRoot α.1 α.2).choose
  have htoFun : ∀ α : {α // α ∈ posRoots},
      (rootSystem H).root (toFun α).1 = wtOfDynkin M α.1.dynkin :=
    fun α => (hex_posRoot α.1 α.2).choose_spec
  have hdynkin_inj : ∀ {α β : PosRoot}, α ∈ posRoots → β ∈ posRoots → α.dynkin = β.dynkin → α = β := by
    intro α β hα hβ hdeq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hβ
    have hij : i = j := by
      have hm := (List.nodup_iff_injective_getElem.mp hnd_dynkin)
        (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using hdeq)
      exact congrArg Fin.val hm
    subst hij; rfl
  have hinj : Function.Injective toFun := fun α β h => by
    apply Subtype.ext
    refine hdynkin_inj α.2 β.2 (wtOfDynkin_injective M (hdynkin_len α.1 α.2) (hdynkin_len β.1 β.2) ?_)
    rw [← htoFun α, ← htoFun β, h]
  have hsurj : Function.Surjective toFun := fun ⟨r, hr⟩ => by
    have hrpos : b.IsPos r := mem_posRoots.mp hr
    obtain ⟨α, hα, hpm⟩ := hsurj_pm r hrpos
    rcases hpm with heq | hneg
    · refine ⟨⟨α, hα⟩, Subtype.ext ((rootSystem H).root.injective ?_)⟩
      rw [htoFun, heq]
    · exfalso
      obtain ⟨⟨r', hr'⟩, hr'eq⟩ := hex_posRoot α hα
      have hr'_pos : b.IsPos r' := mem_posRoots.mp hr'
      have hr_eq : r = -r' := (rootSystem H).root.injective <| by
        change (rootSystem H).root r = (rootSystem H).root ((rootSystem H).reflectionPerm r' r')
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hneg, hr'eq]
      have h1 : 0 < b.height r := (b.isPos_iff).mp hrpos
      have h2 : 0 < b.height r' := (b.isPos_iff).mp hr'_pos
      rw [hr_eq, b.height_reflectionPerm_self] at h1; omega
  exact
    { nodup := hnd
      coords_len := hcoords_len
      dynkin_len := hdynkin_len
      scaled_len := hscaled_len
      scaled_getInt := hscaled
      normSq_eq := hnormSq
      rootEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
      root_eq := fun α => by
        change (rootSystem H).root (toFun α).1 = _
        rw [htoFun α, hwt_coords α.1 α.2]
      dynkin_eq := fun α => by
        change wtOfDynkin M α.1.dynkin = (rootSystem H).root (toFun α).1
        exact (htoFun α).symm }

/-- Shorthand proposition asserting that the true trivial-module multiplicity `c₃ 0` in the
irreducible decomposition of `(V_lam ⊗ V_mu) ⊗ V_nu` equals `m`. -/
def TrilinearSingletMultEq {b : (rootSystem H).Base} {R : RootSys}
    (M : RootSysModel b R) (lam mu nu : Wt)
    (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    (hmu_len : mu.length = R.rank) (hmu_dom : ∀ x ∈ mu, 0 ≤ x)
    (hnu_len : nu.length = R.rank) (hnu_dom : ∀ x ∈ nu, 0 ≤ x)
    (m : Int) : Prop :=
  open scoped TensorProduct in
  open EverythingIsALie.Lie.VermaModuleExistence EverythingIsALie.Lie.CartanWeylExistence
    EverythingIsALie.Lie.BrauerKlimykTensorFormula EverythingIsALie.Lie.WeylGroupWeightInvariance in
  ∀ c₃ : Dual K H →₀ ℕ,
    (∀ μ ∈ c₃.support, EverythingIsALie.Lie.WeylDimension.IsDominantIntegral b μ) →
    (letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
     letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hmu_len hmu_dom)
     letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hnu_len hnu_dom)
     formalChar H ((SimpleHighestWeight b (wtOfDynkin M lam) ⊗[K]
       SimpleHighestWeight b (wtOfDynkin M mu)) ⊗[K]
       SimpleHighestWeight b (wtOfDynkin M nu)) = irredCharSum b c₃) →
    (c₃ 0 : ℤ) = m

lemma trilinearSingletMultEq_of_cert {b : (rootSystem H).Base} {R : RootSys}
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam mu nu : Wt} {hlam_len : lam.length = R.rank} {hlam_dom : ∀ x ∈ lam, 0 ≤ x}
    {hmu_len : mu.length = R.rank} {hmu_dom : ∀ x ∈ mu, 0 ≤ x}
    {hnu_len : nu.length = R.rank} {hnu_dom : ∀ x ∈ nu, 0 ≤ x}
    {m : Int} (hcert : certifiedTrilinearSingletMult R posRoots lam mu nu = some m) :
    TrilinearSingletMultEq M lam mu nu hlam_len hlam_dom hmu_len hmu_dom hnu_len hnu_dom m :=
  fun _ hc₃ hdec =>
    (certifiedTrilinearSingletMult_eq_true_mult hpos hlam_len hlam_dom hmu_len hmu_dom
      hnu_len hnu_dom hc₃ hdec hcert).symm

end
end UniversalConstructors

/-! ### 2. Concrete Bridges for All Seven Classical Algebras -/

section ClassicalModels
noncomputable section

open scoped Matrix BigOperators
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge

private lemma slN_simple_pairing {N : ℕ} (hN : 2 ≤ N) (i j : Fin (N - 1)) :
    (IsKilling.rootSystem (slNCartanLie N)).coroot' (slNSimpleRoot N hN j)
      ((IsKilling.rootSystem (slNCartanLie N)).root (slNSimpleRoot N hN i)) =
      if i = j then (2 : ℂ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  change (slNRootFun N ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) (IsKilling.coroot (slNSimpleRoot N hN j).1) = _
  rw [slNSimpleRoot, slNRoot_coroot]
  change (slNHij N ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩).1.val ⟨i.1, by omega⟩ ⟨i.1, by omega⟩ -
    (slNHij N ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩).1.val ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ = _
  simp only [slNHij_val_diag, Fin.mk.injEq]
  by_cases hij : i = j
  · subst hij; simp; norm_num
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases h1 : i.1 + 1 = j.1
    · simp [hij, hne, h1, show i.1 ≠ j.1 + 1 by omega]
    · by_cases h2 : j.1 + 1 = i.1
      · simp [hij, hne, h1, h2]
      · simp [hij, hne, h1, h2, show i.1 ≠ j.1 + 1 by omega]

def sl3RootSysModel : RootSysModel (slNPosBase 3 (by decide)) rsSU3 :=
  rootSysModel_of_cartan (slNPosBase 3 (by decide)) (fun i : Fin rsSU3.rank => slNSimpleRoot 3 (by decide) i)
    (fun _ => by simp [slNPosBase, rsSU3, Fin.exists_fin_two]) (by decide) fun i j => by
      dsimp only [rsSU3] at i j; rw [slN_simple_pairing (N := 3) (by decide) i j]
      fin_cases i <;> fin_cases j <;> simp [rsSU3, getRow, getInt]
def sl4RootSysModel : RootSysModel (slNPosBase 4 (by decide)) rsSU4 :=
  rootSysModel_of_cartan (slNPosBase 4 (by decide)) (fun i : Fin rsSU4.rank => slNSimpleRoot 4 (by decide) i)
    (fun _ => by simp [slNPosBase]; rfl) (by decide) fun i j => by
      dsimp only [rsSU4] at i j; rw [slN_simple_pairing (N := 4) (by decide) i j]
      fin_cases i <;> fin_cases j <;> simp [rsSU4, getRow, getInt]
def sl5RootSysModel : RootSysModel (slNPosBase 5 (by decide)) rsSU5 :=
  rootSysModel_of_cartan (slNPosBase 5 (by decide)) (fun i : Fin rsSU5.rank => slNSimpleRoot 5 (by decide) i)
    (fun _ => by simp [slNPosBase]; rfl) (by decide) fun i j => by
      dsimp only [rsSU5] at i j; rw [slN_simple_pairing (N := 5) (by decide) i j]
      fin_cases i <;> fin_cases j <;> simp [rsSU5, getRow, getInt]

private lemma sp2k_simple_pairing {k : ℕ} (i j : Fin k) :
    (IsKilling.rootSystem (sp2kCartanLie k)).coroot' (sp2kSimpleRoot k j)
      ((IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kSimpleRoot k i)) =
      if h : j.1 + 1 < k then (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kSimpleRoot k i) (sp2kCartanH j) -
        (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kSimpleRoot k i) (sp2kCartanH ⟨j.1 + 1, h⟩)
      else (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kSimpleRoot k i) (sp2kCartanH j) := by
  change (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kSimpleRoot k i)
    ((IsKilling.rootSystem (sp2kCartanLie k)).coroot (sp2kSimpleRoot k j)) = _
  rw [sp2kSimpleRoot_coroot]; split_ifs <;> simp [map_sub]
def sp2RootSysModel : RootSysModel (sp2kPosBase 2 (by decide)) rsSp2 :=
  rootSysModel_of_cartan (sp2kPosBase 2 (by decide)) (fun i : Fin rsSp2.rank => sp2kSimpleRoot 2 i)
    (fun _ => by simp [sp2kPosBase, rsSp2, Fin.exists_fin_two]) (by decide) fun i j => by
      dsimp only [rsSp2] at i j; rw [sp2k_simple_pairing i j]; simp_rw [sp2kSimpleRoot_root_H]
      fin_cases i <;> fin_cases j <;> (simp [rsSp2, getRow, getInt]; try norm_num)

private lemma soOdd_simple_pairing {k : ℕ} (i j : Fin k) :
    (IsKilling.rootSystem (soOddCartanLie k)).coroot' (soOddSimpleRoot k j)
      ((IsKilling.rootSystem (soOddCartanLie k)).root (soOddSimpleRoot k i)) =
      if h : j.1 + 1 < k then (IsKilling.rootSystem (soOddCartanLie k)).root (soOddSimpleRoot k i) (soOddCartanH j) -
        (IsKilling.rootSystem (soOddCartanLie k)).root (soOddSimpleRoot k i) (soOddCartanH ⟨j.1 + 1, h⟩)
      else 2 * (IsKilling.rootSystem (soOddCartanLie k)).root (soOddSimpleRoot k i) (soOddCartanH j) := by
  change (IsKilling.rootSystem (soOddCartanLie k)).root (soOddSimpleRoot k i)
    ((IsKilling.rootSystem (soOddCartanLie k)).coroot (soOddSimpleRoot k j)) = _
  rw [soOddSimpleRoot_coroot]; split_ifs <;> simp [map_sub, map_smul]
def so7RootSysModel : RootSysModel (soOddPosBase 3 (by decide)) rsSO7 :=
  rootSysModel_of_cartan (soOddPosBase 3 (by decide)) (fun i : Fin rsSO7.rank => soOddSimpleRoot 3 i)
    (fun _ => by simp [soOddPosBase]; rfl) (by decide) fun i j => by
      dsimp only [rsSO7] at i j; rw [soOdd_simple_pairing i j]; simp_rw [soOddSimpleRoot_root_H]
      fin_cases i <;> fin_cases j <;> (simp [rsSO7, getRow, getInt]; try norm_num)

private lemma soEven_simple_root_H {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] (i j : Fin k) :
    (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i) (soEvenCartanH j) =
      if h : i.1 + 1 < k then (if j = i then (1 : ℂ) else 0) - (if j = ⟨i.1 + 1, h⟩ then 1 else 0)
      else (if j = ⟨k - 2, by omega⟩ then (1 : ℂ) else 0) + (if j = ⟨k - 1, by omega⟩ then 1 else 0) := by
  by_cases h : i.1 + 1 < k
  · simp only [soEvenSimpleRoot, dif_pos h]; change soEvenWtFun (Pi.single i 1 - Pi.single ⟨i.1 + 1, h⟩ 1) (soEvenCartanH j) = _
    simp [soEvenWtFun_H, Pi.single_apply]
  · simp only [soEvenSimpleRoot, dif_neg h]; change soEvenWtFun (Pi.single ⟨k - 2, by omega⟩ 1 + Pi.single ⟨k - 1, by omega⟩ 1) (soEvenCartanH j) = _
    simp [soEvenWtFun_H, Pi.single_apply]
private lemma soEven_simple_pairing {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] (i j : Fin k) :
    (IsKilling.rootSystem (soEvenCartanLie k)).coroot' (soEvenSimpleRoot k hk j)
      ((IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i)) =
      if h : j.1 + 1 < k then (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i) (soEvenCartanH j) -
        (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i) (soEvenCartanH ⟨j.1 + 1, h⟩)
      else (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i) (soEvenCartanH ⟨k - 2, by omega⟩) +
        (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i) (soEvenCartanH ⟨k - 1, by omega⟩) := by
  change (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i)
    ((IsKilling.rootSystem (soEvenCartanLie k)).coroot (soEvenSimpleRoot k hk j)) = _
  rw [soEvenSimpleRoot_coroot]; split_ifs <;> simp [map_sub, map_add]
def so8RootSysModel : RootSysModel (soEvenPosBase 4 (by decide)) rsSO8 :=
  rootSysModel_of_cartan (soEvenPosBase 4 (by decide)) (fun i : Fin rsSO8.rank => soEvenSimpleRoot 4 (by decide) i)
    (fun _ => by simp [soEvenPosBase]; rfl) (by decide) fun i j => by
      dsimp only [rsSO8] at i j; rw [soEven_simple_pairing (by decide) i j]; simp_rw [soEven_simple_root_H]
      fin_cases i <;> fin_cases j <;> (simp [rsSO8, getRow, getInt]; try norm_num)
def so10RootSysModel : RootSysModel (soEvenPosBase 5 (by decide)) rsSO10 :=
  rootSysModel_of_cartan (soEvenPosBase 5 (by decide)) (fun i : Fin rsSO10.rank => soEvenSimpleRoot 5 (by decide) i)
    (fun _ => by simp [soEvenPosBase]; rfl) (by decide) fun i j => by
      dsimp only [rsSO10] at i j; rw [soEven_simple_pairing (by decide) i j]; simp_rw [soEven_simple_root_H]
      fin_cases i <;> fin_cases j <;> (simp [rsSO10, getRow, getInt]; try norm_num)

def sl3CertifiedPosRoots : CertifiedPosRoots sl3RootSysModel (generatePosRoots rsSU3) :=
  certifiedPosRoots_of_check sl3RootSysModel (generatePosRoots rsSU3) (by decide)
def sl4CertifiedPosRoots : CertifiedPosRoots sl4RootSysModel (generatePosRoots rsSU4) :=
  certifiedPosRoots_of_check sl4RootSysModel (generatePosRoots rsSU4) (by decide)
def sl5CertifiedPosRoots : CertifiedPosRoots sl5RootSysModel (generatePosRoots rsSU5) :=
  certifiedPosRoots_of_check sl5RootSysModel (generatePosRoots rsSU5) (by decide)
def sp2CertifiedPosRoots : CertifiedPosRoots sp2RootSysModel (generatePosRoots rsSp2) :=
  certifiedPosRoots_of_check sp2RootSysModel (generatePosRoots rsSp2) (by decide)
def so7CertifiedPosRoots : CertifiedPosRoots so7RootSysModel (generatePosRoots rsSO7) :=
  certifiedPosRoots_of_check so7RootSysModel (generatePosRoots rsSO7) (by decide)
def so8CertifiedPosRoots : CertifiedPosRoots so8RootSysModel (generatePosRoots rsSO8) :=
  certifiedPosRoots_of_check so8RootSysModel (generatePosRoots rsSO8) (by decide)
def so10CertifiedPosRoots : CertifiedPosRoots so10RootSysModel (generatePosRoots rsSO10) :=
  certifiedPosRoots_of_check so10RootSysModel (generatePosRoots rsSO10) (by decide)

/-! ### 3. Concrete `SimpleHighestWeight` Trilinear Singlet Theorems (Classical Algebras) -/

/-- Concrete `sl₃(ℂ)` (`SU(3)`) `SimpleHighestWeight` trilinear singlet multiplicities:
`8⊗8⊗8 = 2`, `3⊗3⊗3 = 1`, `10⊗10⊗10 = 1`, `6⊗6̄⊗8 = 1`, and `8⊗8⊗3 = 0`. -/
theorem su3_trilinear_singlet_concrete :
    TrilinearSingletMultEq sl3RootSysModel [1, 1] [1, 1] [1, 1] rfl (by decide) rfl (by decide) rfl (by decide) 2 ∧
    TrilinearSingletMultEq sl3RootSysModel [1, 0] [1, 0] [1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq sl3RootSysModel [3, 0] [3, 0] [3, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq sl3RootSysModel [2, 0] [0, 2] [1, 1] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq sl3RootSysModel [1, 1] [1, 1] [1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 0 := by
  have h := certified_trilinear_singlet_ten_algebra_suite.2.1
  exact ⟨trilinearSingletMultEq_of_cert sl3CertifiedPosRoots h.1,
    trilinearSingletMultEq_of_cert sl3CertifiedPosRoots h.2.1,
    trilinearSingletMultEq_of_cert sl3CertifiedPosRoots h.2.2.1,
    trilinearSingletMultEq_of_cert sl3CertifiedPosRoots h.2.2.2.1,
    trilinearSingletMultEq_of_cert sl3CertifiedPosRoots h.2.2.2.2⟩

/-- Concrete `sl₄(ℂ)` (`SU(4)`) `SimpleHighestWeight` trilinear singlet multiplicities:
`4⊗4⊗6 = 1` and Pati–Salam `4⊗4̄⊗15 = 1`. -/
theorem su4_trilinear_singlet_concrete :
    TrilinearSingletMultEq sl4RootSysModel [1, 0, 0] [1, 0, 0] [0, 1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq sl4RootSysModel [1, 0, 0] [0, 0, 1] [1, 0, 1] rfl (by decide) rfl (by decide) rfl (by decide) 1 :=
  ⟨trilinearSingletMultEq_of_cert sl4CertifiedPosRoots certified_trilinear_singlet_ten_algebra_suite.2.2.1,
   trilinearSingletMultEq_of_cert sl4CertifiedPosRoots (by decide)⟩

/-- Concrete `sl₅(ℂ)` (`SU(5)`) `SimpleHighestWeight` GUT Yukawa trilinear singlet multiplicities:
`10⊗10⊗5 = 1`, `10⊗5̄⊗5̄ = 1`, and Georgi–Jarlskog `10⊗5̄⊗45̄ = 1`. -/
theorem su5_trilinear_singlet_concrete :
    TrilinearSingletMultEq sl5RootSysModel [0, 1, 0, 0] [0, 1, 0, 0] [1, 0, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq sl5RootSysModel [0, 1, 0, 0] [0, 0, 0, 1] [0, 0, 0, 1] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq sl5RootSysModel [0, 1, 0, 0] [0, 0, 0, 1] [1, 0, 1, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 := by
  have h := certified_trilinear_singlet_ten_algebra_suite.2.2.2.1
  exact ⟨trilinearSingletMultEq_of_cert sl5CertifiedPosRoots h.1,
    trilinearSingletMultEq_of_cert sl5CertifiedPosRoots h.2.1,
    trilinearSingletMultEq_of_cert sl5CertifiedPosRoots h.2.2⟩

/-- Concrete `sp(4, ℂ)` (`Sp(2)`) `SimpleHighestWeight` trilinear singlet multiplicity: `4⊗4⊗5 = 1`. -/
theorem sp2_trilinear_singlet_concrete :
    TrilinearSingletMultEq sp2RootSysModel [1, 0] [1, 0] [0, 1] rfl (by decide) rfl (by decide) rfl (by decide) 1 :=
  trilinearSingletMultEq_of_cert sp2CertifiedPosRoots
    certified_trilinear_singlet_ten_algebra_suite.2.2.2.2.1.1

/-- Concrete `so(7, ℂ)` (`SO(7)`) `SimpleHighestWeight` trilinear singlet multiplicity: `8⊗8⊗7 = 1`. -/
theorem so7_trilinear_singlet_concrete :
    TrilinearSingletMultEq so7RootSysModel [0, 0, 1] [0, 0, 1] [1, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 :=
  trilinearSingletMultEq_of_cert so7CertifiedPosRoots
    certified_trilinear_singlet_ten_algebra_suite.2.2.2.2.1.2.2.1

/-- Concrete `so(8, ℂ)` (`SO(8)`) `SimpleHighestWeight` triality singlet multiplicity: `8_v⊗8_s⊗8_c = 1`. -/
theorem so8_trilinear_singlet_concrete :
    TrilinearSingletMultEq so8RootSysModel [1, 0, 0, 0] [0, 0, 1, 0] [0, 0, 0, 1] rfl (by decide) rfl (by decide) rfl (by decide) 1 :=
  trilinearSingletMultEq_of_cert so8CertifiedPosRoots
    certified_trilinear_singlet_ten_algebra_suite.2.2.2.2.1.2.2.2

/-- Concrete `so(10, ℂ)` (`SO(10)`) `SimpleHighestWeight` GUT Yukawa trilinear singlet multiplicities:
`16⊗16⊗10 = 1`, `16⊗16⊗120 = 1`, `16⊗16⊗126̄ = 1`, and `16⊗16⊗126 = 0`. -/
theorem so10_trilinear_singlet_concrete :
    TrilinearSingletMultEq so10RootSysModel [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [1, 0, 0, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq so10RootSysModel [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 1, 0, 0] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq so10RootSysModel [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 0, 2] rfl (by decide) rfl (by decide) rfl (by decide) 1 ∧
    TrilinearSingletMultEq so10RootSysModel [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 2, 0] rfl (by decide) rfl (by decide) rfl (by decide) 0 := by
  have h := certified_trilinear_singlet_ten_algebra_suite.2.2.2.2.2.1
  exact ⟨trilinearSingletMultEq_of_cert so10CertifiedPosRoots h.1,
    trilinearSingletMultEq_of_cert so10CertifiedPosRoots h.2.1,
    trilinearSingletMultEq_of_cert so10CertifiedPosRoots h.2.2.1,
    trilinearSingletMultEq_of_cert so10CertifiedPosRoots h.2.2.2⟩

end
end ClassicalModels

end EverythingIsALie.Foundations.Translators