import Mathlib

open SimpleGraph

structure CubicMultigraph (n : ℕ) where
  edgeCount : ℕ
  endpoints : Fin edgeCount → Sym2 (Fin n)

def mgLoopless {n : ℕ} (G : CubicMultigraph n) : Prop :=
  ∀ e, ¬ (G.endpoints e).IsDiag

def mgDegree {n : ℕ} (G : CubicMultigraph n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun e => v ∈ G.endpoints e)).card

def mgRetainedGraph {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (G.endpoints '' {e | e ∉ deleted})

def graphKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k →
    (G.induce ((S : Set (Fin n))ᶜ)).Connected

def mgEdgeConnected {n : ℕ} (G : CubicMultigraph n) (k : ℕ) : Prop :=
  ∀ deleted : Finset (Fin G.edgeCount), deleted.card < k →
    (mgRetainedGraph G deleted).Connected

def mgCubic {n : ℕ} (G : CubicMultigraph n) : Prop :=
  ∀ v, mgDegree G v = 3

def mgRetainedDegree {n : ℕ} (G : CubicMultigraph n)
    (deleted : Finset (Fin G.edgeCount)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e => e ∉ deleted ∧ v ∈ G.endpoints e).card

structure MultigraphRoute {n : ℕ} (G : CubicMultigraph n) where
  length : ℕ
  positive : 0 < length
  vertex : Fin (length + 1) → Fin n
  edge : Fin length → Fin G.edgeCount
  follows : ∀ i, G.endpoints (edge i) = s(vertex i.castSucc, vertex i.succ)

structure DegreeTwoReduction {n m : ℕ} (G : CubicMultigraph n)
    (D : Finset (Fin G.edgeCount)) (H : CubicMultigraph m) where
  retainedVertex : Fin m ≃ {v : Fin n // mgRetainedDegree G D v = 3}
  route : Fin H.edgeCount → MultigraphRoute G
  endpointsAgree : ∀ e,
    Sym2.map (fun v => (retainedVertex v).val) (H.endpoints e) =
      s((route e).vertex 0, (route e).vertex (Fin.last (route e).length))
  internalDegree : ∀ (e : Fin H.edgeCount) (i : Fin ((route e).length + 1)),
    i.val ≠ 0 → i.val ≠ (route e).length → mgRetainedDegree G D ((route e).vertex i) = 2
  usesRetainedEdges : ∀ e i, (route e).edge i ∉ D
  partition : ∀ e ∉ D, ∃! position : Σ j : Fin H.edgeCount, Fin (route j).length,
    (route position.1).edge position.2 = e

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : CubicMultigraph n), 3 ≤ n → mgLoopless G →
    (∀ v, mgDegree G v ≤ 3) → (mgRetainedGraph G ∅).Connected →
      (graphKConnected (mgRetainedGraph G ∅) 2 ↔ mgEdgeConnected G 2) ∧
      (mgEdgeConnected G 2 → (∃ v, mgDegree G v ≠ 2) →
        ∃ m : ℕ, ∃ H : CubicMultigraph m,
          mgLoopless H ∧ mgCubic H ∧ mgEdgeConnected H 2 ∧
            Nonempty (DegreeTwoReduction G ∅ H))
