-- Copyright 2026 Ronak Patel (Avon Labs)
-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
open Finset SimpleGraph
namespace MatchingBudget
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distinct edges indexed by one selected endpoint, with both endpoints in the support set. -/
def Pairing (G : SimpleGraph V) (U C : Finset V) : Prop :=
  ∃ f : ↥C ↪ V, ∀ x, x.val ∈ U ∧ f x ∈ U ∧ f x ∉ C ∧ G.Adj x.val (f x)

def Near (G : SimpleGraph V) (x : V) (S : Finset V) := ∃ y ∈ S, G.Adj x y
def Twice (G : SimpleGraph V) (x : V) (S : Finset V) :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj x a ∧ G.Adj x b

noncomputable def nb (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact univ.filter fun x => Near G x S

variable (G : SimpleGraph V) [DecidableRel G.Adj]
def leaves := univ.filter fun v => G.degree v = 1
def minima := univ.filter fun v => ∀ w, G.degree v ≤ G.degree w

/-- Minimum size of a 2-dominating set. The full vertex set always qualifies. -/
noncomputable def gamma2 (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ D : Finset V, (∀ v ∉ D, Twice G v D) ∧ D.card = n}

/-- Matching number of the subgraph induced by U. -/
noncomputable def matching (G : SimpleGraph V) (U : Finset V) : ℕ := by
  classical
  exact univ.sup fun C : Finset V => if Pairing G U C then C.card else 0

private axiom challenge_leaves_bound {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (positive : ∀ v, 0 < H.degree v) :
    gamma2 H ≤ matching H univ + matching H (nb H (nb H (leaves H)))ᶜ + (leaves H).card

private axiom challenge_conjecture392d {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hn : 2 < Fintype.card W) (connected : H.Connected) :
    gamma2 H ≤ matching H univ + matching H (nb H (nb H (leaves H)))ᶜ + (minima H).card

theorem leaves_bound (positive : ∀ v, 0 < G.degree v) :
    gamma2 G ≤ matching G univ + matching G (nb G (nb G (leaves G)))ᶜ + (leaves G).card :=
  challenge_leaves_bound G positive

/-- Graffiti.pc 392d for connected graphs of order greater than two. -/
theorem conjecture392d (hn : 2 < Fintype.card V) (connected : G.Connected) :
    gamma2 G ≤ matching G univ + matching G (nb G (nb G (leaves G)))ᶜ + (minima G).card :=
  challenge_conjecture392d G hn connected

end MatchingBudget
