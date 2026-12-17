{-
  Spans of functors compose by a path pullback over the common endpoint.
  Each outer leg is a projection followed by the corresponding original
  leg. The projection inherits its properties by base change.
  See Cubical.Categories.Span.Properties for the unit and associativity laws.

  SplitSurjectiveOb and SplitFull give actual preimages for constructions
  that compute with a lift. Surjectivity and fullness alone only give
  propositional truncations. No choice principle connects them here.
-}
module Cubical.Categories.Span where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Limits.Pullback.Path

private
  variable
    ℓA ℓA' ℓB ℓB' ℓC ℓC' ℓS ℓS' ℓT ℓT' : Level
    A : Category ℓA ℓA'
    B : Category ℓB ℓB'
    C : Category ℓC ℓC'

record Span (A : Category ℓA ℓA') (B : Category ℓB ℓB')
            (ℓS ℓS' : Level) :
  Type (ℓ-max (ℓ-max (ℓ-max ℓA ℓA') (ℓ-max ℓB ℓB'))
              (ℓ-suc (ℓ-max ℓS ℓS'))) where
  constructor span
  field
    apex : Category ℓS ℓS'
    left : Functor apex A
    right : Functor apex B

open Span
open Functor

idSpan : (A : Category ℓA ℓA') → Span A A ℓA ℓA'
idSpan A = span A 𝟙⟨ A ⟩ 𝟙⟨ A ⟩

converseSpan : Span A B ℓS ℓS' → Span B A ℓS ℓS'
converseSpan S = span (S .apex) (S .right) (S .left)

composeSpan : {B : Category ℓB ℓB'} →
  Span A B ℓS ℓS' → Span B C ℓT ℓT' →
  Span A C (ℓ-max (ℓ-max ℓS ℓT) ℓB) (ℓ-max (ℓ-max ℓS' ℓT') ℓB')
composeSpan S T = span P.apex (S .left ∘F P.π₁) (T .right ∘F P.π₂)
  where module P = PathPullback (S .right) (T .left)

SplitSurjectiveOb : Functor A B → Type _
SplitSurjectiveOb {B = B} F = (y : Category.ob B) → fiber (F .F-ob) y

SplitFull : Functor A B → Type _
SplitFull {A = A} {B = B} F =
  (x y : Category.ob A) (g : B [ F ⟅ x ⟆ , F ⟅ y ⟆ ]) →
    fiber (F .F-hom {x} {y}) g

module LeftLeg (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') where
  module P = PathPullback (S .right) (T .left)
  private
    ST = composeSpan S T

  covers₁ : SplitSurjectiveOb (S .left) → SplitSurjectiveOb (T .left) →
    SplitSurjectiveOb (ST .left)
  covers₁ u v a =
    let x , p = u a
    in P.fiber₁ x (v (S .right .F-ob x)) .fst , p

  lifts₁ : SplitFull (S .left) → SplitFull (T .left) → SplitFull (ST .left)
  lifts₁ u v x y h =
    let f , p = u (P.π₁ ⟅ x ⟆) (P.π₁ ⟅ y ⟆) h
    in P.Hom.lift₁ x y f (v _ _ (P.Hom.across₁ x y f)) .fst , p

-- The right leg is the left leg of the reversed composite after swap.
-- This also transports the chosen preimages in covers and lifts.
module SpanComposition (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') where
  module P = PathPullback (S .right) (T .left)
  private
    ST = composeSpan S T
    module Rev = LeftLeg (converseSpan T) (converseSpan S)
    module Back = P.BySwap (composeSpan (converseSpan T) (converseSpan S) .left)
  open LeftLeg S T public hiding (module P)

  covers₂ : SplitSurjectiveOb (S .right) → SplitSurjectiveOb (T .right) →
    SplitSurjectiveOb (ST .right)
  covers₂ u v c = Back.onOb c (Rev.covers₁ v u c)

  lifts₂ : SplitFull (S .right) → SplitFull (T .right) →
    SplitFull (ST .right)
  lifts₂ u v x y h = Back.onHom x y h (Rev.lifts₁ v u _ _ h)
