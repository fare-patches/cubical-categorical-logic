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
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
open import Cubical.Functions.Embedding using (isEmbedding; isEmbedding-∘; id↪)
open import Cubical.Functions.Surjection using (isSurjection; compSurjection)
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Properties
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

converse-involutive : (S : Span A B ℓS ℓS') →
  converseSpan (converseSpan S) ≡ S
converse-involutive S = refl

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

  covers-left : SplitSurjectiveOb (S .left) → SplitSurjectiveOb (T .left) →
    SplitSurjectiveOb (ST .left)
  covers-left u v a =
    let x , p = u a
    in P.fiber₁ x (v (S .right .F-ob x)) .fst , p

  lifts-left : SplitFull (S .left) → SplitFull (T .left) → SplitFull (ST .left)
  lifts-left u v x y h =
    let f , p = u (P.π₁ ⟅ x ⟆) (P.π₁ ⟅ y ⟆) h
    in P.Hom.lift₁ x y f (v _ _ (P.Hom.across₁ x y f)) .fst , p

  embedding-left : isEmbedding (S .left .F-ob) → isEmbedding (T .left .F-ob) →
    isEmbedding (ST .left .F-ob)
  embedding-left u v = isEmbedding-∘ u (P.embedding₁ v)

  surjective-left : isSurjection (S .left .F-ob) →
    isSurjection (T .left .F-ob) → isSurjection (ST .left .F-ob)
  surjective-left u v =
    compSurjection (P.π₁ .F-ob , P.surjective₁ v) (S .left .F-ob , u) .snd

  full-left : isFull (S .left) → isFull (T .left) → isFull (ST .left)
  full-left u v = isFullG∘F {F = P.π₁} {G = S .left} u (P.full₁ v)

  faithful-left : isFaithful (S .left) → isFaithful (T .left) →
    isFaithful (ST .left)
  faithful-left u v =
    isFaithfulG∘F {F = P.π₁} {G = S .left} (P.faithful₁ v) u

  fullyFaithful-left : isFullyFaithful (S .left) →
    isFullyFaithful (T .left) → isFullyFaithful (ST .left)
  fullyFaithful-left u v =
    isFullyFaithfulG∘F {F = P.π₁} {G = S .left} (P.fullyFaithful₁ v) u

-- The right leg is the left leg of the reversed composite after swap.
-- This also transports the chosen preimages in covers and lifts.
module SpanComposition (S : Span A B ℓS ℓS') (T : Span B C ℓT ℓT') where
  module P = PathPullback (S .right) (T .left)
  private
    ST = composeSpan S T
    module Rev = LeftLeg (converseSpan T) (converseSpan S)
    module Back = P.BySwap (composeSpan (converseSpan T) (converseSpan S) .left)
  open LeftLeg S T public hiding (module P)

  covers-right : SplitSurjectiveOb (S .right) → SplitSurjectiveOb (T .right) →
    SplitSurjectiveOb (ST .right)
  covers-right u v c = Back.onOb c (Rev.covers-left v u c)

  lifts-right : SplitFull (S .right) → SplitFull (T .right) →
    SplitFull (ST .right)
  lifts-right u v x y h = Back.onHom x y h (Rev.lifts-left v u _ _ h)

  embedding-right : isEmbedding (S .right .F-ob) →
    isEmbedding (T .right .F-ob) → isEmbedding (ST .right .F-ob)
  embedding-right u v = Back.embedding (Rev.embedding-left v u)

  surjective-right : isSurjection (S .right .F-ob) →
    isSurjection (T .right .F-ob) → isSurjection (ST .right .F-ob)
  surjective-right u v = Back.surjective (Rev.surjective-left v u)

  full-right : isFull (S .right) → isFull (T .right) → isFull (ST .right)
  full-right u v = Back.full (Rev.full-left v u)

  faithful-right : isFaithful (S .right) → isFaithful (T .right) →
    isFaithful (ST .right)
  faithful-right u v = Back.faithful (Rev.faithful-left v u)

  fullyFaithful-right : isFullyFaithful (S .right) →
    isFullyFaithful (T .right) → isFullyFaithful (ST .right)
  fullyFaithful-right u v = Back.fullyFaithful (Rev.fullyFaithful-left v u)

-- Both legs are definitionally the same functor, so these proofs serve both.
module SpanIdentity (X : Category ℓA ℓA') where
  covers : SplitSurjectiveOb (idSpan X .left)
  covers x = x , refl

  lifts : SplitFull (idSpan X .left)
  lifts x y f = f , refl

  embedding : isEmbedding (idSpan X .left .F-ob)
  embedding = id↪ _ .snd

  faithful : isFaithful (idSpan X .left)
  faithful x y f g p = p

  surjective : isSurjection (idSpan X .left .F-ob)
  surjective x = ∣ covers x ∣₁

  full : isFull (idSpan X .left)
  full x y f = ∣ lifts x y f ∣₁
