import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32666 : Forces 14 118 11 [1,3,0,0,9,0,8,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step32667 : Forces 14 118 11 [1,3,10,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step61776 : Forces 14 118 12 [1,3,0,10,9,0,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step61777 : Forces 14 118 12 [1,3,11,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step61778 : Forces 14 118 12 [1,3,0,10,9,11,8,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step106965 : Forces 14 118 13 [1,3,0,10,9,0,8,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106966 : Forces 14 118 13 [1,3,12,10,9,0,8,6,11,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step146447 : Forces 14 118 14 [1,3,0,10,9,12,8,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146448 : Forces 14 118 14 [1,3,13,10,9,12,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146449 : Forces 14 118 14 [1,3,0,10,9,12,8,6,11,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step146450 : Forces 14 118 14 [1,3,0,10,9,12,8,6,11,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106967 : Forces 14 118 13 [1,3,0,10,9,12,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step146447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146449⟩, step146450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146451 : Forces 14 118 14 [1,3,0,10,9,0,8,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146452 : Forces 14 118 14 [1,3,13,10,9,0,8,6,11,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step146453 : Forces 14 118 14 [1,3,0,10,9,13,8,6,11,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146454 : Forces 14 118 14 [1,3,0,10,9,0,8,6,11,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step106968 : Forces 14 118 13 [1,3,0,10,9,0,8,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step146451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146452⟩, True.intro⟩, True.intro⟩, step146453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106969 : Forces 14 118 13 [1,3,0,10,9,0,8,6,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61779 : Forces 14 118 12 [1,3,0,10,9,0,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step106965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106966⟩, True.intro⟩, True.intro⟩, step106967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106968⟩, step106969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106970 : Forces 14 118 13 [1,3,0,10,9,0,8,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106971 : Forces 14 118 13 [1,3,12,10,9,0,8,6,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step146455 : Forces 14 118 14 [1,3,0,10,9,12,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146456 : Forces 14 118 14 [1,3,13,10,9,12,8,6,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step146457 : Forces 14 118 14 [1,3,0,10,9,12,8,6,13,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step146458 : Forces 14 118 14 [1,3,0,10,9,12,8,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step106972 : Forces 14 118 13 [1,3,0,10,9,12,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146457⟩, True.intro⟩, step146458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146459 : Forces 14 118 14 [1,3,0,10,9,0,8,6,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146460 : Forces 14 118 14 [1,3,13,10,9,0,8,6,12,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step146461 : Forces 14 118 14 [1,3,0,10,9,13,8,6,12,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step146462 : Forces 14 118 14 [1,3,0,10,9,0,8,6,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step106973 : Forces 14 118 13 [1,3,0,10,9,0,8,6,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step146459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146460⟩, True.intro⟩, True.intro⟩, step146461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106974 : Forces 14 118 13 [1,3,0,10,9,0,8,6,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61780 : Forces 14 118 12 [1,3,0,10,9,0,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106971⟩, True.intro⟩, True.intro⟩, step106972⟩, True.intro⟩, True.intro⟩, step106973⟩, True.intro⟩, step106974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106975 : Forces 14 118 13 [1,3,0,10,9,0,8,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step106976 : Forces 14 118 13 [1,3,12,10,9,0,8,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146463 : Forces 14 118 14 [1,3,0,10,9,12,8,6,0,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146464 : Forces 14 118 14 [1,3,13,10,9,12,8,6,0,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146465 : Forces 14 118 14 [1,3,0,10,9,12,8,6,13,0,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step146466 : Forces 14 118 14 [1,3,0,10,9,12,8,6,0,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step106977 : Forces 14 118 13 [1,3,0,10,9,12,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step146463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146465⟩, step146466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106978 : Forces 14 118 13 [1,3,0,10,9,0,8,6,12,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step146467 : Forces 14 118 14 [1,3,0,10,9,0,8,6,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146468 : Forces 14 118 14 [1,3,13,10,9,0,8,6,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146469 : Forces 14 118 14 [1,3,0,10,9,13,8,6,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step146470 : Forces 14 118 14 [1,3,0,10,9,0,8,6,13,12,11,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step106979 : Forces 14 118 13 [1,3,0,10,9,0,8,6,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step146467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146468⟩, True.intro⟩, True.intro⟩, step146469⟩, True.intro⟩, True.intro⟩, step146470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61781 : Forces 14 118 12 [1,3,0,10,9,0,8,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step106975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106976⟩, True.intro⟩, True.intro⟩, step106977⟩, True.intro⟩, True.intro⟩, step106978⟩, step106979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32668 : Forces 14 118 11 [1,3,0,10,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61777⟩, True.intro⟩, True.intro⟩, step61778⟩, True.intro⟩, True.intro⟩, step61779⟩, step61780⟩, step61781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61782 : Forces 14 118 12 [1,3,0,0,9,10,8,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step61783 : Forces 14 118 12 [1,3,11,0,9,10,8,6,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step106980 : Forces 14 118 13 [1,3,0,11,9,10,8,6,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step106981 : Forces 14 118 13 [1,3,12,11,9,10,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step106982 : Forces 14 118 13 [1,3,0,11,9,10,8,6,12,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step146471 : Forces 14 118 14 [1,3,0,11,9,10,8,6,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146472 : Forces 14 118 14 [1,3,13,11,9,10,8,6,0,12,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step146473 : Forces 14 118 14 [1,3,0,11,9,10,8,6,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step146474 : Forces 14 118 14 [1,3,0,11,9,10,8,6,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106983 : Forces 14 118 13 [1,3,0,11,9,10,8,6,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step146471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146473⟩, True.intro⟩, step146474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106984 : Forces 14 118 13 [1,3,0,11,9,10,8,6,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61784 : Forces 14 118 12 [1,3,0,11,9,10,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step106980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106982⟩, step106983⟩, step106984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106985 : Forces 14 118 13 [1,3,0,0,9,10,8,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step106986 : Forces 14 118 13 [1,3,12,0,9,10,8,6,11,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step146475 : Forces 14 118 14 [1,3,0,12,9,10,8,6,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146476 : Forces 14 118 14 [1,3,13,12,9,10,8,6,11,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146477 : Forces 14 118 14 [1,3,0,12,9,10,8,6,11,13,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step146478 : Forces 14 118 14 [1,3,0,12,9,10,8,6,11,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106987 : Forces 14 118 13 [1,3,0,12,9,10,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step146475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146477⟩, step146478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146479 : Forces 14 118 14 [1,3,0,0,9,10,8,6,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step146480 : Forces 14 118 14 [1,3,13,0,9,10,8,6,11,12,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step146481 : Forces 14 118 14 [1,3,0,13,9,10,8,6,11,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step146482 : Forces 14 118 14 [1,3,0,0,9,10,8,6,11,12,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106988 : Forces 14 118 13 [1,3,0,0,9,10,8,6,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step146479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146480⟩, step146481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106989 : Forces 14 118 13 [1,3,0,0,9,10,8,6,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61785 : Forces 14 118 12 [1,3,0,0,9,10,8,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step106985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106986⟩, step106987⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106988⟩, step106989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106990 : Forces 14 118 13 [1,3,0,0,9,10,8,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step146483 : Forces 14 118 14 [1,3,12,0,9,10,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step146484 : Forces 14 118 14 [1,3,12,13,9,10,8,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step146485 : Forces 14 118 14 [1,3,12,0,9,10,8,6,13,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step146486 : Forces 14 118 14 [1,3,12,0,9,10,8,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106991 : Forces 14 118 13 [1,3,12,0,9,10,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146485⟩, True.intro⟩, step146486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146487 : Forces 14 118 14 [1,3,0,12,9,10,8,6,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146488 : Forces 14 118 14 [1,3,13,12,9,10,8,6,0,11,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step146489 : Forces 14 118 14 [1,3,0,12,9,10,8,6,13,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step146490 : Forces 14 118 14 [1,3,0,12,9,10,8,6,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step106992 : Forces 14 118 13 [1,3,0,12,9,10,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step146487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146489⟩, True.intro⟩, step146490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106993 : Forces 14 118 13 [1,3,0,0,9,10,8,6,12,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step106994 : Forces 14 118 13 [1,3,0,0,9,10,8,6,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61786 : Forces 14 118 12 [1,3,0,0,9,10,8,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step106990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106991⟩, step106992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106993⟩, True.intro⟩, step106994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61787 : Forces 14 118 12 [1,3,0,0,9,10,8,6,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32669 : Forces 14 118 11 [1,3,0,0,9,10,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61783⟩, step61784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61785⟩, step61786⟩, step61787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61788 : Forces 14 118 12 [1,3,0,0,9,0,8,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step61789 : Forces 14 118 12 [1,3,11,0,9,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step106995 : Forces 14 118 13 [1,3,0,11,9,0,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step106996 : Forces 14 118 13 [1,3,12,11,9,0,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step106997 : Forces 14 118 13 [1,3,0,11,9,12,8,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step146491 : Forces 14 118 14 [1,3,0,11,9,0,8,6,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146492 : Forces 14 118 14 [1,3,13,11,9,0,8,6,10,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step146493 : Forces 14 118 14 [1,3,0,11,9,13,8,6,10,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step146494 : Forces 14 118 14 [1,3,0,11,9,0,8,6,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step106998 : Forces 14 118 13 [1,3,0,11,9,0,8,6,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step146491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146492⟩, True.intro⟩, True.intro⟩, step146493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146495 : Forces 14 118 14 [1,3,0,11,9,0,8,6,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146496 : Forces 14 118 14 [1,3,13,11,9,0,8,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step176808 : Forces 14 118 16 [1,3,0,11,9,13,8,6,10,0,12,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176809 : Forces 14 118 16 [1,3,15,11,9,13,8,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step176810 : Forces 14 118 16 [1,3,0,11,9,13,8,6,10,15,12,5,2] [] Required := by
  refine collision 5 8 9 11 27 ?_
  decide +kernel

theorem step166664 : Forces 14 118 15 [1,3,0,11,9,13,8,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step176808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146497 : Forces 14 118 14 [1,3,0,11,9,13,8,6,10,0,12,5,2] [] Required := by
  refine advance 6 8 ?_ step166664
  decide +kernel

theorem step146498 : Forces 14 118 14 [1,3,0,11,9,0,8,6,10,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step106999 : Forces 14 118 13 [1,3,0,11,9,0,8,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step146495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146496⟩, True.intro⟩, True.intro⟩, step146497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61790 : Forces 14 118 12 [1,3,0,11,9,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step106995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106996⟩, True.intro⟩, True.intro⟩, step106997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106998⟩, step106999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107000 : Forces 14 118 13 [1,3,0,0,9,11,8,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107001 : Forces 14 118 13 [1,3,12,0,9,11,8,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step146499 : Forces 14 118 14 [1,3,0,12,9,11,8,6,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146500 : Forces 14 118 14 [1,3,13,12,9,11,8,6,10,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step146501 : Forces 14 118 14 [1,3,0,12,9,11,8,6,10,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step146502 : Forces 14 118 14 [1,3,0,12,9,11,8,6,10,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107002 : Forces 14 118 13 [1,3,0,12,9,11,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step146499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146501⟩, step146502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107003 : Forces 14 118 13 [1,3,0,0,9,11,8,6,10,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step107004 : Forces 14 118 13 [1,3,0,0,9,11,8,6,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61791 : Forces 14 118 12 [1,3,0,0,9,11,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step107000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107001⟩, step107002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107003⟩, step107004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107005 : Forces 14 118 13 [1,3,0,0,9,0,8,6,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step107006 : Forces 14 118 13 [1,3,12,0,9,0,8,6,10,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107007 : Forces 14 118 13 [1,3,0,12,9,0,8,6,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step107008 : Forces 14 118 13 [1,3,0,0,9,12,8,6,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step107009 : Forces 14 118 13 [1,3,0,0,9,0,8,6,10,11,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step61792 : Forces 14 118 12 [1,3,0,0,9,0,8,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step107005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107006⟩, step107007⟩, True.intro⟩, step107008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61793 : Forces 14 118 12 [1,3,0,0,9,0,8,6,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32670 : Forces 14 118 11 [1,3,0,0,9,0,8,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61789⟩, step61790⟩, True.intro⟩, step61791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61792⟩, step61793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61794 : Forces 14 118 12 [1,3,0,0,9,0,8,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step61795 : Forces 14 118 12 [1,3,11,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step107010 : Forces 14 118 13 [1,3,0,11,9,0,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107011 : Forces 14 118 13 [1,3,12,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step107012 : Forces 14 118 13 [1,3,0,11,9,12,8,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step146503 : Forces 14 118 14 [1,3,0,11,9,0,8,6,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146504 : Forces 14 118 14 [1,3,13,11,9,0,8,6,12,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step146505 : Forces 14 118 14 [1,3,0,11,9,13,8,6,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step146506 : Forces 14 118 14 [1,3,0,11,9,0,8,6,12,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107013 : Forces 14 118 13 [1,3,0,11,9,0,8,6,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step146503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146504⟩, True.intro⟩, True.intro⟩, step146505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146507 : Forces 14 118 14 [1,3,0,11,9,0,8,6,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146508 : Forces 14 118 14 [1,3,13,11,9,0,8,6,0,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146509 : Forces 14 118 14 [1,3,0,11,9,13,8,6,0,10,12,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step146510 : Forces 14 118 14 [1,3,0,11,9,0,8,6,13,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step107014 : Forces 14 118 13 [1,3,0,11,9,0,8,6,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step146507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146508⟩, True.intro⟩, True.intro⟩, step146509⟩, True.intro⟩, True.intro⟩, step146510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61796 : Forces 14 118 12 [1,3,0,11,9,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step107010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107011⟩, True.intro⟩, True.intro⟩, step107012⟩, True.intro⟩, True.intro⟩, step107013⟩, True.intro⟩, step107014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107015 : Forces 14 118 13 [1,3,0,0,9,11,8,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step146511 : Forces 14 118 14 [1,3,12,0,9,11,8,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step146512 : Forces 14 118 14 [1,3,12,13,9,11,8,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step146513 : Forces 14 118 14 [1,3,12,0,9,11,8,6,13,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step146514 : Forces 14 118 14 [1,3,12,0,9,11,8,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107016 : Forces 14 118 13 [1,3,12,0,9,11,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step146511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146513⟩, True.intro⟩, step146514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146515 : Forces 14 118 14 [1,3,0,12,9,11,8,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step146516 : Forces 14 118 14 [1,3,13,12,9,11,8,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step146517 : Forces 14 118 14 [1,3,0,12,9,11,8,6,13,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step146518 : Forces 14 118 14 [1,3,0,12,9,11,8,6,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107017 : Forces 14 118 13 [1,3,0,12,9,11,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step146515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146517⟩, True.intro⟩, step146518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107018 : Forces 14 118 13 [1,3,0,0,9,11,8,6,12,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step107019 : Forces 14 118 13 [1,3,0,0,9,11,8,6,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61797 : Forces 14 118 12 [1,3,0,0,9,11,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step107015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107016⟩, step107017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107018⟩, True.intro⟩, step107019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107020 : Forces 14 118 13 [1,3,0,0,9,0,8,6,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step146519 : Forces 14 118 14 [1,3,12,0,9,0,8,6,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step146520 : Forces 14 118 14 [1,3,12,13,9,0,8,6,11,10,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step146521 : Forces 14 118 14 [1,3,12,0,9,13,8,6,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step146522 : Forces 14 118 14 [1,3,12,0,9,0,8,6,11,10,13,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x4c831468a41852082902),(526,p 0x3c63142108)] ?_
  decide +kernel

theorem step107021 : Forces 14 118 13 [1,3,12,0,9,0,8,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step146519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146520⟩, True.intro⟩, step146521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107022 : Forces 14 118 13 [1,3,0,12,9,0,8,6,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step107023 : Forces 14 118 13 [1,3,0,0,9,12,8,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step107024 : Forces 14 118 13 [1,3,0,0,9,0,8,6,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step61798 : Forces 14 118 12 [1,3,0,0,9,0,8,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step107020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107021⟩, step107022⟩, True.intro⟩, step107023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107025 : Forces 14 118 13 [1,3,0,0,9,0,8,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step107026 : Forces 14 118 13 [1,3,12,0,9,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step107027 : Forces 14 118 13 [1,3,0,12,9,0,8,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step107028 : Forces 14 118 13 [1,3,0,0,9,12,8,6,0,10,11,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step107029 : Forces 14 118 13 [1,3,0,0,9,0,8,6,12,10,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step61799 : Forces 14 118 12 [1,3,0,0,9,0,8,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step107025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107026⟩, step107027⟩, True.intro⟩, step107028⟩, True.intro⟩, True.intro⟩, step107029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32671 : Forces 14 118 11 [1,3,0,0,9,0,8,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step61794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61795⟩, step61796⟩, True.intro⟩, step61797⟩, True.intro⟩, True.intro⟩, step61798⟩, True.intro⟩, step61799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61800 : Forces 14 118 12 [1,3,0,0,9,0,8,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step61801 : Forces 14 118 12 [1,3,11,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step107030 : Forces 14 118 13 [1,3,0,11,9,0,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107031 : Forces 14 118 13 [1,3,12,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step107032 : Forces 14 118 13 [1,3,0,11,9,12,8,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step146523 : Forces 14 118 14 [1,3,0,11,9,0,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146524 : Forces 14 118 14 [1,3,13,11,9,0,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182668 : Forces 14 118 17 [1,3,0,11,9,13,8,6,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182669 : Forces 14 118 17 [1,3,16,11,9,13,8,6,12,0,10,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step182670 : Forces 14 118 17 [1,3,0,11,9,13,8,6,12,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176811 : Forces 14 118 16 [1,3,0,11,9,13,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step182668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166665 : Forces 14 118 15 [1,3,0,11,9,13,8,6,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176811
  decide +kernel

theorem step146525 : Forces 14 118 14 [1,3,0,11,9,13,8,6,12,0,10,5,2] [] Required := by
  refine advance 6 8 ?_ step166665
  decide +kernel

theorem step146526 : Forces 14 118 14 [1,3,0,11,9,0,8,6,12,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step107033 : Forces 14 118 13 [1,3,0,11,9,0,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step146523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146524⟩, True.intro⟩, True.intro⟩, step146525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146527 : Forces 14 118 14 [1,3,0,11,9,0,8,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146528 : Forces 14 118 14 [1,3,13,11,9,0,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146529 : Forces 14 118 14 [1,3,0,11,9,13,8,6,0,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step146530 : Forces 14 118 14 [1,3,0,11,9,0,8,6,13,12,10,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step107034 : Forces 14 118 13 [1,3,0,11,9,0,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step146527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146528⟩, True.intro⟩, True.intro⟩, step146529⟩, True.intro⟩, True.intro⟩, step146530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61802 : Forces 14 118 12 [1,3,0,11,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step107030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107031⟩, True.intro⟩, True.intro⟩, step107032⟩, True.intro⟩, True.intro⟩, step107033⟩, step107034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107035 : Forces 14 118 13 [1,3,0,0,9,11,8,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step107036 : Forces 14 118 13 [1,3,12,0,9,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146531 : Forces 14 118 14 [1,3,0,12,9,11,8,6,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step146532 : Forces 14 118 14 [1,3,13,12,9,11,8,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146533 : Forces 14 118 14 [1,3,0,12,9,11,8,6,13,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step146534 : Forces 14 118 14 [1,3,0,12,9,11,8,6,0,13,10,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step107037 : Forces 14 118 13 [1,3,0,12,9,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step146531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146533⟩, step146534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146535 : Forces 14 118 14 [1,3,0,0,9,11,8,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step146536 : Forces 14 118 14 [1,3,13,0,9,11,8,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182671 : Forces 14 118 17 [1,3,0,13,9,11,8,6,12,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182672 : Forces 14 118 17 [1,3,16,13,9,11,8,6,12,0,10,5,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step182673 : Forces 14 118 17 [1,3,0,13,9,11,8,6,12,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176812 : Forces 14 118 16 [1,3,0,13,9,11,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step182671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166666 : Forces 14 118 15 [1,3,0,13,9,11,8,6,12,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176812
  decide +kernel

theorem step146537 : Forces 14 118 14 [1,3,0,13,9,11,8,6,12,0,10,5,2] [] Required := by
  refine advance 6 8 ?_ step166666
  decide +kernel

theorem step146538 : Forces 14 118 14 [1,3,0,0,9,11,8,6,12,13,10,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step107038 : Forces 14 118 13 [1,3,0,0,9,11,8,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step146535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146536⟩, step146537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146539 : Forces 14 118 14 [1,3,0,0,9,11,8,6,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x365a50292712930f34518828c2),(2,p 0x15292812938d24418820c2),(2,p 0x99294091c318818c2)] ?_
  decide +kernel

theorem step146540 : Forces 14 118 14 [1,3,13,0,9,11,8,6,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step146541 : Forces 14 118 14 [1,3,0,13,9,11,8,6,0,12,10,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step146542 : Forces 14 118 14 [1,3,0,0,9,11,8,6,13,12,10,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step107039 : Forces 14 118 13 [1,3,0,0,9,11,8,6,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step146539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146540⟩, step146541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61803 : Forces 14 118 12 [1,3,0,0,9,11,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step107035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107036⟩, step107037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107038⟩, step107039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61804 : Forces 14 118 12 [1,3,0,0,9,0,8,6,11,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step107040 : Forces 14 118 13 [1,3,0,0,9,0,8,6,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step107041 : Forces 14 118 13 [1,3,12,0,9,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step107042 : Forces 14 118 13 [1,3,0,12,9,0,8,6,0,11,10,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step107043 : Forces 14 118 13 [1,3,0,0,9,12,8,6,0,11,10,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step107044 : Forces 14 118 13 [1,3,0,0,9,0,8,6,12,11,10,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step61805 : Forces 14 118 12 [1,3,0,0,9,0,8,6,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step107040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107041⟩, step107042⟩, True.intro⟩, step107043⟩, True.intro⟩, True.intro⟩, step107044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32672 : Forces 14 118 11 [1,3,0,0,9,0,8,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step61800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61801⟩, step61802⟩, True.intro⟩, step61803⟩, True.intro⟩, True.intro⟩, step61804⟩, step61805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17507 : Forces 14 118 10 [1,3,0,0,9,0,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32667⟩, step32668⟩, True.intro⟩, step32669⟩, True.intro⟩, True.intro⟩, step32670⟩, step32671⟩, step32672⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
