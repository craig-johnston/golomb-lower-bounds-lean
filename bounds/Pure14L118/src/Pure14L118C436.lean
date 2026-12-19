import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32029 : Forces 14 118 11 [1,3,0,0,8,6,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step32030 : Forces 14 118 11 [1,3,10,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step59490 : Forces 14 118 12 [1,3,0,10,8,6,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step59491 : Forces 14 118 12 [1,3,11,10,8,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59492 : Forces 14 118 12 [1,3,0,10,8,6,11,9,0,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6db2d281493894984a4a34618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step59493 : Forces 14 118 12 [1,3,0,10,8,6,0,9,11,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step102169 : Forces 14 118 13 [1,3,0,10,8,6,0,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102170 : Forces 14 118 13 [1,3,12,10,8,6,0,9,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step102171 : Forces 14 118 13 [1,3,0,10,8,6,12,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step102172 : Forces 14 118 13 [1,3,0,10,8,6,0,9,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142441 : Forces 14 118 14 [1,3,0,10,8,6,0,9,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142442 : Forces 14 118 14 [1,3,13,10,8,6,0,9,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142443 : Forces 14 118 14 [1,3,0,10,8,6,13,9,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step142444 : Forces 14 118 14 [1,3,0,10,8,6,0,9,13,11,12,5,2] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step102173 : Forces 14 118 13 [1,3,0,10,8,6,0,9,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step142441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142443⟩, True.intro⟩, step142444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59494 : Forces 14 118 12 [1,3,0,10,8,6,0,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102171⟩, True.intro⟩, step102172⟩, True.intro⟩, step102173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59495 : Forces 14 118 12 [1,3,0,10,8,6,0,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32031 : Forces 14 118 11 [1,3,0,10,8,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59492⟩, True.intro⟩, step59493⟩, step59494⟩, step59495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59496 : Forces 14 118 12 [1,3,0,0,8,6,10,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step59497 : Forces 14 118 12 [1,3,11,0,8,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59498 : Forces 14 118 12 [1,3,0,11,8,6,10,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step102174 : Forces 14 118 13 [1,3,0,0,8,6,10,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102175 : Forces 14 118 13 [1,3,12,0,8,6,10,9,11,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step102176 : Forces 14 118 13 [1,3,0,12,8,6,10,9,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142445 : Forces 14 118 14 [1,3,0,0,8,6,10,9,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142446 : Forces 14 118 14 [1,3,13,0,8,6,10,9,11,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142447 : Forces 14 118 14 [1,3,0,13,8,6,10,9,11,12,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step142448 : Forces 14 118 14 [1,3,0,0,8,6,10,9,11,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102177 : Forces 14 118 13 [1,3,0,0,8,6,10,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step142445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142446⟩, step142447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102178 : Forces 14 118 13 [1,3,0,0,8,6,10,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59499 : Forces 14 118 12 [1,3,0,0,8,6,10,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step102174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102175⟩, step102176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102177⟩, step102178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102179 : Forces 14 118 13 [1,3,0,0,8,6,10,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step102180 : Forces 14 118 13 [1,3,12,0,8,6,10,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step142449 : Forces 14 118 14 [1,3,0,12,8,6,10,9,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142450 : Forces 14 118 14 [1,3,13,12,8,6,10,9,0,11,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step142451 : Forces 14 118 14 [1,3,0,12,8,6,10,9,13,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step142452 : Forces 14 118 14 [1,3,0,12,8,6,10,9,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102181 : Forces 14 118 13 [1,3,0,12,8,6,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step142449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142451⟩, True.intro⟩, step142452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142453 : Forces 14 118 14 [1,3,0,0,8,6,10,9,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142454 : Forces 14 118 14 [1,3,13,0,8,6,10,9,12,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142455 : Forces 14 118 14 [1,3,0,13,8,6,10,9,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142456 : Forces 14 118 14 [1,3,0,0,8,6,10,9,12,11,13,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step102182 : Forces 14 118 13 [1,3,0,0,8,6,10,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step142453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142454⟩, step142455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102183 : Forces 14 118 13 [1,3,0,0,8,6,10,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59500 : Forces 14 118 12 [1,3,0,0,8,6,10,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step102179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102180⟩, step102181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102182⟩, True.intro⟩, step102183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59501 : Forces 14 118 12 [1,3,0,0,8,6,10,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32032 : Forces 14 118 11 [1,3,0,0,8,6,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step59496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59497⟩, step59498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59499⟩, step59500⟩, step59501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59502 : Forces 14 118 12 [1,3,0,0,8,6,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step59503 : Forces 14 118 12 [1,3,11,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59504 : Forces 14 118 12 [1,3,0,11,8,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step102184 : Forces 14 118 13 [1,3,0,0,8,6,11,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102185 : Forces 14 118 13 [1,3,12,0,8,6,11,9,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step102186 : Forces 14 118 13 [1,3,0,12,8,6,11,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142457 : Forces 14 118 14 [1,3,0,0,8,6,11,9,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142458 : Forces 14 118 14 [1,3,13,0,8,6,11,9,10,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142459 : Forces 14 118 14 [1,3,0,13,8,6,11,9,10,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142460 : Forces 14 118 14 [1,3,0,0,8,6,11,9,10,12,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102187 : Forces 14 118 13 [1,3,0,0,8,6,11,9,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step142457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142458⟩, step142459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102188 : Forces 14 118 13 [1,3,0,0,8,6,11,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59505 : Forces 14 118 12 [1,3,0,0,8,6,11,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step102184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102185⟩, step102186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102187⟩, step102188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102189 : Forces 14 118 13 [1,3,0,0,8,6,0,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step142461 : Forces 14 118 14 [1,3,12,0,8,6,0,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step142462 : Forces 14 118 14 [1,3,12,13,8,6,0,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step142463 : Forces 14 118 14 [1,3,12,0,8,6,13,9,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step142464 : Forces 14 118 14 [1,3,12,0,8,6,0,9,10,11,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step102190 : Forces 14 118 13 [1,3,12,0,8,6,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step142461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142462⟩, True.intro⟩, True.intro⟩, step142463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102191 : Forces 14 118 13 [1,3,0,12,8,6,0,9,10,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step102192 : Forces 14 118 13 [1,3,0,0,8,6,12,9,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step102193 : Forces 14 118 13 [1,3,0,0,8,6,0,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59506 : Forces 14 118 12 [1,3,0,0,8,6,0,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step102189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102190⟩, step102191⟩, True.intro⟩, True.intro⟩, step102192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102194 : Forces 14 118 13 [1,3,0,0,8,6,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step102195 : Forces 14 118 13 [1,3,12,0,8,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step142465 : Forces 14 118 14 [1,3,0,12,8,6,0,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step142466 : Forces 14 118 14 [1,3,13,12,8,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142467 : Forces 14 118 14 [1,3,0,12,8,6,13,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step142468 : Forces 14 118 14 [1,3,0,12,8,6,0,9,10,13,11,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step102196 : Forces 14 118 13 [1,3,0,12,8,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step142465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142467⟩, True.intro⟩, True.intro⟩, step142468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102197 : Forces 14 118 13 [1,3,0,0,8,6,12,9,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step142469 : Forces 14 118 14 [1,3,0,0,8,6,0,9,10,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step142470 : Forces 14 118 14 [1,3,13,0,8,6,0,9,10,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142471 : Forces 14 118 14 [1,3,0,13,8,6,0,9,10,12,11,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step142472 : Forces 14 118 14 [1,3,0,0,8,6,13,9,10,12,11,5,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step102198 : Forces 14 118 13 [1,3,0,0,8,6,0,9,10,12,11,5,2] [] Required := by
  refine splitGap ?_ step142469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142470⟩, step142471⟩, True.intro⟩, True.intro⟩, step142472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59507 : Forces 14 118 12 [1,3,0,0,8,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step102194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102195⟩, step102196⟩, True.intro⟩, True.intro⟩, step102197⟩, True.intro⟩, True.intro⟩, step102198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32033 : Forces 14 118 11 [1,3,0,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step59502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59503⟩, step59504⟩, True.intro⟩, True.intro⟩, step59505⟩, True.intro⟩, True.intro⟩, step59506⟩, step59507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59508 : Forces 14 118 12 [1,3,0,0,8,6,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step59509 : Forces 14 118 12 [1,3,11,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step102199 : Forces 14 118 13 [1,3,0,11,8,6,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102200 : Forces 14 118 13 [1,3,12,11,8,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step142473 : Forces 14 118 14 [1,3,0,11,8,6,12,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142474 : Forces 14 118 14 [1,3,13,11,8,6,12,9,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step142475 : Forces 14 118 14 [1,3,0,11,8,6,12,9,13,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142476 : Forces 14 118 14 [1,3,0,11,8,6,12,9,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step102201 : Forces 14 118 13 [1,3,0,11,8,6,12,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step142473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142475⟩, True.intro⟩, step142476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102202 : Forces 14 118 13 [1,3,0,11,8,6,0,9,12,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step102203 : Forces 14 118 13 [1,3,0,11,8,6,0,9,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59510 : Forces 14 118 12 [1,3,0,11,8,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102201⟩, True.intro⟩, step102202⟩, True.intro⟩, step102203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102204 : Forces 14 118 13 [1,3,0,0,8,6,11,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step142477 : Forces 14 118 14 [1,3,12,0,8,6,11,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step142478 : Forces 14 118 14 [1,3,12,13,8,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step186552 : Forces 14 118 19 [1,3,12,0,8,6,11,9,13,10,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186553 : Forces 14 118 19 [1,3,12,18,8,6,11,9,13,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 32 ?_
  decide +kernel

theorem step186554 : Forces 14 118 19 [1,3,12,0,8,6,11,9,13,10,18,5,2] [] Required := by
  refine collision 4 7 10 13 25 ?_
  decide +kernel

theorem step185480 : Forces 14 118 18 [1,3,12,0,8,6,11,9,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step186552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182316 : Forces 14 118 17 [1,3,12,0,8,6,11,9,13,10,0,5,2] [] Required := by
  refine advance 5 7 ?_ step185480
  decide +kernel

theorem step176241 : Forces 14 118 16 [1,3,12,0,8,6,11,9,13,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182316
  decide +kernel

theorem step165941 : Forces 14 118 15 [1,3,12,0,8,6,11,9,13,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176241
  decide +kernel

theorem step142479 : Forces 14 118 14 [1,3,12,0,8,6,11,9,13,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165941
  decide +kernel

theorem step142480 : Forces 14 118 14 [1,3,12,0,8,6,11,9,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102205 : Forces 14 118 13 [1,3,12,0,8,6,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step142477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142479⟩, True.intro⟩, step142480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102206 : Forces 14 118 13 [1,3,0,12,8,6,11,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step142481 : Forces 14 118 14 [1,3,0,0,8,6,11,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142482 : Forces 14 118 14 [1,3,13,0,8,6,11,9,12,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142483 : Forces 14 118 14 [1,3,0,13,8,6,11,9,12,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142484 : Forces 14 118 14 [1,3,0,0,8,6,11,9,12,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step102207 : Forces 14 118 13 [1,3,0,0,8,6,11,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step142481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142482⟩, step142483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102208 : Forces 14 118 13 [1,3,0,0,8,6,11,9,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59511 : Forces 14 118 12 [1,3,0,0,8,6,11,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step102204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102205⟩, step102206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102207⟩, True.intro⟩, step102208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102209 : Forces 14 118 13 [1,3,0,0,8,6,0,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step142485 : Forces 14 118 14 [1,3,12,0,8,6,0,9,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step142486 : Forces 14 118 14 [1,3,12,13,8,6,0,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185481 : Forces 14 118 18 [1,3,12,0,8,6,13,9,11,10,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185482 : Forces 14 118 18 [1,3,12,17,8,6,13,9,11,10,0,5,2] [] Required := by
  refine collision 2 6 6 10 43 ?_
  decide +kernel

theorem step185483 : Forces 14 118 18 [1,3,12,0,8,6,13,9,11,10,17,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step182317 : Forces 14 118 17 [1,3,12,0,8,6,13,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step185481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176242 : Forces 14 118 16 [1,3,12,0,8,6,13,9,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182317
  decide +kernel

theorem step165942 : Forces 14 118 15 [1,3,12,0,8,6,13,9,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176242
  decide +kernel

theorem step142487 : Forces 14 118 14 [1,3,12,0,8,6,13,9,11,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165942
  decide +kernel

theorem step142488 : Forces 14 118 14 [1,3,12,0,8,6,0,9,11,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102210 : Forces 14 118 13 [1,3,12,0,8,6,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step142485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142486⟩, True.intro⟩, True.intro⟩, step142487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102211 : Forces 14 118 13 [1,3,0,12,8,6,0,9,11,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step102212 : Forces 14 118 13 [1,3,0,0,8,6,12,9,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step142489 : Forces 14 118 14 [1,3,0,0,8,6,0,9,11,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step142490 : Forces 14 118 14 [1,3,13,0,8,6,0,9,11,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142491 : Forces 14 118 14 [1,3,0,13,8,6,0,9,11,10,12,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step142492 : Forces 14 118 14 [1,3,0,0,8,6,13,9,11,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step102213 : Forces 14 118 13 [1,3,0,0,8,6,0,9,11,10,12,5,2] [] Required := by
  refine splitGap ?_ step142489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142490⟩, step142491⟩, True.intro⟩, True.intro⟩, step142492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59512 : Forces 14 118 12 [1,3,0,0,8,6,0,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step102209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102210⟩, step102211⟩, True.intro⟩, True.intro⟩, step102212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102214 : Forces 14 118 13 [1,3,0,0,8,6,0,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step102215 : Forces 14 118 13 [1,3,12,0,8,6,0,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102216 : Forces 14 118 13 [1,3,0,12,8,6,0,9,0,10,11,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step102217 : Forces 14 118 13 [1,3,0,0,8,6,12,9,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step102218 : Forces 14 118 13 [1,3,0,0,8,6,0,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59513 : Forces 14 118 12 [1,3,0,0,8,6,0,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step102214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102215⟩, step102216⟩, True.intro⟩, True.intro⟩, step102217⟩, True.intro⟩, step102218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32034 : Forces 14 118 11 [1,3,0,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step59508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59509⟩, step59510⟩, True.intro⟩, True.intro⟩, step59511⟩, True.intro⟩, step59512⟩, True.intro⟩, step59513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59514 : Forces 14 118 12 [1,3,0,0,8,6,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step59515 : Forces 14 118 12 [1,3,11,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step102219 : Forces 14 118 13 [1,3,0,11,8,6,0,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102220 : Forces 14 118 13 [1,3,12,11,8,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step142493 : Forces 14 118 14 [1,3,0,11,8,6,12,9,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step142494 : Forces 14 118 14 [1,3,13,11,8,6,12,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182318 : Forces 14 118 17 [1,3,0,11,8,6,12,9,13,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182319 : Forces 14 118 17 [1,3,16,11,8,6,12,9,13,0,10,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step182320 : Forces 14 118 17 [1,3,0,11,8,6,12,9,13,16,10,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step176243 : Forces 14 118 16 [1,3,0,11,8,6,12,9,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step182318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182319⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165943 : Forces 14 118 15 [1,3,0,11,8,6,12,9,13,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176243
  decide +kernel

theorem step142495 : Forces 14 118 14 [1,3,0,11,8,6,12,9,13,0,10,5,2] [] Required := by
  refine advance 4 6 ?_ step165943
  decide +kernel

theorem step142496 : Forces 14 118 14 [1,3,0,11,8,6,12,9,0,13,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a5024318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step102221 : Forces 14 118 13 [1,3,0,11,8,6,12,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step142493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142495⟩, step142496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142497 : Forces 14 118 14 [1,3,0,11,8,6,0,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step142498 : Forces 14 118 14 [1,3,13,11,8,6,0,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142499 : Forces 14 118 14 [1,3,0,11,8,6,13,9,12,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step142500 : Forces 14 118 14 [1,3,0,11,8,6,0,9,12,13,10,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step102222 : Forces 14 118 13 [1,3,0,11,8,6,0,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step142497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142499⟩, True.intro⟩, True.intro⟩, step142500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142501 : Forces 14 118 14 [1,3,0,11,8,6,0,9,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142502 : Forces 14 118 14 [1,3,13,11,8,6,0,9,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142503 : Forces 14 118 14 [1,3,0,11,8,6,13,9,0,12,10,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step142504 : Forces 14 118 14 [1,3,0,11,8,6,0,9,13,12,10,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step102223 : Forces 14 118 13 [1,3,0,11,8,6,0,9,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step142501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142503⟩, True.intro⟩, step142504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59516 : Forces 14 118 12 [1,3,0,11,8,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step102219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102221⟩, True.intro⟩, step102222⟩, step102223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59517 : Forces 14 118 12 [1,3,0,0,8,6,11,9,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step102224 : Forces 14 118 13 [1,3,0,0,8,6,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step102225 : Forces 14 118 13 [1,3,12,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step102226 : Forces 14 118 13 [1,3,0,12,8,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142505 : Forces 14 118 14 [1,3,0,0,8,6,12,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step142506 : Forces 14 118 14 [1,3,13,0,8,6,12,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142507 : Forces 14 118 14 [1,3,0,13,8,6,12,9,11,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step142508 : Forces 14 118 14 [1,3,0,0,8,6,12,9,11,13,10,5,2] [] Required := by
  refine priced 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step102227 : Forces 14 118 13 [1,3,0,0,8,6,12,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step142505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142506⟩, step142507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142509 : Forces 14 118 14 [1,3,0,0,8,6,0,9,11,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step142510 : Forces 14 118 14 [1,3,13,0,8,6,0,9,11,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142511 : Forces 14 118 14 [1,3,0,13,8,6,0,9,11,12,10,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step142512 : Forces 14 118 14 [1,3,0,0,8,6,13,9,11,12,10,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step102228 : Forces 14 118 13 [1,3,0,0,8,6,0,9,11,12,10,5,2] [] Required := by
  refine splitGap ?_ step142509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142510⟩, step142511⟩, True.intro⟩, True.intro⟩, step142512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59518 : Forces 14 118 12 [1,3,0,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step102224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102225⟩, step102226⟩, True.intro⟩, True.intro⟩, step102227⟩, True.intro⟩, True.intro⟩, step102228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102229 : Forces 14 118 13 [1,3,0,0,8,6,0,9,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step102230 : Forces 14 118 13 [1,3,12,0,8,6,0,9,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step102231 : Forces 14 118 13 [1,3,0,12,8,6,0,9,0,11,10,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step102232 : Forces 14 118 13 [1,3,0,0,8,6,12,9,0,11,10,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step102233 : Forces 14 118 13 [1,3,0,0,8,6,0,9,12,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59519 : Forces 14 118 12 [1,3,0,0,8,6,0,9,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step102229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102230⟩, step102231⟩, True.intro⟩, True.intro⟩, step102232⟩, True.intro⟩, step102233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32035 : Forces 14 118 11 [1,3,0,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step59514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59515⟩, step59516⟩, True.intro⟩, True.intro⟩, step59517⟩, True.intro⟩, step59518⟩, step59519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17380 : Forces 14 118 10 [1,3,0,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32030⟩, step32031⟩, True.intro⟩, True.intro⟩, step32032⟩, True.intro⟩, step32033⟩, step32034⟩, step32035⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
