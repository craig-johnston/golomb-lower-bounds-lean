import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32421 : Forces 13 101 9 [1,3,7,0,0,5,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step32422 : Forces 13 101 9 [1,3,7,8,0,5,0,0,0,6,0,2] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8caaa92730f18a40c51852882942),(294,p 0xc98b5154d11ce61a2948),(1177,p 0xc98b5134d11ce61a2948),(294,p 0x62d64d3447398294a)] ?_
  decide +kernel

theorem step69196 : Forces 13 101 10 [1,3,7,0,8,5,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step69197 : Forces 13 101 10 [1,3,7,9,8,5,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step69198 : Forces 13 101 10 [1,3,7,0,8,5,9,0,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d4655290712830841478c41852082902),(1,p 0x3262d4655250710830841468a41852082902),(4,p 0x316b264210)] ?_
  decide +kernel

theorem step290325 : Forces 13 101 13 [1,3,7,0,8,5,0,9,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step290326 : Forces 13 101 13 [1,3,7,12,8,5,0,9,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step414414 : Forces 13 101 15 [1,3,7,0,8,5,12,9,0,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step414415 : Forces 13 101 15 [1,3,7,14,8,5,12,9,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step414416 : Forces 13 101 15 [1,3,7,0,8,5,12,9,14,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a078c41862083102),(3846,p 0x5ad6)] ?_
  decide +kernel

theorem step436516 : Forces 13 101 16 [1,3,7,0,8,5,12,9,0,6,14,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step436517 : Forces 13 101 16 [1,3,7,15,8,5,12,9,0,6,14,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step436518 : Forces 13 101 16 [1,3,7,0,8,5,12,9,15,6,14,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step414417 : Forces 13 101 15 [1,3,7,0,8,5,12,9,0,6,14,2] [] Required := by
  refine splitGap ?_ step436516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369562 : Forces 13 101 14 [1,3,7,0,8,5,12,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step414414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414416⟩, True.intro⟩, step414417⟩, True.intro⟩
  decide +kernel

theorem step290327 : Forces 13 101 13 [1,3,7,0,8,5,12,9,0,6,0,2] [] Required := by
  refine advance 4 6 ?_ step369562
  decide +kernel

theorem step414418 : Forces 13 101 15 [1,3,7,0,8,5,0,9,12,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step414419 : Forces 13 101 15 [1,3,7,14,8,5,0,9,12,6,0,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step414420 : Forces 13 101 15 [1,3,7,0,8,5,14,9,12,6,0,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step436519 : Forces 13 101 16 [1,3,7,0,8,5,0,9,12,6,14,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step436520 : Forces 13 101 16 [1,3,7,15,8,5,0,9,12,6,14,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step436521 : Forces 13 101 16 [1,3,7,0,8,5,15,9,12,6,14,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step414421 : Forces 13 101 15 [1,3,7,0,8,5,0,9,12,6,14,2] [] Required := by
  refine splitGap ?_ step436519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436520⟩, True.intro⟩, True.intro⟩, step436521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369563 : Forces 13 101 14 [1,3,7,0,8,5,0,9,12,6,0,2] [] Required := by
  refine splitGap ?_ step414418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step414419⟩, True.intro⟩, True.intro⟩, step414420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414421⟩, True.intro⟩
  decide +kernel

theorem step290328 : Forces 13 101 13 [1,3,7,0,8,5,0,9,12,6,0,2] [] Required := by
  refine advance 4 6 ?_ step369563
  decide +kernel

theorem step290329 : Forces 13 101 13 [1,3,7,0,8,5,0,9,0,6,12,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step200090 : Forces 13 101 12 [1,3,7,0,8,5,0,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step290325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290326⟩, True.intro⟩, True.intro⟩, step290327⟩, True.intro⟩, step290328⟩, True.intro⟩, step290329⟩, True.intro⟩
  decide +kernel

theorem step126086 : Forces 13 101 11 [1,3,7,0,8,5,0,9,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step200090
  decide +kernel

theorem step69199 : Forces 13 101 10 [1,3,7,0,8,5,0,9,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step126086
  decide +kernel

theorem step69200 : Forces 13 101 10 [1,3,7,0,8,5,0,0,9,6,0,2] [] Required := by
  refine priced 9998 [(588,p 0x3262d4316932a94730939478c41862083102),(588,p 0xc96b5113c73982108),(1765,p 0x62d644739c2108)] ?_
  decide +kernel

theorem step69201 : Forces 13 101 10 [1,3,7,0,8,5,0,0,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32423 : Forces 13 101 9 [1,3,7,0,8,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step69196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69197⟩, True.intro⟩, True.intro⟩, step69198⟩, step69199⟩, step69200⟩, True.intro⟩, step69201⟩, True.intro⟩
  decide +kernel

theorem step69202 : Forces 13 101 10 [1,3,7,0,0,5,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step69203 : Forces 13 101 10 [1,3,7,9,0,5,8,0,0,6,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d4655290714831120a40e51872883942),(833,p 0x64c5a8ca64a0e21061e3148),(1000,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step69204 : Forces 13 101 10 [1,3,7,0,9,5,8,0,0,6,0,2] [] Required := by
  refine priced 10004 [(313,p 0x3262d4655290712830841478e41862083102),(937,p 0x19316a2a990838841858841842082102),(937,p 0x62d65484202108),(2500,p 0x2d6b264210)] ?_
  decide +kernel

theorem step69205 : Forces 13 101 10 [1,3,7,0,0,5,8,9,0,6,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(1666,p 0x62d625291a2108)] ?_
  decide +kernel

theorem step290330 : Forces 13 101 13 [1,3,7,0,0,5,8,0,9,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step290331 : Forces 13 101 13 [1,3,7,12,0,5,8,0,9,6,0,2] [] Required := by
  refine priced 10002 [(286,p 0x19316a18b49729071483111ca40c51862883142),(571,p 0x3262d431692a4a0e21061e3148),(1143,p 0xc98b51321071a2948)] ?_
  decide +kernel

theorem step290332 : Forces 13 101 13 [1,3,7,0,12,5,8,0,9,6,0,2] [] Required := by
  refine priced 10005 [(556,p 0x19316a18b499290714830841478c41862083102),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step290333 : Forces 13 101 13 [1,3,7,0,0,5,8,12,9,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x64c5a862d231682278c41862083102),(893,p 0x3262d431691e58841842082102),(893,p 0x316b1a2108)] ?_
  decide +kernel

theorem step290334 : Forces 13 101 13 [1,3,7,0,0,5,8,0,9,6,12,2] [] Required := by
  refine priced 10001 [(1667,p 0x25081a48841842082102),(3333,p 0x25081a2108)] ?_
  decide +kernel

theorem step200091 : Forces 13 101 12 [1,3,7,0,0,5,8,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step290330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290331⟩, step290332⟩, True.intro⟩, True.intro⟩, step290333⟩, True.intro⟩, True.intro⟩, step290334⟩, True.intro⟩
  decide +kernel

theorem step126087 : Forces 13 101 11 [1,3,7,0,0,5,8,0,9,6,0,2] [] Required := by
  refine advance 0 3 ?_ step200091
  decide +kernel

theorem step69206 : Forces 13 101 10 [1,3,7,0,0,5,8,0,9,6,0,2] [] Required := by
  refine advance 1 3 ?_ step126087
  decide +kernel

theorem step69207 : Forces 13 101 10 [1,3,7,0,0,5,8,0,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32424 : Forces 13 101 9 [1,3,7,0,0,5,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step69202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69203⟩, step69204⟩, True.intro⟩, True.intro⟩, step69205⟩, step69206⟩, True.intro⟩, step69207⟩, True.intro⟩
  decide +kernel

theorem step69208 : Forces 13 101 10 [1,3,7,0,0,5,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step69209 : Forces 13 101 10 [1,3,7,9,0,5,0,8,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step290335 : Forces 13 101 13 [1,3,7,0,9,5,0,8,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step290336 : Forces 13 101 13 [1,3,7,12,9,5,0,8,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step369564 : Forces 13 101 14 [1,3,7,0,9,5,12,8,0,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step369565 : Forces 13 101 14 [1,3,7,13,9,5,12,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step436522 : Forces 13 101 16 [1,3,7,0,9,5,12,8,13,6,0,2] [15] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step436523 : Forces 13 101 16 [1,3,7,15,9,5,12,8,13,6,0,2] [] Required := by
  refine collision 1 6 6 10 39 ?_
  decide +kernel

theorem step436524 : Forces 13 101 16 [1,3,7,0,9,5,12,8,13,6,15,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step414422 : Forces 13 101 15 [1,3,7,0,9,5,12,8,13,6,0,2] [] Required := by
  refine splitGap ?_ step436522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436524⟩, True.intro⟩
  decide +kernel

theorem step369566 : Forces 13 101 14 [1,3,7,0,9,5,12,8,13,6,0,2] [] Required := by
  refine advance 4 6 ?_ step414422
  decide +kernel

theorem step445963 : Forces 13 101 17 [1,3,7,0,9,5,12,8,0,6,13,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445964 : Forces 13 101 17 [1,3,7,16,9,5,12,8,0,6,13,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step450605 : Forces 13 101 19 [1,3,7,0,9,5,12,8,16,6,13,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450606 : Forces 13 101 19 [1,3,7,18,9,5,12,8,16,6,13,2] [] Required := by
  refine collision 1 5 8 12 37 ?_
  decide +kernel

theorem step449642 : Forces 13 101 18 [1,3,7,0,9,5,12,8,16,6,13,2] [] Required := by
  refine splitGap ?_ step450605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445965 : Forces 13 101 17 [1,3,7,0,9,5,12,8,16,6,13,2] [] Required := by
  refine advance 5 7 ?_ step449642
  decide +kernel

theorem step436525 : Forces 13 101 16 [1,3,7,0,9,5,12,8,0,6,13,2] [] Required := by
  refine splitGap ?_ step445963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414423 : Forces 13 101 15 [1,3,7,0,9,5,12,8,0,6,13,2] [] Required := by
  refine advance 10 12 ?_ step436525
  decide +kernel

theorem step369567 : Forces 13 101 14 [1,3,7,0,9,5,12,8,0,6,13,2] [] Required := by
  refine advance 4 6 ?_ step414423
  decide +kernel

theorem step290337 : Forces 13 101 13 [1,3,7,0,9,5,12,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step369564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369566⟩, True.intro⟩, step369567⟩, True.intro⟩
  decide +kernel

theorem step369568 : Forces 13 101 14 [1,3,7,0,9,5,0,8,12,6,0,2] [13] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0992730839478a41852082902),(1,p 0xc98b50c5a4990730739468841842082102),(1,p 0x3262d44473982908)] ?_
  decide +kernel

theorem step369569 : Forces 13 101 14 [1,3,7,13,9,5,0,8,12,6,0,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step369570 : Forces 13 101 14 [1,3,7,0,9,5,13,8,12,6,0,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step445966 : Forces 13 101 17 [1,3,7,0,9,5,0,8,12,6,13,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step445967 : Forces 13 101 17 [1,3,7,16,9,5,0,8,12,6,13,2] [] Required := by
  refine collision 0 6 7 12 41 ?_
  decide +kernel

theorem step445968 : Forces 13 101 17 [1,3,7,0,9,5,16,8,12,6,13,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step436526 : Forces 13 101 16 [1,3,7,0,9,5,0,8,12,6,13,2] [] Required := by
  refine splitGap ?_ step445966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445967⟩, True.intro⟩, True.intro⟩, step445968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414424 : Forces 13 101 15 [1,3,7,0,9,5,0,8,12,6,13,2] [] Required := by
  refine advance 10 12 ?_ step436526
  decide +kernel

theorem step369571 : Forces 13 101 14 [1,3,7,0,9,5,0,8,12,6,13,2] [] Required := by
  refine advance 4 6 ?_ step414424
  decide +kernel

theorem step290338 : Forces 13 101 13 [1,3,7,0,9,5,0,8,12,6,0,2] [] Required := by
  refine splitGap ?_ step369568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step369569⟩, True.intro⟩, True.intro⟩, step369570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369571⟩, True.intro⟩
  decide +kernel

theorem step290339 : Forces 13 101 13 [1,3,7,0,9,5,0,8,0,6,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step200092 : Forces 13 101 12 [1,3,7,0,9,5,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step290335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step290336⟩, True.intro⟩, True.intro⟩, step290337⟩, True.intro⟩, step290338⟩, True.intro⟩, step290339⟩, True.intro⟩
  decide +kernel

theorem step126088 : Forces 13 101 11 [1,3,7,0,9,5,0,8,0,6,0,2] [] Required := by
  refine advance 0 3 ?_ step200092
  decide +kernel

theorem step69210 : Forces 13 101 10 [1,3,7,0,9,5,0,8,0,6,0,2] [] Required := by
  refine advance 1 3 ?_ step126088
  decide +kernel

theorem step69211 : Forces 13 101 10 [1,3,7,0,0,5,9,8,0,6,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(1666,p 0x62d625291a2108)] ?_
  decide +kernel

theorem step69212 : Forces 13 101 10 [1,3,7,0,0,5,0,8,9,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69213 : Forces 13 101 10 [1,3,7,0,0,5,0,8,0,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32425 : Forces 13 101 9 [1,3,7,0,0,5,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step69208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69209⟩, step69210⟩, True.intro⟩, step69211⟩, True.intro⟩, step69212⟩, True.intro⟩, step69213⟩, True.intro⟩
  decide +kernel

theorem step69214 : Forces 13 101 10 [1,3,7,0,0,5,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62278a41852082902),(1,p 0x64c5a862d24d320e61e68841842082102),(1,p 0x3262d44d11ce61a2908)] ?_
  decide +kernel

theorem step69215 : Forces 13 101 10 [1,3,7,9,0,5,0,0,8,6,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step69216 : Forces 13 101 10 [1,3,7,0,9,5,0,0,8,6,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69217 : Forces 13 101 10 [1,3,7,0,0,5,9,0,8,6,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step69218 : Forces 13 101 10 [1,3,7,0,0,5,0,9,8,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69219 : Forces 13 101 10 [1,3,7,0,0,5,0,0,8,6,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step32426 : Forces 13 101 9 [1,3,7,0,0,5,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step69214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69215⟩, step69216⟩, True.intro⟩, step69217⟩, step69218⟩, True.intro⟩, True.intro⟩, step69219⟩, True.intro⟩
  decide +kernel

theorem step32427 : Forces 13 101 9 [1,3,7,0,0,5,0,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14492 : Forces 13 101 8 [1,3,7,0,0,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32422⟩, step32423⟩, True.intro⟩, step32424⟩, step32425⟩, step32426⟩, True.intro⟩, step32427⟩, True.intro⟩
  decide +kernel

theorem step32428 : Forces 13 101 9 [1,3,0,7,0,5,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32429 : Forces 13 101 9 [1,3,8,7,0,5,0,0,0,6,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step69220 : Forces 13 101 10 [1,3,0,7,8,5,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step69221 : Forces 13 101 10 [1,3,9,7,8,5,0,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step126089 : Forces 13 101 11 [1,3,0,7,8,5,9,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126090 : Forces 13 101 11 [1,3,10,7,8,5,9,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step126091 : Forces 13 101 11 [1,3,0,7,8,5,9,10,0,6,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step200093 : Forces 13 101 12 [1,3,0,7,8,5,9,0,10,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step200094 : Forces 13 101 12 [1,3,11,7,8,5,9,0,10,6,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step200095 : Forces 13 101 12 [1,3,0,7,8,5,9,11,10,6,0,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step200096 : Forces 13 101 12 [1,3,0,7,8,5,9,0,10,6,11,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step126092 : Forces 13 101 11 [1,3,0,7,8,5,9,0,10,6,0,2] [] Required := by
  refine splitGap ?_ step200093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200095⟩, True.intro⟩, True.intro⟩, step200096⟩, True.intro⟩
  decide +kernel

theorem step200097 : Forces 13 101 12 [1,3,0,7,8,5,9,0,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step200098 : Forces 13 101 12 [1,3,11,7,8,5,9,0,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step200099 : Forces 13 101 12 [1,3,0,7,8,5,9,11,0,6,10,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step200100 : Forces 13 101 12 [1,3,0,7,8,5,9,0,11,6,10,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step126093 : Forces 13 101 11 [1,3,0,7,8,5,9,0,0,6,10,2] [] Required := by
  refine splitGap ?_ step200097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200099⟩, step200100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69222 : Forces 13 101 10 [1,3,0,7,8,5,9,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step126089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126091⟩, step126092⟩, True.intro⟩, step126093⟩, True.intro⟩
  decide +kernel

theorem step126094 : Forces 13 101 11 [1,3,0,7,8,5,0,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126095 : Forces 13 101 11 [1,3,10,7,8,5,0,9,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step126096 : Forces 13 101 11 [1,3,0,7,8,5,10,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step126097 : Forces 13 101 11 [1,3,0,7,8,5,0,9,10,6,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step200101 : Forces 13 101 12 [1,3,0,7,8,5,0,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step200102 : Forces 13 101 12 [1,3,11,7,8,5,0,9,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step200103 : Forces 13 101 12 [1,3,0,7,8,5,11,9,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step200104 : Forces 13 101 12 [1,3,0,7,8,5,0,9,11,6,10,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step126098 : Forces 13 101 11 [1,3,0,7,8,5,0,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step200101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200103⟩, True.intro⟩, step200104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69223 : Forces 13 101 10 [1,3,0,7,8,5,0,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step126094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126096⟩, True.intro⟩, step126097⟩, True.intro⟩, step126098⟩, True.intro⟩
  decide +kernel

theorem step69224 : Forces 13 101 10 [1,3,0,7,8,5,0,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step69225 : Forces 13 101 10 [1,3,0,7,8,5,0,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step32430 : Forces 13 101 9 [1,3,0,7,8,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step69220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69222⟩, step69223⟩, step69224⟩, True.intro⟩, step69225⟩, True.intro⟩
  decide +kernel

theorem step69226 : Forces 13 101 10 [1,3,0,7,0,5,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step69227 : Forces 13 101 10 [1,3,9,7,0,5,8,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step126099 : Forces 13 101 11 [1,3,0,7,9,5,8,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step126100 : Forces 13 101 11 [1,3,10,7,9,5,8,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step200105 : Forces 13 101 12 [1,3,0,7,9,5,8,10,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step200106 : Forces 13 101 12 [1,3,11,7,9,5,8,10,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step200107 : Forces 13 101 12 [1,3,0,7,9,5,8,10,11,6,0,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step200108 : Forces 13 101 12 [1,3,0,7,9,5,8,10,0,6,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step126101 : Forces 13 101 11 [1,3,0,7,9,5,8,10,0,6,0,2] [] Required := by
  refine splitGap ?_ step200105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200107⟩, True.intro⟩, step200108⟩, True.intro⟩
  decide +kernel

theorem step126102 : Forces 13 101 11 [1,3,0,7,9,5,8,0,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step126103 : Forces 13 101 11 [1,3,0,7,9,5,8,0,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step69228 : Forces 13 101 10 [1,3,0,7,9,5,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step126099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126101⟩, step126102⟩, True.intro⟩, step126103⟩, True.intro⟩
  decide +kernel

theorem step126104 : Forces 13 101 11 [1,3,0,7,0,5,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126105 : Forces 13 101 11 [1,3,10,7,0,5,8,9,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step126106 : Forces 13 101 11 [1,3,0,7,10,5,8,9,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step126107 : Forces 13 101 11 [1,3,0,7,0,5,8,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step200109 : Forces 13 101 12 [1,3,0,7,0,5,8,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step200110 : Forces 13 101 12 [1,3,11,7,0,5,8,9,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step200111 : Forces 13 101 12 [1,3,0,7,11,5,8,9,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step200112 : Forces 13 101 12 [1,3,0,7,0,5,8,9,11,6,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step126108 : Forces 13 101 11 [1,3,0,7,0,5,8,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step200109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200110⟩, True.intro⟩, step200111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69229 : Forces 13 101 10 [1,3,0,7,0,5,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step126104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126105⟩, True.intro⟩, step126106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126107⟩, True.intro⟩, step126108⟩, True.intro⟩
  decide +kernel

theorem step69230 : Forces 13 101 10 [1,3,0,7,0,5,8,0,9,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step126109 : Forces 13 101 11 [1,3,0,7,0,5,8,0,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step126110 : Forces 13 101 11 [1,3,10,7,0,5,8,0,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step126111 : Forces 13 101 11 [1,3,0,7,10,5,8,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step290340 : Forces 13 101 13 [1,3,0,7,0,5,8,10,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step290341 : Forces 13 101 13 [1,3,12,7,0,5,8,10,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290342 : Forces 13 101 13 [1,3,0,7,12,5,8,10,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290343 : Forces 13 101 13 [1,3,0,7,0,5,8,10,12,6,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step200113 : Forces 13 101 12 [1,3,0,7,0,5,8,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step290340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290341⟩, True.intro⟩, step290342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step290343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126112 : Forces 13 101 11 [1,3,0,7,0,5,8,10,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step200113
  decide +kernel

theorem step290344 : Forces 13 101 13 [1,3,0,7,0,5,8,0,10,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step290345 : Forces 13 101 13 [1,3,12,7,0,5,8,0,10,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290346 : Forces 13 101 13 [1,3,0,7,12,5,8,0,10,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290347 : Forces 13 101 13 [1,3,0,7,0,5,8,12,10,6,9,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step200114 : Forces 13 101 12 [1,3,0,7,0,5,8,0,10,6,9,2] [] Required := by
  refine splitGap ?_ step290344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290345⟩, True.intro⟩, step290346⟩, True.intro⟩, True.intro⟩, step290347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126113 : Forces 13 101 11 [1,3,0,7,0,5,8,0,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step200114
  decide +kernel

theorem step69231 : Forces 13 101 10 [1,3,0,7,0,5,8,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step126109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126110⟩, True.intro⟩, step126111⟩, True.intro⟩, True.intro⟩, step126112⟩, step126113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32431 : Forces 13 101 9 [1,3,0,7,0,5,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step69226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69227⟩, True.intro⟩, step69228⟩, True.intro⟩, True.intro⟩, step69229⟩, step69230⟩, True.intro⟩, step69231⟩, True.intro⟩
  decide +kernel

theorem step69232 : Forces 13 101 10 [1,3,0,7,0,5,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69233 : Forces 13 101 10 [1,3,9,7,0,5,0,8,0,6,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step126114 : Forces 13 101 11 [1,3,0,7,9,5,0,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126115 : Forces 13 101 11 [1,3,10,7,9,5,0,8,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step126116 : Forces 13 101 11 [1,3,0,7,9,5,10,8,0,6,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step126117 : Forces 13 101 11 [1,3,0,7,9,5,0,8,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step126118 : Forces 13 101 11 [1,3,0,7,9,5,0,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step69234 : Forces 13 101 10 [1,3,0,7,9,5,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step126114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126116⟩, True.intro⟩, step126117⟩, True.intro⟩, step126118⟩, True.intro⟩
  decide +kernel

theorem step126119 : Forces 13 101 11 [1,3,0,7,0,5,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step126120 : Forces 13 101 11 [1,3,10,7,0,5,9,8,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step126121 : Forces 13 101 11 [1,3,0,7,10,5,9,8,0,6,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step126122 : Forces 13 101 11 [1,3,0,7,0,5,9,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step200115 : Forces 13 101 12 [1,3,0,7,0,5,9,8,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step200116 : Forces 13 101 12 [1,3,11,7,0,5,9,8,0,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step200117 : Forces 13 101 12 [1,3,0,7,11,5,9,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step200118 : Forces 13 101 12 [1,3,0,7,0,5,9,8,11,6,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step126123 : Forces 13 101 11 [1,3,0,7,0,5,9,8,0,6,10,2] [] Required := by
  refine splitGap ?_ step200115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200116⟩, True.intro⟩, step200117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step200118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69235 : Forces 13 101 10 [1,3,0,7,0,5,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step126119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126120⟩, True.intro⟩, step126121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126122⟩, True.intro⟩, step126123⟩, True.intro⟩
  decide +kernel

theorem step126124 : Forces 13 101 11 [1,3,0,7,0,5,0,8,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126125 : Forces 13 101 11 [1,3,10,7,0,5,0,8,9,6,0,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step126126 : Forces 13 101 11 [1,3,0,7,10,5,0,8,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step126127 : Forces 13 101 11 [1,3,0,7,0,5,10,8,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step200119 : Forces 13 101 12 [1,3,0,7,0,5,0,8,9,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200120 : Forces 13 101 12 [1,3,11,7,0,5,0,8,9,6,10,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step200121 : Forces 13 101 12 [1,3,0,7,11,5,0,8,9,6,10,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step200122 : Forces 13 101 12 [1,3,0,7,0,5,11,8,9,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step126128 : Forces 13 101 11 [1,3,0,7,0,5,0,8,9,6,10,2] [] Required := by
  refine splitGap ?_ step200119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200120⟩, True.intro⟩, step200121⟩, True.intro⟩, step200122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69236 : Forces 13 101 10 [1,3,0,7,0,5,0,8,9,6,0,2] [] Required := by
  refine splitGap ?_ step126124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126125⟩, True.intro⟩, step126126⟩, True.intro⟩, step126127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126128⟩, True.intro⟩
  decide +kernel

theorem step126129 : Forces 13 101 11 [1,3,0,7,0,5,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126130 : Forces 13 101 11 [1,3,10,7,0,5,0,8,0,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step126131 : Forces 13 101 11 [1,3,0,7,10,5,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step126132 : Forces 13 101 11 [1,3,0,7,0,5,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step290348 : Forces 13 101 13 [1,3,0,7,0,5,0,8,10,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290349 : Forces 13 101 13 [1,3,12,7,0,5,0,8,10,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step290350 : Forces 13 101 13 [1,3,0,7,12,5,0,8,10,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step290351 : Forces 13 101 13 [1,3,0,7,0,5,12,8,10,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step200123 : Forces 13 101 12 [1,3,0,7,0,5,0,8,10,6,9,2] [] Required := by
  refine splitGap ?_ step290348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290349⟩, True.intro⟩, step290350⟩, True.intro⟩, step290351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126133 : Forces 13 101 11 [1,3,0,7,0,5,0,8,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step200123
  decide +kernel

theorem step69237 : Forces 13 101 10 [1,3,0,7,0,5,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step126129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126130⟩, True.intro⟩, step126131⟩, True.intro⟩, step126132⟩, True.intro⟩, step126133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32432 : Forces 13 101 9 [1,3,0,7,0,5,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step69232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69233⟩, True.intro⟩, step69234⟩, True.intro⟩, step69235⟩, True.intro⟩, step69236⟩, True.intro⟩, step69237⟩, True.intro⟩
  decide +kernel

theorem step69238 : Forces 13 101 10 [1,3,0,7,0,5,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69239 : Forces 13 101 10 [1,3,9,7,0,5,0,0,8,6,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step69240 : Forces 13 101 10 [1,3,0,7,9,5,0,0,8,6,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step69241 : Forces 13 101 10 [1,3,0,7,0,5,9,0,8,6,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step126134 : Forces 13 101 11 [1,3,0,7,0,5,0,9,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126135 : Forces 13 101 11 [1,3,10,7,0,5,0,9,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step126136 : Forces 13 101 11 [1,3,0,7,10,5,0,9,8,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step126137 : Forces 13 101 11 [1,3,0,7,0,5,10,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step126138 : Forces 13 101 11 [1,3,0,7,0,5,0,9,8,6,10,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step69242 : Forces 13 101 10 [1,3,0,7,0,5,0,9,8,6,0,2] [] Required := by
  refine splitGap ?_ step126134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126135⟩, True.intro⟩, step126136⟩, True.intro⟩, step126137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126138⟩, True.intro⟩
  decide +kernel

theorem step126139 : Forces 13 101 11 [1,3,0,7,0,5,0,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step126140 : Forces 13 101 11 [1,3,10,7,0,5,0,0,8,6,9,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step126141 : Forces 13 101 11 [1,3,0,7,10,5,0,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step126142 : Forces 13 101 11 [1,3,0,7,0,5,10,0,8,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step126143 : Forces 13 101 11 [1,3,0,7,0,5,0,10,8,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step69243 : Forces 13 101 10 [1,3,0,7,0,5,0,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step126139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126140⟩, True.intro⟩, step126141⟩, True.intro⟩, step126142⟩, step126143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32433 : Forces 13 101 9 [1,3,0,7,0,5,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step69238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69239⟩, True.intro⟩, step69240⟩, True.intro⟩, step69241⟩, step69242⟩, True.intro⟩, True.intro⟩, step69243⟩, True.intro⟩
  decide +kernel

theorem step69244 : Forces 13 101 10 [1,3,0,7,0,5,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69245 : Forces 13 101 10 [1,3,9,7,0,5,0,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step69246 : Forces 13 101 10 [1,3,0,7,9,5,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step69247 : Forces 13 101 10 [1,3,0,7,0,5,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step200124 : Forces 13 101 12 [1,3,0,7,0,5,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200125 : Forces 13 101 12 [1,3,11,7,0,5,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step200126 : Forces 13 101 12 [1,3,0,7,11,5,0,9,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step200127 : Forces 13 101 12 [1,3,0,7,0,5,11,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step290352 : Forces 13 101 13 [1,3,0,7,0,5,0,9,11,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290353 : Forces 13 101 13 [1,3,12,7,0,5,0,9,11,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step290354 : Forces 13 101 13 [1,3,0,7,12,5,0,9,11,6,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step290355 : Forces 13 101 13 [1,3,0,7,0,5,12,9,11,6,8,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step200128 : Forces 13 101 12 [1,3,0,7,0,5,0,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step290352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290353⟩, True.intro⟩, step290354⟩, True.intro⟩, step290355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126144 : Forces 13 101 11 [1,3,0,7,0,5,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step200124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200125⟩, True.intro⟩, step200126⟩, True.intro⟩, step200127⟩, True.intro⟩, step200128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69248 : Forces 13 101 10 [1,3,0,7,0,5,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step126144
  decide +kernel

theorem step200129 : Forces 13 101 12 [1,3,0,7,0,5,0,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step200130 : Forces 13 101 12 [1,3,11,7,0,5,0,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step200131 : Forces 13 101 12 [1,3,0,7,11,5,0,0,9,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step200132 : Forces 13 101 12 [1,3,0,7,0,5,11,0,9,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step290356 : Forces 13 101 13 [1,3,0,7,0,5,0,11,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step290357 : Forces 13 101 13 [1,3,12,7,0,5,0,11,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step369572 : Forces 13 101 14 [1,3,0,7,12,5,0,11,9,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step369573 : Forces 13 101 14 [1,3,13,7,12,5,0,11,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step369574 : Forces 13 101 14 [1,3,0,7,12,5,13,11,9,6,8,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step290358 : Forces 13 101 13 [1,3,0,7,12,5,0,11,9,6,8,2] [] Required := by
  refine splitGap ?_ step369572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step369573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step369574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step290359 : Forces 13 101 13 [1,3,0,7,0,5,12,11,9,6,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step200133 : Forces 13 101 12 [1,3,0,7,0,5,0,11,9,6,8,2] [] Required := by
  refine splitGap ?_ step290356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step290357⟩, True.intro⟩, step290358⟩, True.intro⟩, step290359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126145 : Forces 13 101 11 [1,3,0,7,0,5,0,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step200129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step200130⟩, True.intro⟩, step200131⟩, True.intro⟩, step200132⟩, step200133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69249 : Forces 13 101 10 [1,3,0,7,0,5,0,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step126145
  decide +kernel

theorem step32434 : Forces 13 101 9 [1,3,0,7,0,5,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step69244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69245⟩, True.intro⟩, step69246⟩, True.intro⟩, step69247⟩, step69248⟩, step69249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14493 : Forces 13 101 8 [1,3,0,7,0,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step32428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32429⟩, True.intro⟩, step32430⟩, True.intro⟩, step32431⟩, step32432⟩, step32433⟩, True.intro⟩, step32434⟩, True.intro⟩
  decide +kernel

end Pure13L101
