import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10894 : Forces 14 118 9 [1,0,6,0,4,0,0,0,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f1883162882),(2,p 0x1b356a2aaa688e628d1083122082),(2,p 0xd5ac9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38128 : Forces 14 118 11 [1,8,6,0,4,0,0,0,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step38129 : Forces 14 118 11 [1,8,6,10,4,0,0,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step38130 : Forces 14 118 11 [1,8,6,0,4,10,0,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step72132 : Forces 14 118 12 [1,8,6,0,4,0,10,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72133 : Forces 14 118 12 [1,8,6,11,4,0,10,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step72134 : Forces 14 118 12 [1,8,6,0,4,11,10,0,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119191 : Forces 14 118 13 [1,8,6,0,4,0,10,11,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119192 : Forces 14 118 13 [1,8,6,12,4,0,10,11,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step153460 : Forces 14 118 14 [1,8,6,0,4,12,10,11,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153461 : Forces 14 118 14 [1,8,6,13,4,12,10,11,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step185963 : Forces 14 118 18 [1,8,6,0,4,12,10,11,13,7,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185964 : Forces 14 118 18 [1,8,6,17,4,12,10,11,13,7,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step185965 : Forces 14 118 18 [1,8,6,0,4,12,10,11,13,7,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183949 : Forces 14 118 17 [1,8,6,0,4,12,10,11,13,7,0,3,2] [] Required := by
  refine splitGap ?_ step185963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178899 : Forces 14 118 16 [1,8,6,0,4,12,10,11,13,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183949
  decide +kernel

theorem step170077 : Forces 14 118 15 [1,8,6,0,4,12,10,11,13,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178899
  decide +kernel

theorem step153462 : Forces 14 118 14 [1,8,6,0,4,12,10,11,13,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170077
  decide +kernel

theorem step153463 : Forces 14 118 14 [1,8,6,0,4,12,10,11,0,7,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119193 : Forces 14 118 13 [1,8,6,0,4,12,10,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step153460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153462⟩, True.intro⟩, step153463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153464 : Forces 14 118 14 [1,8,6,0,4,0,10,11,12,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153465 : Forces 14 118 14 [1,8,6,13,4,0,10,11,12,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step153466 : Forces 14 118 14 [1,8,6,0,4,13,10,11,12,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153467 : Forces 14 118 14 [1,8,6,0,4,0,10,11,12,7,13,3,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step119194 : Forces 14 118 13 [1,8,6,0,4,0,10,11,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step153464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153465⟩, True.intro⟩, step153466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119195 : Forces 14 118 13 [1,8,6,0,4,0,10,11,0,7,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72135 : Forces 14 118 12 [1,8,6,0,4,0,10,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119192⟩, True.intro⟩, step119193⟩, True.intro⟩, True.intro⟩, step119194⟩, True.intro⟩, step119195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119196 : Forces 14 118 13 [1,8,6,0,4,0,10,0,11,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119197 : Forces 14 118 13 [1,8,6,12,4,0,10,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step153468 : Forces 14 118 14 [1,8,6,0,4,12,10,0,11,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153469 : Forces 14 118 14 [1,8,6,13,4,12,10,0,11,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step185966 : Forces 14 118 18 [1,8,6,0,4,12,10,13,11,7,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185967 : Forces 14 118 18 [1,8,6,17,4,12,10,13,11,7,0,3,2] [] Required := by
  refine collision 1 4 7 10 31 ?_
  decide +kernel

theorem step185968 : Forces 14 118 18 [1,8,6,0,4,12,10,13,11,7,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183950 : Forces 14 118 17 [1,8,6,0,4,12,10,13,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step185966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178900 : Forces 14 118 16 [1,8,6,0,4,12,10,13,11,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183950
  decide +kernel

theorem step170078 : Forces 14 118 15 [1,8,6,0,4,12,10,13,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178900
  decide +kernel

theorem step153470 : Forces 14 118 14 [1,8,6,0,4,12,10,13,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170078
  decide +kernel

theorem step153471 : Forces 14 118 14 [1,8,6,0,4,12,10,0,11,7,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step119198 : Forces 14 118 13 [1,8,6,0,4,12,10,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step153468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153470⟩, True.intro⟩, True.intro⟩, step153471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119199 : Forces 14 118 13 [1,8,6,0,4,0,10,12,11,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902)] ?_
  decide +kernel

theorem step119200 : Forces 14 118 13 [1,8,6,0,4,0,10,0,11,7,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72136 : Forces 14 118 12 [1,8,6,0,4,0,10,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step119196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119197⟩, True.intro⟩, step119198⟩, True.intro⟩, step119199⟩, True.intro⟩, True.intro⟩, step119200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72137 : Forces 14 118 12 [1,8,6,0,4,0,10,0,0,7,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38131 : Forces 14 118 11 [1,8,6,0,4,0,10,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72133⟩, True.intro⟩, step72134⟩, True.intro⟩, step72135⟩, step72136⟩, True.intro⟩, step72137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72138 : Forces 14 118 12 [1,8,6,0,4,0,0,10,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72139 : Forces 14 118 12 [1,8,6,11,4,0,0,10,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step72140 : Forces 14 118 12 [1,8,6,0,4,11,0,10,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119201 : Forces 14 118 13 [1,8,6,0,4,0,11,10,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119202 : Forces 14 118 13 [1,8,6,12,4,0,11,10,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step153472 : Forces 14 118 14 [1,8,6,0,4,12,11,10,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153473 : Forces 14 118 14 [1,8,6,13,4,12,11,10,0,7,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step153474 : Forces 14 118 14 [1,8,6,0,4,12,11,10,13,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step153475 : Forces 14 118 14 [1,8,6,0,4,12,11,10,0,7,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119203 : Forces 14 118 13 [1,8,6,0,4,12,11,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step153472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153474⟩, True.intro⟩, step153475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153476 : Forces 14 118 14 [1,8,6,0,4,0,11,10,12,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153477 : Forces 14 118 14 [1,8,6,13,4,0,11,10,12,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step183951 : Forces 14 118 17 [1,8,6,0,4,13,11,10,12,7,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183952 : Forces 14 118 17 [1,8,6,16,4,13,11,10,12,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step183953 : Forces 14 118 17 [1,8,6,0,4,13,11,10,12,7,16,3,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step178901 : Forces 14 118 16 [1,8,6,0,4,13,11,10,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step183951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170079 : Forces 14 118 15 [1,8,6,0,4,13,11,10,12,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178901
  decide +kernel

theorem step153478 : Forces 14 118 14 [1,8,6,0,4,13,11,10,12,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170079
  decide +kernel

theorem step153479 : Forces 14 118 14 [1,8,6,0,4,0,11,10,12,7,13,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step119204 : Forces 14 118 13 [1,8,6,0,4,0,11,10,12,7,0,3,2] [] Required := by
  refine splitGap ?_ step153476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153477⟩, True.intro⟩, step153478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119205 : Forces 14 118 13 [1,8,6,0,4,0,11,10,0,7,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72141 : Forces 14 118 12 [1,8,6,0,4,0,11,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119202⟩, True.intro⟩, step119203⟩, True.intro⟩, True.intro⟩, step119204⟩, True.intro⟩, step119205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72142 : Forces 14 118 12 [1,8,6,0,4,0,0,10,11,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41544831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step72143 : Forces 14 118 12 [1,8,6,0,4,0,0,10,0,7,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38132 : Forces 14 118 11 [1,8,6,0,4,0,0,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72139⟩, True.intro⟩, step72140⟩, step72141⟩, True.intro⟩, step72142⟩, True.intro⟩, step72143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38133 : Forces 14 118 11 [1,8,6,0,4,0,0,0,10,7,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25d54c831478c41852082902),(1,p 0x6cd5a86ad255544831468a41852082902),(1,p 0x2d6b2279a318a),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step38134 : Forces 14 118 11 [1,8,6,0,4,0,0,0,0,7,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20510 : Forces 14 118 10 [1,8,6,0,4,0,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step38128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38129⟩, True.intro⟩, step38130⟩, step38131⟩, step38132⟩, step38133⟩, True.intro⟩, step38134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10895 : Forces 14 118 9 [1,8,6,0,4,0,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20510
  decide +kernel

theorem step10896 : Forces 14 118 9 [1,0,6,8,4,0,0,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398818c3162882),(2,p 0x6cd5a8aaa9a2398a18c4122082),(2,p 0x6ad64d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20511 : Forces 14 118 10 [1,0,6,0,4,8,0,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72144 : Forces 14 118 12 [1,9,6,0,4,8,0,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step72145 : Forces 14 118 12 [1,9,6,11,4,8,0,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72146 : Forces 14 118 12 [1,9,6,0,4,8,11,0,0,7,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366ad46d5290712830841478c41852082902),(513,p 0x6cd5a8aa6420e2106162106),(769,p 0x264210),(257,p 0x4210)] ?_
  decide +kernel

theorem step153480 : Forces 14 118 14 [1,9,6,0,4,8,0,11,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153481 : Forces 14 118 14 [1,9,6,13,4,8,0,11,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step170080 : Forces 14 118 15 [1,9,6,0,4,8,13,11,0,7,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170081 : Forces 14 118 15 [1,9,6,14,4,8,13,11,0,7,0,3,2] [] Required := by
  refine collision 2 5 6 8 24 ?_
  decide +kernel

theorem step170082 : Forces 14 118 15 [1,9,6,0,4,8,13,11,14,7,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step170083 : Forces 14 118 15 [1,9,6,0,4,8,13,11,0,7,14,3,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step153482 : Forces 14 118 14 [1,9,6,0,4,8,13,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step170080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170082⟩, True.intro⟩, step170083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153483 : Forces 14 118 14 [1,9,6,0,4,8,0,11,13,7,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48d5a0a94730939478c41862083102),(385,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step153484 : Forces 14 118 14 [1,9,6,0,4,8,0,11,0,7,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step119206 : Forces 14 118 13 [1,9,6,0,4,8,0,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step153480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153481⟩, True.intro⟩, True.intro⟩, step153482⟩, True.intro⟩, step153483⟩, True.intro⟩, step153484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72147 : Forces 14 118 12 [1,9,6,0,4,8,0,11,0,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step119206
  decide +kernel

theorem step72148 : Forces 14 118 12 [1,9,6,0,4,8,0,0,11,7,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692ea92730939478c41862083102),(277,p 0x366ad435692a990730839468c41852082902),(1945,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step72149 : Forces 14 118 12 [1,9,6,0,4,8,0,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38135 : Forces 14 118 11 [1,9,6,0,4,8,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72145⟩, True.intro⟩, True.intro⟩, step72146⟩, step72147⟩, step72148⟩, True.intro⟩, step72149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20512 : Forces 14 118 10 [1,9,6,0,4,8,0,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38135
  decide +kernel

theorem step20513 : Forces 14 118 10 [1,0,6,9,4,8,0,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46d754939841ca1ce4162882),(2,p 0x1b356a2aaa641cc1ce5122082),(2,p 0x1ab5934d11ce60e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20514 : Forces 14 118 10 [1,0,6,0,4,8,9,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20515 : Forces 14 118 10 [1,0,6,0,4,8,0,9,0,7,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20516 : Forces 14 118 10 [1,0,6,0,4,8,0,0,9,7,0,3,2] [] Required := by
  refine priced 9996 [(156,p 0x6cd5a86ad26d528e614728f1c831a3082),(781,p 0x6cd5a86ad255524e610728d1883162882),(157,p 0x6ad64cf1ce60e1882),(156,p 0x62d644f1ce60e1882),(156,p 0x18b5911ce70e1882)] ?_
  decide +kernel

theorem step20517 : Forces 14 118 10 [1,0,6,0,4,8,0,0,0,7,9,3,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10897 : Forces 14 118 9 [1,0,6,0,4,8,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20512⟩, True.intro⟩, step20513⟩, True.intro⟩, True.intro⟩, step20514⟩, step20515⟩, step20516⟩, True.intro⟩, step20517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20518 : Forces 14 118 10 [1,0,6,0,4,0,8,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72150 : Forces 14 118 12 [1,9,6,0,4,0,8,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72151 : Forces 14 118 12 [1,9,6,11,4,0,8,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72152 : Forces 14 118 12 [1,9,6,0,4,11,8,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119207 : Forces 14 118 13 [1,9,6,0,4,0,8,11,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119208 : Forces 14 118 13 [1,9,6,12,4,0,8,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119209 : Forces 14 118 13 [1,9,6,0,4,12,8,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step119210 : Forces 14 118 13 [1,9,6,0,4,0,8,11,12,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119211 : Forces 14 118 13 [1,9,6,0,4,0,8,11,0,7,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72153 : Forces 14 118 12 [1,9,6,0,4,0,8,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119208⟩, True.intro⟩, step119209⟩, True.intro⟩, True.intro⟩, step119210⟩, True.intro⟩, step119211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119212 : Forces 14 118 13 [1,9,6,0,4,0,8,0,11,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119213 : Forces 14 118 13 [1,9,6,12,4,0,8,0,11,7,0,3,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step119214 : Forces 14 118 13 [1,9,6,0,4,12,8,0,11,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step119215 : Forces 14 118 13 [1,9,6,0,4,0,8,12,11,7,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step119216 : Forces 14 118 13 [1,9,6,0,4,0,8,0,11,7,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72154 : Forces 14 118 12 [1,9,6,0,4,0,8,0,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step119212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119213⟩, True.intro⟩, step119214⟩, True.intro⟩, step119215⟩, True.intro⟩, True.intro⟩, step119216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72155 : Forces 14 118 12 [1,9,6,0,4,0,8,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38136 : Forces 14 118 11 [1,9,6,0,4,0,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72151⟩, True.intro⟩, step72152⟩, True.intro⟩, step72153⟩, step72154⟩, True.intro⟩, step72155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20519 : Forces 14 118 10 [1,9,6,0,4,0,8,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38136
  decide +kernel

theorem step20520 : Forces 14 118 10 [1,0,6,9,4,0,8,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20521 : Forces 14 118 10 [1,0,6,0,4,9,8,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20522 : Forces 14 118 10 [1,0,6,0,4,0,8,9,0,7,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20523 : Forces 14 118 10 [1,0,6,0,4,0,8,0,9,7,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20524 : Forces 14 118 10 [1,0,6,0,4,0,8,0,0,7,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41ca92628f1c831a3082),(31,p 0x1b5ca41ca92628f1c831a3082),(427,p 0x1b54a41c990628d1883162882),(183,p 0x1954941c990628d1883162882),(183,p 0x1554941c890628b1483122082),(122,p 0x1554941c88e628b1483122082),(609,p 0x154c841c78c628910830e1882),(61,p 0x26421018c60e1882)] ?_
  decide +kernel

theorem step10898 : Forces 14 118 9 [1,0,6,0,4,0,8,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20519⟩, True.intro⟩, step20520⟩, True.intro⟩, step20521⟩, True.intro⟩, step20522⟩, step20523⟩, True.intro⟩, step20524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20525 : Forces 14 118 10 [1,0,6,0,4,0,0,8,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72156 : Forces 14 118 12 [1,9,6,0,4,0,0,8,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step72157 : Forces 14 118 12 [1,9,6,11,4,0,0,8,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72158 : Forces 14 118 12 [1,9,6,0,4,11,0,8,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119217 : Forces 14 118 13 [1,9,6,0,4,0,11,8,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119218 : Forces 14 118 13 [1,9,6,12,4,0,11,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119219 : Forces 14 118 13 [1,9,6,0,4,12,11,8,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step119220 : Forces 14 118 13 [1,9,6,0,4,0,11,8,12,7,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119221 : Forces 14 118 13 [1,9,6,0,4,0,11,8,0,7,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72159 : Forces 14 118 12 [1,9,6,0,4,0,11,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step119217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119218⟩, True.intro⟩, step119219⟩, True.intro⟩, True.intro⟩, step119220⟩, True.intro⟩, step119221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72160 : Forces 14 118 12 [1,9,6,0,4,0,0,8,11,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41544831468c41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step72161 : Forces 14 118 12 [1,9,6,0,4,0,0,8,0,7,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38137 : Forces 14 118 11 [1,9,6,0,4,0,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step72156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72157⟩, True.intro⟩, step72158⟩, step72159⟩, True.intro⟩, step72160⟩, True.intro⟩, step72161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20526 : Forces 14 118 10 [1,9,6,0,4,0,0,8,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38137
  decide +kernel

theorem step20527 : Forces 14 118 10 [1,0,6,9,4,0,0,8,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20528 : Forces 14 118 10 [1,0,6,0,4,9,0,8,0,7,0,3,2] [] Required := by
  refine priced 10005 [(152,p 0x6cd5a8d9a941528e61472911c831a3082),(303,p 0x6cd5a8d9a941524e612728f18831a3082),(303,p 0x6cd5a8a94941320e610728d14830e1882),(454,p 0x6cd5a8a94941120e60e728d14830e1882)] ?_
  decide +kernel

theorem step20529 : Forces 14 118 10 [1,0,6,0,4,0,9,8,0,7,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20530 : Forces 14 118 10 [1,0,6,0,4,0,0,8,9,7,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step20531 : Forces 14 118 10 [1,0,6,0,4,0,0,8,0,7,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b35282aa92628f1c831a3082),(31,p 0x1b2d282aa92628f1c831a3082),(427,p 0x1b29282a990628d1883162882),(183,p 0x19292826990628d1883162882),(183,p 0x15292826890628b1483122082),(122,p 0x1529282688e628b1483122082),(609,p 0x1525282278c628910830e1882),(61,p 0x12948f18c60e1882)] ?_
  decide +kernel

theorem step10899 : Forces 14 118 9 [1,0,6,0,4,0,0,8,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step20525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20526⟩, True.intro⟩, step20527⟩, True.intro⟩, step20528⟩, step20529⟩, True.intro⟩, step20530⟩, True.intro⟩, step20531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10900 : Forces 14 118 9 [1,0,6,0,4,0,0,0,8,7,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step10901 : Forces 14 118 9 [1,0,6,0,4,0,0,0,0,7,8,3,2] [] Required := by
  refine priced 10002 [(30,p 0x36daaa92628f1c831a3082),(31,p 0x36baaa92628f1c831a3082),(427,p 0x36aaa990628d1883162882),(183,p 0x32aa6990628d1883162882),(183,p 0x2aaa6890628b1483122082),(122,p 0x2aaa688e628b1483122082),(609,p 0x2a9a278c628910830e1882),(61,p 0x1344f18c60e1882)] ?_
  decide +kernel

theorem step4644 : Forces 14 118 8 [1,0,6,0,4,0,0,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step10894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10895⟩, True.intro⟩, step10896⟩, True.intro⟩, step10897⟩, step10898⟩, step10899⟩, step10900⟩, True.intro⟩, step10901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4645 : Forces 14 118 8 [1,0,6,0,4,0,0,0,0,0,7,3,2] [] Required := by
  refine priced 9999 [(326,p 0xdb6daa992628f1883162882),(217,p 0xdb6aa6890628d1883162882),(218,p 0xdaa9a678e628b14830e1882),(435,p 0xdaa9a278e628b14830e1882),(543,p 0xaa69a278c628b10830e1882),(435,p 0x1344f18c60a1082)] ?_
  decide +kernel

theorem step2057 : Forces 14 118 7 [1,0,0,6,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(44,p 0x36db6daa992628831079a3082),(233,p 0x36db6baa99062883106962882),(407,p 0x36db6baa99062873106962882),(73,p 0x36db6aa689062873106962882),(160,p 0x36daeaa689062873105962882),(73,p 0x36daeaa688e62873105962882),(102,p 0x6d54d344631848a1082),(58,p 0x1ab59345118c60a1082),(102,p 0x1ab59344f18c60a1082)] ?_
  decide +kernel

end Pure14L118
