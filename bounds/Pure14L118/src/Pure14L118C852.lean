import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39100 : Forces 14 118 11 [1,6,9,0,8,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step39101 : Forces 14 118 11 [1,6,9,10,8,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6daa520e4c83143988),(715,p 0x6d9553250722398a)] ?_
  decide +kernel

theorem step74496 : Forces 14 118 12 [1,6,9,0,8,10,4,0,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6d7290712830841478c41852082902),(2,p 0x36daaa92838841868841842082102),(2,p 0x1b5534c841c2108)] ?_
  decide +kernel

theorem step74497 : Forces 14 118 12 [1,6,9,11,8,10,4,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a),(2,p 0x1b6d554941c420c),(2,p 0xdaa9a6420e)] ?_
  decide +kernel

theorem step74498 : Forces 14 118 12 [1,6,9,0,8,10,4,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step121968 : Forces 14 118 13 [1,6,9,0,8,10,4,0,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step121969 : Forces 14 118 13 [1,6,9,12,8,10,4,0,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step121970 : Forces 14 118 13 [1,6,9,0,8,10,4,12,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155051 : Forces 14 118 14 [1,6,9,0,8,10,4,0,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155052 : Forces 14 118 14 [1,6,9,13,8,10,4,0,11,12,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step155053 : Forces 14 118 14 [1,6,9,0,8,10,4,13,11,12,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step155054 : Forces 14 118 14 [1,6,9,0,8,10,4,0,11,12,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step121971 : Forces 14 118 13 [1,6,9,0,8,10,4,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step155051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155053⟩, True.intro⟩, True.intro⟩, step155054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121972 : Forces 14 118 13 [1,6,9,0,8,10,4,0,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74499 : Forces 14 118 12 [1,6,9,0,8,10,4,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121970⟩, True.intro⟩, step121971⟩, step121972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121973 : Forces 14 118 13 [1,6,9,0,8,10,4,0,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step121974 : Forces 14 118 13 [1,6,9,12,8,10,4,0,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step121975 : Forces 14 118 13 [1,6,9,0,8,10,4,12,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step155055 : Forces 14 118 14 [1,6,9,0,8,10,4,0,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step155056 : Forces 14 118 14 [1,6,9,13,8,10,4,0,12,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step155057 : Forces 14 118 14 [1,6,9,0,8,10,4,13,12,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step155058 : Forces 14 118 14 [1,6,9,0,8,10,4,0,12,11,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step121976 : Forces 14 118 13 [1,6,9,0,8,10,4,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step155055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155057⟩, True.intro⟩, True.intro⟩, step155058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121977 : Forces 14 118 13 [1,6,9,0,8,10,4,0,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74500 : Forces 14 118 12 [1,6,9,0,8,10,4,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121975⟩, step121976⟩, True.intro⟩, step121977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74501 : Forces 14 118 12 [1,6,9,0,8,10,4,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39102 : Forces 14 118 11 [1,6,9,0,8,10,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74498⟩, step74499⟩, step74500⟩, step74501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74502 : Forces 14 118 12 [1,6,9,0,8,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step74503 : Forces 14 118 12 [1,6,9,11,8,0,4,10,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step74504 : Forces 14 118 12 [1,6,9,0,8,11,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step121978 : Forces 14 118 13 [1,6,9,0,8,0,4,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step121979 : Forces 14 118 13 [1,6,9,12,8,0,4,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step121980 : Forces 14 118 13 [1,6,9,0,8,12,4,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step155059 : Forces 14 118 14 [1,6,9,0,8,0,4,10,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155060 : Forces 14 118 14 [1,6,9,13,8,0,4,10,11,12,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step155061 : Forces 14 118 14 [1,6,9,0,8,13,4,10,11,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step155062 : Forces 14 118 14 [1,6,9,0,8,0,4,10,11,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121981 : Forces 14 118 13 [1,6,9,0,8,0,4,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step155059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155060⟩, True.intro⟩, step155061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121982 : Forces 14 118 13 [1,6,9,0,8,0,4,10,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74505 : Forces 14 118 12 [1,6,9,0,8,0,4,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121979⟩, True.intro⟩, step121980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121981⟩, step121982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121983 : Forces 14 118 13 [1,6,9,0,8,0,4,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step121984 : Forces 14 118 13 [1,6,9,12,8,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 10000 [(189,p 0x366ad46ca4a0524e4c83143988),(377,p 0x366ad464a4a0524e4c83143988),(189,p 0x366ad464a4a0524e4c73143988),(94,p 0x1b356a2a4a50252722398a),(283,p 0x1b316a2a4a50252722398a),(283,p 0x1b316a2a4a5025271e398a),(94,p 0x1b2d6a2a4a5025271e398a)] ?_
  decide +kernel

theorem step121985 : Forces 14 118 13 [1,6,9,0,8,12,4,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step155063 : Forces 14 118 14 [1,6,9,0,8,0,4,10,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155064 : Forces 14 118 14 [1,6,9,13,8,0,4,10,12,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step186683 : Forces 14 118 19 [1,6,9,0,8,13,4,10,12,11,0,3,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186684 : Forces 14 118 19 [1,6,9,18,8,13,4,10,12,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 33 ?_
  decide +kernel

theorem step186685 : Forces 14 118 19 [1,6,9,0,8,13,4,10,12,11,18,3,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step186083 : Forces 14 118 18 [1,6,9,0,8,13,4,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step186683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184182 : Forces 14 118 17 [1,6,9,0,8,13,4,10,12,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step186083
  decide +kernel

theorem step179369 : Forces 14 118 16 [1,6,9,0,8,13,4,10,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184182
  decide +kernel

theorem step170868 : Forces 14 118 15 [1,6,9,0,8,13,4,10,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step179369
  decide +kernel

theorem step155065 : Forces 14 118 14 [1,6,9,0,8,13,4,10,12,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step170868
  decide +kernel

theorem step155066 : Forces 14 118 14 [1,6,9,0,8,0,4,10,12,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step121986 : Forces 14 118 13 [1,6,9,0,8,0,4,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step155063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155064⟩, True.intro⟩, step155065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121987 : Forces 14 118 13 [1,6,9,0,8,0,4,10,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74506 : Forces 14 118 12 [1,6,9,0,8,0,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step121983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121984⟩, True.intro⟩, step121985⟩, True.intro⟩, True.intro⟩, step121986⟩, True.intro⟩, step121987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74507 : Forces 14 118 12 [1,6,9,0,8,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39103 : Forces 14 118 11 [1,6,9,0,8,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74503⟩, True.intro⟩, step74504⟩, True.intro⟩, True.intro⟩, step74505⟩, step74506⟩, step74507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74508 : Forces 14 118 12 [1,6,9,0,8,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step74509 : Forces 14 118 12 [1,6,9,11,8,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step74510 : Forces 14 118 12 [1,6,9,0,8,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74511 : Forces 14 118 12 [1,6,9,0,8,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step121988 : Forces 14 118 13 [1,6,9,0,8,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step121989 : Forces 14 118 13 [1,6,9,12,8,0,4,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step121990 : Forces 14 118 13 [1,6,9,0,8,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step121991 : Forces 14 118 13 [1,6,9,0,8,0,4,12,10,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step121992 : Forces 14 118 13 [1,6,9,0,8,0,4,0,10,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74512 : Forces 14 118 12 [1,6,9,0,8,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step121988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121989⟩, True.intro⟩, step121990⟩, True.intro⟩, step121991⟩, True.intro⟩, True.intro⟩, step121992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74513 : Forces 14 118 12 [1,6,9,0,8,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39104 : Forces 14 118 11 [1,6,9,0,8,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74509⟩, True.intro⟩, step74510⟩, True.intro⟩, step74511⟩, True.intro⟩, step74512⟩, step74513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74514 : Forces 14 118 12 [1,6,9,0,8,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step74515 : Forces 14 118 12 [1,6,9,11,8,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step74516 : Forces 14 118 12 [1,6,9,0,8,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74517 : Forces 14 118 12 [1,6,9,0,8,0,4,11,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step121993 : Forces 14 118 13 [1,6,9,0,8,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step121994 : Forces 14 118 13 [1,6,9,12,8,0,4,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step121995 : Forces 14 118 13 [1,6,9,0,8,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step121996 : Forces 14 118 13 [1,6,9,0,8,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step121997 : Forces 14 118 13 [1,6,9,0,8,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step74518 : Forces 14 118 12 [1,6,9,0,8,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step121993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121994⟩, True.intro⟩, step121995⟩, True.intro⟩, step121996⟩, True.intro⟩, True.intro⟩, step121997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74519 : Forces 14 118 12 [1,6,9,0,8,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39105 : Forces 14 118 11 [1,6,9,0,8,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74515⟩, True.intro⟩, step74516⟩, True.intro⟩, step74517⟩, step74518⟩, True.intro⟩, step74519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39106 : Forces 14 118 11 [1,6,9,0,8,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21037 : Forces 14 118 10 [1,6,9,0,8,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39101⟩, True.intro⟩, step39102⟩, True.intro⟩, step39103⟩, step39104⟩, step39105⟩, step39106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39107 : Forces 14 118 11 [1,6,0,9,8,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step39108 : Forces 14 118 11 [1,6,10,9,8,0,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step39109 : Forces 14 118 11 [1,6,0,9,8,10,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step74520 : Forces 14 118 12 [1,6,0,9,8,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step74521 : Forces 14 118 12 [1,6,11,9,8,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step74522 : Forces 14 118 12 [1,6,0,9,8,11,4,10,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6d94940a49c4a4c2c518828c2),(357,p 0x6d95494a04a4e24418820c2),(358,p 0x6d95494a04a4e24318818c2)] ?_
  decide +kernel

theorem step121998 : Forces 14 118 13 [1,6,0,9,8,0,4,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step121999 : Forces 14 118 13 [1,6,12,9,8,0,4,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step122000 : Forces 14 118 13 [1,6,0,9,8,12,4,10,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step122001 : Forces 14 118 13 [1,6,0,9,8,0,4,10,11,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step122002 : Forces 14 118 13 [1,6,0,9,8,0,4,10,11,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step74523 : Forces 14 118 12 [1,6,0,9,8,0,4,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step121998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121999⟩, True.intro⟩, True.intro⟩, step122000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122001⟩, step122002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74524 : Forces 14 118 12 [1,6,0,9,8,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46ca4a0524e4c831441882c518828c2),(577,p 0x366ad46ca4a0524e44831439882c518828c2),(192,p 0x366ad454a4a04a4e44831439882c418820c2)] ?_
  decide +kernel

theorem step74525 : Forces 14 118 12 [1,6,0,9,8,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39110 : Forces 14 118 11 [1,6,0,9,8,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74521⟩, True.intro⟩, True.intro⟩, step74522⟩, True.intro⟩, True.intro⟩, step74523⟩, step74524⟩, step74525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74526 : Forces 14 118 12 [1,6,0,9,8,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74527 : Forces 14 118 12 [1,6,11,9,8,0,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step74528 : Forces 14 118 12 [1,6,0,9,8,11,4,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa4952907128309414420834518828c2),(256,p 0x1b6cd524a948389418420a34518828c2),(257,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step122003 : Forces 14 118 13 [1,6,0,9,8,0,4,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step122004 : Forces 14 118 13 [1,6,12,9,8,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step122005 : Forces 14 118 13 [1,6,0,9,8,12,4,11,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step122006 : Forces 14 118 13 [1,6,0,9,8,0,4,11,10,12,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831439882c518828c2),(555,p 0x6cd5a862d24c831439882c518828c2)] ?_
  decide +kernel

theorem step122007 : Forces 14 118 13 [1,6,0,9,8,0,4,11,10,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step74529 : Forces 14 118 12 [1,6,0,9,8,0,4,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step122003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122004⟩, True.intro⟩, True.intro⟩, step122005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122006⟩, step122007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74530 : Forces 14 118 12 [1,6,0,9,8,0,4,0,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step122008 : Forces 14 118 13 [1,6,0,9,8,0,4,0,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122009 : Forces 14 118 13 [1,6,12,9,8,0,4,0,10,0,11,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e4483143988),(526,p 0x14a51321071e318a),(1053,p 0x4210)] ?_
  decide +kernel

theorem step122010 : Forces 14 118 13 [1,6,0,9,8,12,4,0,10,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122011 : Forces 14 118 13 [1,6,0,9,8,0,4,12,10,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step122012 : Forces 14 118 13 [1,6,0,9,8,0,4,0,10,12,11,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74531 : Forces 14 118 12 [1,6,0,9,8,0,4,0,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step122008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122009⟩, True.intro⟩, True.intro⟩, step122010⟩, True.intro⟩, step122011⟩, True.intro⟩, step122012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39111 : Forces 14 118 11 [1,6,0,9,8,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74527⟩, True.intro⟩, True.intro⟩, step74528⟩, True.intro⟩, step74529⟩, True.intro⟩, step74530⟩, step74531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39112 : Forces 14 118 11 [1,6,0,9,8,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step74532 : Forces 14 118 12 [1,6,0,9,8,0,4,0,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74533 : Forces 14 118 12 [1,6,11,9,8,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step74534 : Forces 14 118 12 [1,6,0,9,8,11,4,0,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step74535 : Forces 14 118 12 [1,6,0,9,8,0,4,11,0,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step122013 : Forces 14 118 13 [1,6,0,9,8,0,4,0,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122014 : Forces 14 118 13 [1,6,12,9,8,0,4,0,11,0,10,3,2] [] Required := by
  refine priced 10003 [(1053,p 0x1b35492a4a0e4483143988),(526,p 0x14a51321071e318a),(1053,p 0x4210)] ?_
  decide +kernel

theorem step122015 : Forces 14 118 13 [1,6,0,9,8,12,4,0,11,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x529444841c18c6)] ?_
  decide +kernel

theorem step170869 : Forces 14 118 15 [1,6,0,9,8,0,4,12,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step170870 : Forces 14 118 15 [1,6,14,9,8,0,4,12,11,0,10,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step170871 : Forces 14 118 15 [1,6,0,9,8,14,4,12,11,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step170872 : Forces 14 118 15 [1,6,0,9,8,0,4,12,11,14,10,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step155067 : Forces 14 118 14 [1,6,0,9,8,0,4,12,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step170869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170870⟩, True.intro⟩, True.intro⟩, step170871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122016 : Forces 14 118 13 [1,6,0,9,8,0,4,12,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step155067
  decide +kernel

theorem step122017 : Forces 14 118 13 [1,6,0,9,8,0,4,0,11,12,10,3,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] ?_
  decide +kernel

theorem step74536 : Forces 14 118 12 [1,6,0,9,8,0,4,0,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step122013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122014⟩, True.intro⟩, True.intro⟩, step122015⟩, True.intro⟩, step122016⟩, True.intro⟩, step122017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74537 : Forces 14 118 12 [1,6,0,9,8,0,4,0,0,11,10,3,2] [] Required := by
  refine priced 10 [(1,p 0xdaa520e44831439882c518828c2),(1,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step39113 : Forces 14 118 11 [1,6,0,9,8,0,4,0,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step74532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74533⟩, True.intro⟩, True.intro⟩, step74534⟩, True.intro⟩, step74535⟩, step74536⟩, step74537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21038 : Forces 14 118 10 [1,6,0,9,8,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39108⟩, True.intro⟩, True.intro⟩, step39109⟩, True.intro⟩, step39110⟩, step39111⟩, step39112⟩, step39113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39114 : Forces 14 118 11 [1,6,0,0,8,9,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step39115 : Forces 14 118 11 [1,6,10,0,8,9,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step39116 : Forces 14 118 11 [1,6,0,10,8,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step39117 : Forces 14 118 11 [1,6,0,0,8,9,4,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(1111,p 0x36daa5250292712930f2c418820c2),(370,p 0x1b6d5252812938b1c318818c2),(371,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step74538 : Forces 14 118 12 [1,6,0,0,8,9,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step74539 : Forces 14 118 12 [1,6,11,0,8,9,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step74540 : Forces 14 118 12 [1,6,0,11,8,9,4,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x36d9aa4952907128309414420834518828c2),(256,p 0x1b6cd524a948389418420a34518828c2),(257,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step74541 : Forces 14 118 12 [1,6,0,0,8,9,4,11,10,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step74542 : Forces 14 118 12 [1,6,0,0,8,9,4,0,10,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step74543 : Forces 14 118 12 [1,6,0,0,8,9,4,0,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step39118 : Forces 14 118 11 [1,6,0,0,8,9,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74539⟩, step74540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74541⟩, True.intro⟩, step74542⟩, step74543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74544 : Forces 14 118 12 [1,6,0,0,8,9,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step74545 : Forces 14 118 12 [1,6,11,0,8,9,4,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step74546 : Forces 14 118 12 [1,6,0,11,8,9,4,0,0,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a948389418420a34518828c2),(417,p 0x1b356a2a9928388418420a24318818c2)] ?_
  decide +kernel

theorem step74547 : Forces 14 118 12 [1,6,0,0,8,9,4,11,0,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a2a5250292712930f2c418820c2),(1,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step74548 : Forces 14 118 12 [1,6,0,0,8,9,4,0,11,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step74549 : Forces 14 118 12 [1,6,0,0,8,9,4,0,0,10,11,3,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step39119 : Forces 14 118 11 [1,6,0,0,8,9,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74545⟩, step74546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74547⟩, step74548⟩, True.intro⟩, step74549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39120 : Forces 14 118 11 [1,6,0,0,8,9,4,0,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step21039 : Forces 14 118 10 [1,6,0,0,8,9,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39115⟩, step39116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39117⟩, step39118⟩, step39119⟩, step39120⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
