import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28795 : Forces 14 118 11 [1,3,0,0,7,0,5,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step28796 : Forces 14 118 11 [1,3,10,0,7,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step53067 : Forces 14 118 12 [1,3,0,10,7,0,5,9,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step53068 : Forces 14 118 12 [1,3,11,10,7,0,5,9,0,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step53069 : Forces 14 118 12 [1,3,0,10,7,11,5,9,0,0,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0xdb6d96940a49c4a4c2c518828c2),(422,p 0xdb6c94940a49c4a4c2c518828c2),(94,p 0x6db5c94a04a4e24418820c2),(235,p 0x6d95494a04a4e24418820c2),(141,p 0x36baa4a501c318818c2),(47,p 0x36aa64a501c318818c2),(93,p 0xdaa4a521c318818c2),(47,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step53070 : Forces 14 118 12 [1,3,0,10,7,0,5,9,11,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step53071 : Forces 14 118 12 [1,3,0,10,7,0,5,9,0,11,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0x366ad46cb4a0524e4c831441882c518828c2),(278,p 0x366ad464a4a0524e4c831441882c518828c2),(555,p 0x366ad464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step53072 : Forces 14 118 12 [1,3,0,10,7,0,5,9,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step28797 : Forces 14 118 11 [1,3,0,10,7,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step53067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53068⟩, True.intro⟩, True.intro⟩, step53069⟩, True.intro⟩, True.intro⟩, step53070⟩, step53071⟩, step53072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28798 : Forces 14 118 11 [1,3,0,0,7,10,5,9,0,0,0,6,2] [] Required := by
  refine priced 10005 [(108,p 0x6db6cd4a06a4e2d261492933c718838c2),(537,p 0x36dae5250292712930f2c518828c2),(108,p 0x1b6d5292812938f24418820c2),(967,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step53073 : Forces 14 118 12 [1,3,0,0,7,0,5,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step53074 : Forces 14 118 12 [1,3,11,0,7,0,5,9,10,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step92496 : Forces 14 118 13 [1,3,0,11,7,0,5,9,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step92497 : Forces 14 118 13 [1,3,12,11,7,0,5,9,10,0,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0x36d9aa48b520528e4c83143988),(422,p 0x36d98a48a520528e4c83143988),(94,p 0xdb65a924473143188),(235,p 0x6d9294922398a),(141,p 0x6d7294922398a),(47,p 0x1b294a1e318a),(93,p 0x6ca528398c),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step92498 : Forces 14 118 13 [1,3,0,11,7,12,5,9,10,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step92499 : Forces 14 118 13 [1,3,0,11,7,0,5,9,10,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step92500 : Forces 14 118 13 [1,3,0,11,7,0,5,9,10,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step53075 : Forces 14 118 12 [1,3,0,11,7,0,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step92496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92497⟩, True.intro⟩, True.intro⟩, step92498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92499⟩, step92500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53076 : Forces 14 118 12 [1,3,0,0,7,11,5,9,10,0,0,6,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step92501 : Forces 14 118 13 [1,3,0,0,7,0,5,9,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step135758 : Forces 14 118 14 [1,3,12,0,7,0,5,9,10,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step135759 : Forces 14 118 14 [1,3,12,13,7,0,5,9,10,11,0,6,2] [] Required := by
  refine collision 1 5 6 10 35 ?_
  decide +kernel

theorem step135760 : Forces 14 118 14 [1,3,12,0,7,13,5,9,10,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step135761 : Forces 14 118 14 [1,3,12,0,7,0,5,9,10,11,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step92502 : Forces 14 118 13 [1,3,12,0,7,0,5,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step135758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135759⟩, True.intro⟩, step135760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92503 : Forces 14 118 13 [1,3,0,12,7,0,5,9,10,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step92504 : Forces 14 118 13 [1,3,0,0,7,12,5,9,10,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step92505 : Forces 14 118 13 [1,3,0,0,7,0,5,9,10,11,12,6,2] [] Required := by
  refine priced 10003 [(526,p 0xa92628f2c518828c2),(527,p 0x990628d2c518828c2)] ?_
  decide +kernel

theorem step53077 : Forces 14 118 12 [1,3,0,0,7,0,5,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step92501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92502⟩, step92503⟩, True.intro⟩, step92504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53078 : Forces 14 118 12 [1,3,0,0,7,0,5,9,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28799 : Forces 14 118 11 [1,3,0,0,7,0,5,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step53073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53074⟩, step53075⟩, True.intro⟩, step53076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53077⟩, step53078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53079 : Forces 14 118 12 [1,3,0,0,7,0,5,9,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53080 : Forces 14 118 12 [1,3,11,0,7,0,5,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step53081 : Forces 14 118 12 [1,3,0,11,7,0,5,9,0,10,0,6,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step92506 : Forces 14 118 13 [1,3,0,0,7,11,5,9,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step92507 : Forces 14 118 13 [1,3,12,0,7,11,5,9,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step92508 : Forces 14 118 13 [1,3,0,12,7,11,5,9,0,10,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x6cd5a8d94940a49c4a4c2c518828c2),(666,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step92509 : Forces 14 118 13 [1,3,0,0,7,11,5,9,12,10,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x6cd5a86ad2356818b3913c718838c2),(1,p 0x1b356a16b48f2c518828c2),(3,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step92510 : Forces 14 118 13 [1,3,0,0,7,11,5,9,0,10,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step53082 : Forces 14 118 12 [1,3,0,0,7,11,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step92506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92507⟩, step92508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92509⟩, True.intro⟩, step92510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92511 : Forces 14 118 13 [1,3,0,0,7,0,5,9,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step135762 : Forces 14 118 14 [1,3,12,0,7,0,5,9,11,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step135763 : Forces 14 118 14 [1,3,12,13,7,0,5,9,11,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step135764 : Forces 14 118 14 [1,3,12,0,7,13,5,9,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step135765 : Forces 14 118 14 [1,3,12,0,7,0,5,9,11,10,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step92512 : Forces 14 118 13 [1,3,12,0,7,0,5,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step135762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135763⟩, True.intro⟩, step135764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92513 : Forces 14 118 13 [1,3,0,12,7,0,5,9,11,10,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step92514 : Forces 14 118 13 [1,3,0,0,7,12,5,9,11,10,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x6cd5a86ad2356818b3913c718838c2),(1,p 0x1b356a16b48f2c518828c2),(3,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step92515 : Forces 14 118 13 [1,3,0,0,7,0,5,9,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step53083 : Forces 14 118 12 [1,3,0,0,7,0,5,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step92511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92512⟩, step92513⟩, True.intro⟩, step92514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92516 : Forces 14 118 13 [1,3,0,0,7,0,5,9,0,10,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step135766 : Forces 14 118 14 [1,3,12,0,7,0,5,9,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step135767 : Forces 14 118 14 [1,3,12,13,7,0,5,9,0,10,11,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step135768 : Forces 14 118 14 [1,3,12,0,7,13,5,9,0,10,11,6,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step135769 : Forces 14 118 14 [1,3,12,0,7,0,5,9,13,10,11,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step92517 : Forces 14 118 13 [1,3,12,0,7,0,5,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step135766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135767⟩, True.intro⟩, step135768⟩, True.intro⟩, True.intro⟩, step135769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92518 : Forces 14 118 13 [1,3,0,12,7,0,5,9,0,10,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92519 : Forces 14 118 13 [1,3,0,0,7,12,5,9,0,10,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step92520 : Forces 14 118 13 [1,3,0,0,7,0,5,9,12,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step53084 : Forces 14 118 12 [1,3,0,0,7,0,5,9,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step92516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92517⟩, step92518⟩, True.intro⟩, step92519⟩, True.intro⟩, True.intro⟩, step92520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28800 : Forces 14 118 11 [1,3,0,0,7,0,5,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step53079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53080⟩, step53081⟩, True.intro⟩, step53082⟩, True.intro⟩, True.intro⟩, step53083⟩, True.intro⟩, step53084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53085 : Forces 14 118 12 [1,3,0,0,7,0,5,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53086 : Forces 14 118 12 [1,3,11,0,7,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step53087 : Forces 14 118 12 [1,3,0,11,7,0,5,9,0,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step53088 : Forces 14 118 12 [1,3,0,0,7,11,5,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step92521 : Forces 14 118 13 [1,3,0,0,7,0,5,9,11,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step92522 : Forces 14 118 13 [1,3,12,0,7,0,5,9,11,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step135770 : Forces 14 118 14 [1,3,0,12,7,0,5,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135771 : Forces 14 118 14 [1,3,13,12,7,0,5,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135772 : Forces 14 118 14 [1,3,0,12,7,13,5,9,11,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135773 : Forces 14 118 14 [1,3,0,12,7,0,5,9,11,13,10,6,2] [] Required := by
  refine priced 9999 [(370,p 0x4c831441882c518828c2),(371,p 0x4c831439882c518828c2),(370,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step92523 : Forces 14 118 13 [1,3,0,12,7,0,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step135770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135771⟩, True.intro⟩, True.intro⟩, step135772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92524 : Forces 14 118 13 [1,3,0,0,7,12,5,9,11,0,10,6,2] [] Required := by
  refine priced 9999 [(476,p 0x366a92314816a3912c518828c2),(1905,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step92525 : Forces 14 118 13 [1,3,0,0,7,0,5,9,11,12,10,6,2] [] Required := by
  refine priced 10003 [(526,p 0xa92628f2c518828c2),(527,p 0x990628d2c518828c2)] ?_
  decide +kernel

theorem step53089 : Forces 14 118 12 [1,3,0,0,7,0,5,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step92521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92522⟩, step92523⟩, True.intro⟩, step92524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92526 : Forces 14 118 13 [1,3,0,0,7,0,5,9,0,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step92527 : Forces 14 118 13 [1,3,12,0,7,0,5,9,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step135774 : Forces 14 118 14 [1,3,0,12,7,0,5,9,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135775 : Forces 14 118 14 [1,3,13,12,7,0,5,9,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135776 : Forces 14 118 14 [1,3,0,12,7,13,5,9,0,11,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135777 : Forces 14 118 14 [1,3,0,12,7,0,5,9,13,11,10,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step92528 : Forces 14 118 13 [1,3,0,12,7,0,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step135774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135775⟩, True.intro⟩, True.intro⟩, step135776⟩, True.intro⟩, True.intro⟩, step135777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92529 : Forces 14 118 13 [1,3,0,0,7,12,5,9,0,11,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step92530 : Forces 14 118 13 [1,3,0,0,7,0,5,9,12,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step53090 : Forces 14 118 12 [1,3,0,0,7,0,5,9,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step92526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92527⟩, step92528⟩, True.intro⟩, step92529⟩, True.intro⟩, True.intro⟩, step92530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28801 : Forces 14 118 11 [1,3,0,0,7,0,5,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step53085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53086⟩, step53087⟩, True.intro⟩, step53088⟩, True.intro⟩, True.intro⟩, step53089⟩, step53090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15366 : Forces 14 118 10 [1,3,0,0,7,0,5,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28796⟩, step28797⟩, True.intro⟩, step28798⟩, True.intro⟩, True.intro⟩, step28799⟩, step28800⟩, step28801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28802 : Forces 14 118 11 [1,3,0,0,7,0,5,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step53091 : Forces 14 118 12 [1,3,10,0,7,0,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step53092 : Forces 14 118 12 [1,3,10,11,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step92531 : Forces 14 118 13 [1,3,10,0,7,11,5,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step92532 : Forces 14 118 13 [1,3,10,12,7,11,5,0,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step92533 : Forces 14 118 13 [1,3,10,0,7,11,5,12,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step174361 : Forces 14 118 16 [1,3,10,0,7,11,5,0,9,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174362 : Forces 14 118 16 [1,3,10,15,7,11,5,0,9,12,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step185090 : Forces 14 118 18 [1,3,10,0,7,11,5,15,9,12,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185091 : Forces 14 118 18 [1,3,10,17,7,11,5,15,9,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 24 ?_
  decide +kernel

theorem step185092 : Forces 14 118 18 [1,3,10,0,7,11,5,15,9,12,17,6,2] [] Required := by
  refine collision 4 7 10 12 23 ?_
  decide +kernel

theorem step181157 : Forces 14 118 17 [1,3,10,0,7,11,5,15,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step185090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174363 : Forces 14 118 16 [1,3,10,0,7,11,5,15,9,12,0,6,2] [] Required := by
  refine advance 5 7 ?_ step181157
  decide +kernel

theorem step174364 : Forces 14 118 16 [1,3,10,0,7,11,5,0,9,12,15,6,2] [] Required := by
  refine collision 4 7 10 13 23 ?_
  decide +kernel

theorem step162343 : Forces 14 118 15 [1,3,10,0,7,11,5,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step174361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174363⟩, True.intro⟩, True.intro⟩, step174364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135778 : Forces 14 118 14 [1,3,10,0,7,11,5,0,9,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162343
  decide +kernel

theorem step92534 : Forces 14 118 13 [1,3,10,0,7,11,5,0,9,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135778
  decide +kernel

theorem step92535 : Forces 14 118 13 [1,3,10,0,7,11,5,0,9,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step53093 : Forces 14 118 12 [1,3,10,0,7,11,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step92531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92533⟩, True.intro⟩, step92534⟩, step92535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92536 : Forces 14 118 13 [1,3,10,0,7,0,5,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step92537 : Forces 14 118 13 [1,3,10,12,7,0,5,11,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step92538 : Forces 14 118 13 [1,3,10,0,7,12,5,11,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step174365 : Forces 14 118 16 [1,3,10,0,7,0,5,11,9,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174366 : Forces 14 118 16 [1,3,10,15,7,0,5,11,9,12,0,6,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step174367 : Forces 14 118 16 [1,3,10,0,7,15,5,11,9,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174368 : Forces 14 118 16 [1,3,10,0,7,0,5,11,9,12,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step162344 : Forces 14 118 15 [1,3,10,0,7,0,5,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step174365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174366⟩, True.intro⟩, step174367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135779 : Forces 14 118 14 [1,3,10,0,7,0,5,11,9,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162344
  decide +kernel

theorem step92539 : Forces 14 118 13 [1,3,10,0,7,0,5,11,9,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135779
  decide +kernel

theorem step92540 : Forces 14 118 13 [1,3,10,0,7,0,5,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step53094 : Forces 14 118 12 [1,3,10,0,7,0,5,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step92536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92537⟩, True.intro⟩, step92538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92539⟩, step92540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92541 : Forces 14 118 13 [1,3,10,0,7,0,5,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92542 : Forces 14 118 13 [1,3,10,12,7,0,5,0,9,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174369 : Forces 14 118 16 [1,3,10,0,7,12,5,0,9,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174370 : Forces 14 118 16 [1,3,10,15,7,12,5,0,9,11,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0xd9ab50d5a4a948389418420a),(715,p 0x3662d44c941c420c)] ?_
  decide +kernel

theorem step174371 : Forces 14 118 16 [1,3,10,0,7,12,5,15,9,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step181158 : Forces 14 118 17 [1,3,10,0,7,12,5,0,9,11,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step181159 : Forces 14 118 17 [1,3,10,16,7,12,5,0,9,11,15,6,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step181160 : Forces 14 118 17 [1,3,10,0,7,12,5,16,9,11,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step174372 : Forces 14 118 16 [1,3,10,0,7,12,5,0,9,11,15,6,2] [] Required := by
  refine splitGap ?_ step181158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162345 : Forces 14 118 15 [1,3,10,0,7,12,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step174369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174371⟩, True.intro⟩, True.intro⟩, step174372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135780 : Forces 14 118 14 [1,3,10,0,7,12,5,0,9,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162345
  decide +kernel

theorem step92543 : Forces 14 118 13 [1,3,10,0,7,12,5,0,9,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135780
  decide +kernel

theorem step174373 : Forces 14 118 16 [1,3,10,0,7,0,5,12,9,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174374 : Forces 14 118 16 [1,3,10,15,7,0,5,12,9,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step174375 : Forces 14 118 16 [1,3,10,0,7,15,5,12,9,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174376 : Forces 14 118 16 [1,3,10,0,7,0,5,12,9,11,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step162346 : Forces 14 118 15 [1,3,10,0,7,0,5,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step174373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174374⟩, True.intro⟩, step174375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135781 : Forces 14 118 14 [1,3,10,0,7,0,5,12,9,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step162346
  decide +kernel

theorem step92544 : Forces 14 118 13 [1,3,10,0,7,0,5,12,9,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step135781
  decide +kernel

theorem step92545 : Forces 14 118 13 [1,3,10,0,7,0,5,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53095 : Forces 14 118 12 [1,3,10,0,7,0,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step92541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92542⟩, True.intro⟩, step92543⟩, True.intro⟩, step92544⟩, True.intro⟩, True.intro⟩, step92545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92546 : Forces 14 118 13 [1,3,10,0,7,0,5,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step92547 : Forces 14 118 13 [1,3,10,12,7,0,5,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92548 : Forces 14 118 13 [1,3,10,0,7,12,5,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step92549 : Forces 14 118 13 [1,3,10,0,7,0,5,12,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step174377 : Forces 14 118 16 [1,3,10,0,7,0,5,0,9,12,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step174378 : Forces 14 118 16 [1,3,10,15,7,0,5,0,9,12,11,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step181161 : Forces 14 118 17 [1,3,10,0,7,15,5,0,9,12,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step181162 : Forces 14 118 17 [1,3,10,16,7,15,5,0,9,12,11,6,2] [] Required := by
  refine collision 1 4 9 12 29 ?_
  decide +kernel

theorem step181163 : Forces 14 118 17 [1,3,10,0,7,15,5,16,9,12,11,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174379 : Forces 14 118 16 [1,3,10,0,7,15,5,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step181161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174380 : Forces 14 118 16 [1,3,10,0,7,0,5,15,9,12,11,6,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step162347 : Forces 14 118 15 [1,3,10,0,7,0,5,0,9,12,11,6,2] [] Required := by
  refine splitGap ?_ step174377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174378⟩, True.intro⟩, step174379⟩, True.intro⟩, step174380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135782 : Forces 14 118 14 [1,3,10,0,7,0,5,0,9,12,11,6,2] [] Required := by
  refine advance 0 3 ?_ step162347
  decide +kernel

theorem step92550 : Forces 14 118 13 [1,3,10,0,7,0,5,0,9,12,11,6,2] [] Required := by
  refine advance 1 3 ?_ step135782
  decide +kernel

theorem step53096 : Forces 14 118 12 [1,3,10,0,7,0,5,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step92546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92547⟩, True.intro⟩, step92548⟩, True.intro⟩, step92549⟩, True.intro⟩, step92550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28803 : Forces 14 118 11 [1,3,10,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step53092⟩, True.intro⟩, step53093⟩, True.intro⟩, step53094⟩, True.intro⟩, step53095⟩, step53096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53097 : Forces 14 118 12 [1,3,0,10,7,0,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step53098 : Forces 14 118 12 [1,3,11,10,7,0,5,0,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step53099 : Forces 14 118 12 [1,3,0,10,7,11,5,0,9,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x36d9aa4952907128308414420834518828c2)] ?_
  decide +kernel

theorem step53100 : Forces 14 118 12 [1,3,0,10,7,0,5,11,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x36d98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step53101 : Forces 14 118 12 [1,3,0,10,7,0,5,0,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step53102 : Forces 14 118 12 [1,3,0,10,7,0,5,0,9,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step28804 : Forces 14 118 11 [1,3,0,10,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53098⟩, True.intro⟩, True.intro⟩, step53099⟩, True.intro⟩, step53100⟩, True.intro⟩, step53101⟩, step53102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53103 : Forces 14 118 12 [1,3,0,0,7,10,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step53104 : Forces 14 118 12 [1,3,11,0,7,10,5,0,9,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step53105 : Forces 14 118 12 [1,3,0,11,7,10,5,0,9,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x36d9aa4952907128309414420834518828c2),(527,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step53106 : Forces 14 118 12 [1,3,0,0,7,10,5,11,9,0,0,6,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step92551 : Forces 14 118 13 [1,3,0,0,7,10,5,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92552 : Forces 14 118 13 [1,3,12,0,7,10,5,0,9,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step92553 : Forces 14 118 13 [1,3,0,12,7,10,5,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step92554 : Forces 14 118 13 [1,3,0,0,7,10,5,12,9,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step92555 : Forces 14 118 13 [1,3,0,0,7,10,5,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53107 : Forces 14 118 12 [1,3,0,0,7,10,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step92551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92552⟩, step92553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92554⟩, True.intro⟩, True.intro⟩, step92555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53108 : Forces 14 118 12 [1,3,0,0,7,10,5,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step28805 : Forces 14 118 11 [1,3,0,0,7,10,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53104⟩, step53105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53106⟩, True.intro⟩, step53107⟩, step53108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53109 : Forces 14 118 12 [1,3,0,0,7,0,5,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step53110 : Forces 14 118 12 [1,3,11,0,7,0,5,10,9,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step92556 : Forces 14 118 13 [1,3,0,11,7,0,5,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step92557 : Forces 14 118 13 [1,3,12,11,7,0,5,10,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92558 : Forces 14 118 13 [1,3,0,11,7,12,5,10,9,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step92559 : Forces 14 118 13 [1,3,0,11,7,0,5,10,9,12,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831441882c518828c2),(123,p 0x6cd5a85ad24c831439882c518828c2),(247,p 0x6cd5a85ad244731431882c518828c2)] ?_
  decide +kernel

theorem step92560 : Forces 14 118 13 [1,3,0,11,7,0,5,10,9,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step53111 : Forces 14 118 12 [1,3,0,11,7,0,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step92556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92557⟩, True.intro⟩, True.intro⟩, step92558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92559⟩, step92560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53112 : Forces 14 118 12 [1,3,0,0,7,11,5,10,9,0,0,6,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step92561 : Forces 14 118 13 [1,3,0,0,7,0,5,10,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step92562 : Forces 14 118 13 [1,3,12,0,7,0,5,10,9,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step92563 : Forces 14 118 13 [1,3,0,12,7,0,5,10,9,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step92564 : Forces 14 118 13 [1,3,0,0,7,12,5,10,9,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step92565 : Forces 14 118 13 [1,3,0,0,7,0,5,10,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step53113 : Forces 14 118 12 [1,3,0,0,7,0,5,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step92561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92562⟩, step92563⟩, True.intro⟩, step92564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53114 : Forces 14 118 12 [1,3,0,0,7,0,5,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step28806 : Forces 14 118 11 [1,3,0,0,7,0,5,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53110⟩, step53111⟩, True.intro⟩, step53112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53113⟩, step53114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53115 : Forces 14 118 12 [1,3,0,0,7,0,5,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92566 : Forces 14 118 13 [1,3,11,0,7,0,5,0,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92567 : Forces 14 118 13 [1,3,11,12,7,0,5,0,9,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92568 : Forces 14 118 13 [1,3,11,0,7,12,5,0,9,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step135783 : Forces 14 118 14 [1,3,11,0,7,0,5,12,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step135784 : Forces 14 118 14 [1,3,11,13,7,0,5,12,9,10,0,6,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step181164 : Forces 14 118 17 [1,3,11,0,7,13,5,12,9,10,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181165 : Forces 14 118 17 [1,3,11,16,7,13,5,12,9,10,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step181166 : Forces 14 118 17 [1,3,11,0,7,13,5,12,9,10,16,6,2] [] Required := by
  refine collision 6 9 9 11 26 ?_
  decide +kernel

theorem step174381 : Forces 14 118 16 [1,3,11,0,7,13,5,12,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step181164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162348 : Forces 14 118 15 [1,3,11,0,7,13,5,12,9,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step174381
  decide +kernel

theorem step135785 : Forces 14 118 14 [1,3,11,0,7,13,5,12,9,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step162348
  decide +kernel

theorem step135786 : Forces 14 118 14 [1,3,11,0,7,0,5,12,9,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step92569 : Forces 14 118 13 [1,3,11,0,7,0,5,12,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step135783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135784⟩, True.intro⟩, step135785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135787 : Forces 14 118 14 [1,3,11,0,7,0,5,0,9,10,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step135788 : Forces 14 118 14 [1,3,11,13,7,0,5,0,9,10,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step135789 : Forces 14 118 14 [1,3,11,0,7,13,5,0,9,10,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step135790 : Forces 14 118 14 [1,3,11,0,7,0,5,13,9,10,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step92570 : Forces 14 118 13 [1,3,11,0,7,0,5,0,9,10,12,6,2] [] Required := by
  refine splitGap ?_ step135787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135788⟩, True.intro⟩, step135789⟩, True.intro⟩, step135790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53116 : Forces 14 118 12 [1,3,11,0,7,0,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step92566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92567⟩, True.intro⟩, step92568⟩, True.intro⟩, step92569⟩, True.intro⟩, True.intro⟩, step92570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53117 : Forces 14 118 12 [1,3,0,11,7,0,5,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step92571 : Forces 14 118 13 [1,3,0,0,7,11,5,0,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step92572 : Forces 14 118 13 [1,3,12,0,7,11,5,0,9,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step92573 : Forces 14 118 13 [1,3,0,12,7,11,5,0,9,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92574 : Forces 14 118 13 [1,3,0,0,7,11,5,12,9,10,0,6,2] [] Required := by
  refine priced 10000 [(886,p 0x366ad4356916b40f34518828c2),(253,p 0xd96b5091c318818c2),(127,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step92575 : Forces 14 118 13 [1,3,0,0,7,11,5,0,9,10,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step53118 : Forces 14 118 12 [1,3,0,0,7,11,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step92571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92572⟩, step92573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92574⟩, True.intro⟩, True.intro⟩, step92575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92576 : Forces 14 118 13 [1,3,0,0,7,0,5,11,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step92577 : Forces 14 118 13 [1,3,12,0,7,0,5,11,9,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92578 : Forces 14 118 13 [1,3,0,12,7,0,5,11,9,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step92579 : Forces 14 118 13 [1,3,0,0,7,12,5,11,9,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step92580 : Forces 14 118 13 [1,3,0,0,7,0,5,11,9,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step53119 : Forces 14 118 12 [1,3,0,0,7,0,5,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step92576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92577⟩, step92578⟩, True.intro⟩, step92579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53120 : Forces 14 118 12 [1,3,0,0,7,0,5,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28807 : Forces 14 118 11 [1,3,0,0,7,0,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step53115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53116⟩, step53117⟩, True.intro⟩, step53118⟩, True.intro⟩, step53119⟩, True.intro⟩, True.intro⟩, step53120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53121 : Forces 14 118 12 [1,3,0,0,7,0,5,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92581 : Forces 14 118 13 [1,3,11,0,7,0,5,0,9,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step92582 : Forces 14 118 13 [1,3,11,12,7,0,5,0,9,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step92583 : Forces 14 118 13 [1,3,11,0,7,12,5,0,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step92584 : Forces 14 118 13 [1,3,11,0,7,0,5,12,9,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step135791 : Forces 14 118 14 [1,3,11,0,7,0,5,0,9,12,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step135792 : Forces 14 118 14 [1,3,11,13,7,0,5,0,9,12,10,6,2] [] Required := by
  refine collision 0 4 9 12 28 ?_
  decide +kernel

theorem step135793 : Forces 14 118 14 [1,3,11,0,7,13,5,0,9,12,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135794 : Forces 14 118 14 [1,3,11,0,7,0,5,13,9,12,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step92585 : Forces 14 118 13 [1,3,11,0,7,0,5,0,9,12,10,6,2] [] Required := by
  refine splitGap ?_ step135791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135792⟩, True.intro⟩, step135793⟩, True.intro⟩, step135794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53122 : Forces 14 118 12 [1,3,11,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step92581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92582⟩, True.intro⟩, step92583⟩, True.intro⟩, step92584⟩, True.intro⟩, step92585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53123 : Forces 14 118 12 [1,3,0,11,7,0,5,0,9,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step53124 : Forces 14 118 12 [1,3,0,0,7,11,5,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step53125 : Forces 14 118 12 [1,3,0,0,7,0,5,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step92586 : Forces 14 118 13 [1,3,0,0,7,0,5,0,9,11,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92587 : Forces 14 118 13 [1,3,12,0,7,0,5,0,9,11,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step92588 : Forces 14 118 13 [1,3,0,12,7,0,5,0,9,11,10,6,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step92589 : Forces 14 118 13 [1,3,0,0,7,12,5,0,9,11,10,6,2] [] Required := by
  refine priced 9999 [(833,p 0x2a520e250610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step92590 : Forces 14 118 13 [1,3,0,0,7,0,5,12,9,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step53126 : Forces 14 118 12 [1,3,0,0,7,0,5,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step92586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92587⟩, step92588⟩, True.intro⟩, step92589⟩, True.intro⟩, step92590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28808 : Forces 14 118 11 [1,3,0,0,7,0,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step53121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53122⟩, step53123⟩, True.intro⟩, step53124⟩, True.intro⟩, step53125⟩, True.intro⟩, step53126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15367 : Forces 14 118 10 [1,3,0,0,7,0,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step28802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28803⟩, step28804⟩, True.intro⟩, step28805⟩, True.intro⟩, step28806⟩, True.intro⟩, step28807⟩, step28808⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
