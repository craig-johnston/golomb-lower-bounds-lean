import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34844 : Forces 13 101 9 [1,4,0,3,0,7,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34845 : Forces 13 101 9 [1,4,8,3,0,7,0,0,0,6,0,2] [] Required := by
  refine priced 16 [(3,p 0xc98b51555120e61a3148),(1,p 0xc98b51544f1ce61a3148)] ?_
  decide +kernel

theorem step34846 : Forces 13 101 9 [1,4,0,3,8,7,0,0,0,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x64c5a8cb2a92730839441c834618830c2),(1,p 0x3262d45513c739818c6)] ?_
  decide +kernel

theorem step74360 : Forces 13 101 10 [1,4,0,3,0,7,8,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74361 : Forces 13 101 10 [1,4,9,3,0,7,8,0,0,6,0,2] [] Required := by
  refine priced 10000 [(333,p 0x3262d4655290712830f1ca40c51852882942),(334,p 0x64c5a8caa4a0e21061e3148),(333,p 0x64c5a8ca64a0e21061e3148),(333,p 0x64c5a8aa64a0e21061a3148),(667,p 0x3262d44d321071a2948)] ?_
  decide +kernel

theorem step134096 : Forces 13 101 11 [1,4,0,3,9,7,8,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step134097 : Forces 13 101 11 [1,4,10,3,9,7,8,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step134098 : Forces 13 101 11 [1,4,0,3,9,7,8,10,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134099 : Forces 13 101 11 [1,4,0,3,9,7,8,0,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step134100 : Forces 13 101 11 [1,4,0,3,9,7,8,0,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step74362 : Forces 13 101 10 [1,4,0,3,9,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step134096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134098⟩, step134099⟩, True.intro⟩, step134100⟩, True.intro⟩
  decide +kernel

theorem step134101 : Forces 13 101 11 [1,4,0,3,0,7,8,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134102 : Forces 13 101 11 [1,4,10,3,0,7,8,9,0,6,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step134103 : Forces 13 101 11 [1,4,0,3,10,7,8,9,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134104 : Forces 13 101 11 [1,4,0,3,0,7,8,9,10,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step210165 : Forces 13 101 12 [1,4,0,3,0,7,8,9,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step210166 : Forces 13 101 12 [1,4,11,3,0,7,8,9,0,6,10,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step210167 : Forces 13 101 12 [1,4,0,3,11,7,8,9,0,6,10,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step210168 : Forces 13 101 12 [1,4,0,3,0,7,8,9,11,6,10,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step134105 : Forces 13 101 11 [1,4,0,3,0,7,8,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step210165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210166⟩, True.intro⟩, step210167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74363 : Forces 13 101 10 [1,4,0,3,0,7,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step134101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134102⟩, True.intro⟩, step134103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134104⟩, True.intro⟩, step134105⟩, True.intro⟩
  decide +kernel

theorem step74364 : Forces 13 101 10 [1,4,0,3,0,7,8,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74365 : Forces 13 101 10 [1,4,0,3,0,7,8,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step34847 : Forces 13 101 9 [1,4,0,3,0,7,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step74360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74361⟩, True.intro⟩, step74362⟩, True.intro⟩, True.intro⟩, step74363⟩, step74364⟩, True.intro⟩, step74365⟩, True.intro⟩
  decide +kernel

theorem step74366 : Forces 13 101 10 [1,4,0,3,0,7,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74367 : Forces 13 101 10 [1,4,9,3,0,7,0,8,0,6,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74368 : Forces 13 101 10 [1,4,0,3,9,7,0,8,0,6,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134106 : Forces 13 101 11 [1,4,0,3,0,7,9,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134107 : Forces 13 101 11 [1,4,10,3,0,7,9,8,0,6,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step134108 : Forces 13 101 11 [1,4,0,3,10,7,9,8,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134109 : Forces 13 101 11 [1,4,0,3,0,7,9,8,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step134110 : Forces 13 101 11 [1,4,0,3,0,7,9,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step74369 : Forces 13 101 10 [1,4,0,3,0,7,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step134106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134107⟩, True.intro⟩, step134108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134109⟩, True.intro⟩, step134110⟩, True.intro⟩
  decide +kernel

theorem step74370 : Forces 13 101 10 [1,4,0,3,0,7,0,8,9,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134111 : Forces 13 101 11 [1,4,0,3,0,7,0,8,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134112 : Forces 13 101 11 [1,4,10,3,0,7,0,8,0,6,9,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step134113 : Forces 13 101 11 [1,4,0,3,10,7,0,8,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step134114 : Forces 13 101 11 [1,4,0,3,0,7,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step302534 : Forces 13 101 13 [1,4,0,3,0,7,0,8,10,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302535 : Forces 13 101 13 [1,4,12,3,0,7,0,8,10,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302536 : Forces 13 101 13 [1,4,0,3,12,7,0,8,10,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302537 : Forces 13 101 13 [1,4,0,3,0,7,12,8,10,6,9,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step210169 : Forces 13 101 12 [1,4,0,3,0,7,0,8,10,6,9,2] [] Required := by
  refine splitGap ?_ step302534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302535⟩, True.intro⟩, step302536⟩, True.intro⟩, step302537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134115 : Forces 13 101 11 [1,4,0,3,0,7,0,8,10,6,9,2] [] Required := by
  refine advance 10 12 ?_ step210169
  decide +kernel

theorem step74371 : Forces 13 101 10 [1,4,0,3,0,7,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step134111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134112⟩, True.intro⟩, step134113⟩, True.intro⟩, step134114⟩, True.intro⟩, step134115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34848 : Forces 13 101 9 [1,4,0,3,0,7,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step74366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74367⟩, True.intro⟩, step74368⟩, True.intro⟩, step74369⟩, True.intro⟩, step74370⟩, True.intro⟩, step74371⟩, True.intro⟩
  decide +kernel

theorem step74372 : Forces 13 101 10 [1,4,0,3,0,7,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74373 : Forces 13 101 10 [1,4,9,3,0,7,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step134116 : Forces 13 101 11 [1,4,0,3,9,7,0,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step134117 : Forces 13 101 11 [1,4,10,3,9,7,0,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step134118 : Forces 13 101 11 [1,4,0,3,9,7,10,0,8,6,0,2] [] Required := by
  refine priced 10002 [(326,p 0x19316a18b4992907148308414420834618830c2),(870,p 0x64c5a862d254941c420c2c418820c2),(543,p 0x64c5a84210)] ?_
  decide +kernel

theorem step134119 : Forces 13 101 11 [1,4,0,3,9,7,0,10,8,6,0,2] [] Required := by
  refine priced 12 [(1,p 0x19316a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step134120 : Forces 13 101 11 [1,4,0,3,9,7,0,0,8,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step74374 : Forces 13 101 10 [1,4,0,3,9,7,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step134116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134118⟩, step134119⟩, True.intro⟩, True.intro⟩, step134120⟩, True.intro⟩
  decide +kernel

theorem step74375 : Forces 13 101 10 [1,4,0,3,0,7,9,0,8,6,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74376 : Forces 13 101 10 [1,4,0,3,0,7,0,9,8,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134121 : Forces 13 101 11 [1,4,0,3,0,7,0,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134122 : Forces 13 101 11 [1,4,10,3,0,7,0,0,8,6,9,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step134123 : Forces 13 101 11 [1,4,0,3,10,7,0,0,8,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step134124 : Forces 13 101 11 [1,4,0,3,0,7,10,0,8,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step134125 : Forces 13 101 11 [1,4,0,3,0,7,0,10,8,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step74377 : Forces 13 101 10 [1,4,0,3,0,7,0,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step134121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134122⟩, True.intro⟩, step134123⟩, True.intro⟩, step134124⟩, step134125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34849 : Forces 13 101 9 [1,4,0,3,0,7,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step74372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74373⟩, True.intro⟩, step74374⟩, True.intro⟩, step74375⟩, step74376⟩, True.intro⟩, True.intro⟩, step74377⟩, True.intro⟩
  decide +kernel

theorem step74378 : Forces 13 101 10 [1,4,0,3,0,7,0,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74379 : Forces 13 101 10 [1,4,9,3,0,7,0,0,0,6,8,2] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step74380 : Forces 13 101 10 [1,4,0,3,9,7,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step74381 : Forces 13 101 10 [1,4,0,3,0,7,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step210170 : Forces 13 101 12 [1,4,0,3,0,7,0,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210171 : Forces 13 101 12 [1,4,11,3,0,7,0,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step210172 : Forces 13 101 12 [1,4,0,3,11,7,0,9,0,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step302538 : Forces 13 101 13 [1,4,0,3,0,7,11,9,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302539 : Forces 13 101 13 [1,4,12,3,0,7,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step376645 : Forces 13 101 14 [1,4,0,3,12,7,11,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376646 : Forces 13 101 14 [1,4,13,3,12,7,11,9,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step376647 : Forces 13 101 14 [1,4,0,3,12,7,11,9,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step302540 : Forces 13 101 13 [1,4,0,3,12,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step376645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302541 : Forces 13 101 13 [1,4,0,3,0,7,11,9,12,6,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step210173 : Forces 13 101 12 [1,4,0,3,0,7,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step302538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302539⟩, True.intro⟩, step302540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302542 : Forces 13 101 13 [1,4,0,3,0,7,0,9,11,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302543 : Forces 13 101 13 [1,4,12,3,0,7,0,9,11,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step376648 : Forces 13 101 14 [1,4,0,3,12,7,0,9,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376649 : Forces 13 101 14 [1,4,13,3,12,7,0,9,11,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step376650 : Forces 13 101 14 [1,4,0,3,12,7,13,9,11,6,8,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step302544 : Forces 13 101 13 [1,4,0,3,12,7,0,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step376648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376651 : Forces 13 101 14 [1,4,0,3,0,7,12,9,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376652 : Forces 13 101 14 [1,4,13,3,0,7,12,9,11,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step376653 : Forces 13 101 14 [1,4,0,3,13,7,12,9,11,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step302545 : Forces 13 101 13 [1,4,0,3,0,7,12,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step376651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376652⟩, True.intro⟩, step376653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210174 : Forces 13 101 12 [1,4,0,3,0,7,0,9,11,6,8,2] [] Required := by
  refine splitGap ?_ step302542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302543⟩, True.intro⟩, step302544⟩, True.intro⟩, step302545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134126 : Forces 13 101 11 [1,4,0,3,0,7,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step210170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210171⟩, True.intro⟩, step210172⟩, True.intro⟩, step210173⟩, True.intro⟩, step210174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74382 : Forces 13 101 10 [1,4,0,3,0,7,0,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step134126
  decide +kernel

theorem step210175 : Forces 13 101 12 [1,4,0,3,0,7,0,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210176 : Forces 13 101 12 [1,4,11,3,0,7,0,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step210177 : Forces 13 101 12 [1,4,0,3,11,7,0,0,9,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step302546 : Forces 13 101 13 [1,4,0,3,0,7,11,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302547 : Forces 13 101 13 [1,4,12,3,0,7,11,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step302548 : Forces 13 101 13 [1,4,0,3,12,7,11,0,9,6,8,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step302549 : Forces 13 101 13 [1,4,0,3,0,7,11,12,9,6,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step210178 : Forces 13 101 12 [1,4,0,3,0,7,11,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step302546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302547⟩, True.intro⟩, step302548⟩, True.intro⟩, True.intro⟩, step302549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302550 : Forces 13 101 13 [1,4,0,3,0,7,0,11,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302551 : Forces 13 101 13 [1,4,12,3,0,7,0,11,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step302552 : Forces 13 101 13 [1,4,0,3,12,7,0,11,9,6,8,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step302553 : Forces 13 101 13 [1,4,0,3,0,7,12,11,9,6,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step210179 : Forces 13 101 12 [1,4,0,3,0,7,0,11,9,6,8,2] [] Required := by
  refine splitGap ?_ step302550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302551⟩, True.intro⟩, step302552⟩, True.intro⟩, step302553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134127 : Forces 13 101 11 [1,4,0,3,0,7,0,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step210175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210176⟩, True.intro⟩, step210177⟩, True.intro⟩, step210178⟩, step210179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74383 : Forces 13 101 10 [1,4,0,3,0,7,0,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step134127
  decide +kernel

theorem step34850 : Forces 13 101 9 [1,4,0,3,0,7,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step74378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74379⟩, True.intro⟩, step74380⟩, True.intro⟩, step74381⟩, step74382⟩, step74383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15503 : Forces 13 101 8 [1,4,0,3,0,7,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step34844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34845⟩, True.intro⟩, step34846⟩, True.intro⟩, step34847⟩, step34848⟩, step34849⟩, True.intro⟩, step34850⟩, True.intro⟩
  decide +kernel

theorem step34851 : Forces 13 101 9 [1,4,0,3,0,0,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step34852 : Forces 13 101 9 [1,4,8,3,0,0,7,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step74384 : Forces 13 101 10 [1,4,0,3,8,0,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step74385 : Forces 13 101 10 [1,4,9,3,8,0,7,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step134128 : Forces 13 101 11 [1,4,0,3,8,9,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step134129 : Forces 13 101 11 [1,4,10,3,8,9,7,0,0,6,0,2] [] Required := by
  refine collision 1 4 4 6 17 ?_
  decide +kernel

theorem step134130 : Forces 13 101 11 [1,4,0,3,8,9,7,10,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134131 : Forces 13 101 11 [1,4,0,3,8,9,7,0,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step134132 : Forces 13 101 11 [1,4,0,3,8,9,7,0,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step74386 : Forces 13 101 10 [1,4,0,3,8,9,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step134128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134130⟩, step134131⟩, True.intro⟩, step134132⟩, True.intro⟩
  decide +kernel

theorem step74387 : Forces 13 101 10 [1,4,0,3,8,0,7,9,0,6,0,2] [] Required := by
  refine priced 84 [(3,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a0524e4c831441882c518828c2),(3,p 0x3262d464a4a0524e44831441882c518828c2),(2,p 0x3262d464a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step74388 : Forces 13 101 10 [1,4,0,3,8,0,7,0,9,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step74389 : Forces 13 101 10 [1,4,0,3,8,0,7,0,0,6,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step34853 : Forces 13 101 9 [1,4,0,3,8,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step74384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74385⟩, True.intro⟩, True.intro⟩, step74386⟩, True.intro⟩, step74387⟩, step74388⟩, True.intro⟩, step74389⟩, True.intro⟩
  decide +kernel

theorem step74390 : Forces 13 101 10 [1,4,0,3,0,8,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74391 : Forces 13 101 10 [1,4,9,3,0,8,7,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step134133 : Forces 13 101 11 [1,4,0,3,9,8,7,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step134134 : Forces 13 101 11 [1,4,10,3,9,8,7,0,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step134135 : Forces 13 101 11 [1,4,0,3,9,8,7,10,0,6,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step134136 : Forces 13 101 11 [1,4,0,3,9,8,7,0,10,6,0,2] [] Required := by
  refine priced 10002 [(326,p 0x19316a18b4992907148308414420834618830c2),(870,p 0x64c5a862d254941c420c2c418820c2),(543,p 0x64c5a84210)] ?_
  decide +kernel

theorem step134137 : Forces 13 101 11 [1,4,0,3,9,8,7,0,0,6,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step74392 : Forces 13 101 10 [1,4,0,3,9,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step134133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134135⟩, step134136⟩, True.intro⟩, step134137⟩, True.intro⟩
  decide +kernel

theorem step134138 : Forces 13 101 11 [1,4,0,3,0,8,7,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134139 : Forces 13 101 11 [1,4,10,3,0,8,7,9,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step134140 : Forces 13 101 11 [1,4,0,3,10,8,7,9,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134141 : Forces 13 101 11 [1,4,0,3,0,8,7,9,10,6,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step134142 : Forces 13 101 11 [1,4,0,3,0,8,7,9,0,6,10,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step74393 : Forces 13 101 10 [1,4,0,3,0,8,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step134138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134139⟩, True.intro⟩, step134140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134141⟩, True.intro⟩, step134142⟩, True.intro⟩
  decide +kernel

theorem step74394 : Forces 13 101 10 [1,4,0,3,0,8,7,0,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step74395 : Forces 13 101 10 [1,4,0,3,0,8,7,0,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step34854 : Forces 13 101 9 [1,4,0,3,0,8,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step74390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74391⟩, True.intro⟩, step74392⟩, True.intro⟩, True.intro⟩, step74393⟩, step74394⟩, True.intro⟩, step74395⟩, True.intro⟩
  decide +kernel

theorem step74396 : Forces 13 101 10 [1,4,0,3,0,0,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74397 : Forces 13 101 10 [1,4,9,3,0,0,7,8,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step74398 : Forces 13 101 10 [1,4,0,3,9,0,7,8,0,6,0,2] [] Required := by
  refine priced 84 [(3,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a0524e4c831441882c518828c2),(3,p 0x3262d464a4a0524e44831441882c518828c2),(2,p 0x3262d464a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step134143 : Forces 13 101 11 [1,4,0,3,0,9,7,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134144 : Forces 13 101 11 [1,4,10,3,0,9,7,8,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step134145 : Forces 13 101 11 [1,4,0,3,10,9,7,8,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x64c5a8c98940a49c524c3c618830c2),(1,p 0x64c5a8c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step134146 : Forces 13 101 11 [1,4,0,3,0,9,7,8,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step134147 : Forces 13 101 11 [1,4,0,3,0,9,7,8,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step74399 : Forces 13 101 10 [1,4,0,3,0,9,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step134143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134144⟩, True.intro⟩, step134145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134146⟩, True.intro⟩, step134147⟩, True.intro⟩
  decide +kernel

theorem step74400 : Forces 13 101 10 [1,4,0,3,0,0,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step74401 : Forces 13 101 10 [1,4,0,3,0,0,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step34855 : Forces 13 101 9 [1,4,0,3,0,0,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step74396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74397⟩, True.intro⟩, step74398⟩, step74399⟩, True.intro⟩, True.intro⟩, step74400⟩, True.intro⟩, step74401⟩, True.intro⟩
  decide +kernel

theorem step34856 : Forces 13 101 9 [1,4,0,3,0,0,7,0,8,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step74402 : Forces 13 101 10 [1,4,0,3,0,0,7,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74403 : Forces 13 101 10 [1,4,9,3,0,0,7,0,0,6,8,2] [] Required := by
  refine collision 1 4 9 12 16 ?_
  decide +kernel

theorem step210180 : Forces 13 101 12 [1,4,0,3,9,0,7,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210181 : Forces 13 101 12 [1,4,11,3,9,0,7,0,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step376654 : Forces 13 101 14 [1,4,0,3,9,11,7,0,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step376655 : Forces 13 101 14 [1,4,13,3,9,11,7,0,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step376656 : Forces 13 101 14 [1,4,0,3,9,11,7,13,0,6,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step376657 : Forces 13 101 14 [1,4,0,3,9,11,7,0,13,6,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step302554 : Forces 13 101 13 [1,4,0,3,9,11,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step376654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376656⟩, step376657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210182 : Forces 13 101 12 [1,4,0,3,9,11,7,0,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step302554
  decide +kernel

theorem step376658 : Forces 13 101 14 [1,4,0,3,9,0,7,11,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step376659 : Forces 13 101 14 [1,4,13,3,9,0,7,11,0,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step438444 : Forces 13 101 16 [1,4,0,3,9,13,7,11,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438445 : Forces 13 101 16 [1,4,15,3,9,13,7,11,0,6,8,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step438446 : Forces 13 101 16 [1,4,0,3,9,13,7,11,15,6,8,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step417990 : Forces 13 101 15 [1,4,0,3,9,13,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step438444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376660 : Forces 13 101 14 [1,4,0,3,9,13,7,11,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step417990
  decide +kernel

theorem step438447 : Forces 13 101 16 [1,4,0,3,9,0,7,11,13,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step438448 : Forces 13 101 16 [1,4,15,3,9,0,7,11,13,6,8,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step438449 : Forces 13 101 16 [1,4,0,3,9,15,7,11,13,6,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step417991 : Forces 13 101 15 [1,4,0,3,9,0,7,11,13,6,8,2] [] Required := by
  refine splitGap ?_ step438447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438448⟩, True.intro⟩, True.intro⟩, step438449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376661 : Forces 13 101 14 [1,4,0,3,9,0,7,11,13,6,8,2] [] Required := by
  refine advance 9 11 ?_ step417991
  decide +kernel

theorem step302555 : Forces 13 101 13 [1,4,0,3,9,0,7,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step376658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376659⟩, True.intro⟩, True.intro⟩, step376660⟩, True.intro⟩, True.intro⟩, step376661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210183 : Forces 13 101 12 [1,4,0,3,9,0,7,11,0,6,8,2] [] Required := by
  refine advance 3 5 ?_ step302555
  decide +kernel

theorem step376662 : Forces 13 101 14 [1,4,0,3,9,0,7,0,11,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376663 : Forces 13 101 14 [1,4,13,3,9,0,7,0,11,6,8,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step376664 : Forces 13 101 14 [1,4,0,3,9,13,7,0,11,6,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step376665 : Forces 13 101 14 [1,4,0,3,9,0,7,13,11,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step302556 : Forces 13 101 13 [1,4,0,3,9,0,7,0,11,6,8,2] [] Required := by
  refine splitGap ?_ step376662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376663⟩, True.intro⟩, True.intro⟩, step376664⟩, True.intro⟩, step376665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210184 : Forces 13 101 12 [1,4,0,3,9,0,7,0,11,6,8,2] [] Required := by
  refine advance 3 5 ?_ step302556
  decide +kernel

theorem step134148 : Forces 13 101 11 [1,4,0,3,9,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step210180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210181⟩, True.intro⟩, True.intro⟩, step210182⟩, True.intro⟩, step210183⟩, step210184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74404 : Forces 13 101 10 [1,4,0,3,9,0,7,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step134148
  decide +kernel

theorem step74405 : Forces 13 101 10 [1,4,0,3,0,9,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step74406 : Forces 13 101 10 [1,4,0,3,0,0,7,9,0,6,8,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step210185 : Forces 13 101 12 [1,4,0,3,0,0,7,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210186 : Forces 13 101 12 [1,4,11,3,0,0,7,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step210187 : Forces 13 101 12 [1,4,0,3,11,0,7,0,9,6,8,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step302557 : Forces 13 101 13 [1,4,0,3,0,11,7,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302558 : Forces 13 101 13 [1,4,12,3,0,11,7,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step302559 : Forces 13 101 13 [1,4,0,3,12,11,7,0,9,6,8,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step302560 : Forces 13 101 13 [1,4,0,3,0,11,7,12,9,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step210188 : Forces 13 101 12 [1,4,0,3,0,11,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step302557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302558⟩, True.intro⟩, step302559⟩, True.intro⟩, True.intro⟩, step302560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210189 : Forces 13 101 12 [1,4,0,3,0,0,7,11,9,6,8,2] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step134149 : Forces 13 101 11 [1,4,0,3,0,0,7,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step210185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210186⟩, True.intro⟩, step210187⟩, step210188⟩, True.intro⟩, step210189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74407 : Forces 13 101 10 [1,4,0,3,0,0,7,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step134149
  decide +kernel

theorem step34857 : Forces 13 101 9 [1,4,0,3,0,0,7,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step74402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74403⟩, True.intro⟩, step74404⟩, step74405⟩, True.intro⟩, step74406⟩, step74407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15504 : Forces 13 101 8 [1,4,0,3,0,0,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step34851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34852⟩, True.intro⟩, step34853⟩, step34854⟩, True.intro⟩, step34855⟩, step34856⟩, True.intro⟩, step34857⟩, True.intro⟩
  decide +kernel

end Pure13L101
