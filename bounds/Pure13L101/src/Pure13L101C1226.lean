import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7612 : Forces 13 101 7 [1,0,0,4,0,3,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step37037 : Forces 13 101 9 [1,6,0,4,0,3,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37038 : Forces 13 101 9 [1,6,8,4,0,3,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step37039 : Forces 13 101 9 [1,6,0,4,8,3,0,0,0,5,0,2] [] Required := by
  refine priced 10005 [(202,p 0x64c5a8cb2a94730939441c834618830c2),(556,p 0x64c5a8cb2992730839441c834618830c2),(909,p 0x3262d45513c739818c6),(151,p 0xc5ac4210)] ?_
  decide +kernel

theorem step78121 : Forces 13 101 10 [1,6,0,4,0,3,8,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step78122 : Forces 13 101 10 [1,6,9,4,0,3,8,0,0,5,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4655290712831120a40e51872883942),(690,p 0x64c5a8ca64a0e21061e3148),(1207,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step78123 : Forces 13 101 10 [1,6,0,4,9,3,8,0,0,5,0,2] [] Required := by
  refine priced 10006 [(227,p 0x3262d4659290714830941442083c718838c2),(228,p 0x3262d4659290714830941442083c618830c2),(909,p 0xc98b5154c841c420c24318818c2),(1363,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step138431 : Forces 13 101 11 [1,6,0,4,0,3,8,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138432 : Forces 13 101 11 [1,6,10,4,0,3,8,9,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138433 : Forces 13 101 11 [1,6,0,4,10,3,8,9,0,5,0,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step138434 : Forces 13 101 11 [1,6,0,4,0,3,8,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138435 : Forces 13 101 11 [1,6,0,4,0,3,8,9,0,5,10,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step78124 : Forces 13 101 10 [1,6,0,4,0,3,8,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step138431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138432⟩, True.intro⟩, step138433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138434⟩, True.intro⟩, step138435⟩, True.intro⟩
  decide +kernel

theorem step78125 : Forces 13 101 10 [1,6,0,4,0,3,8,0,9,5,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step78126 : Forces 13 101 10 [1,6,0,4,0,3,8,0,0,5,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37040 : Forces 13 101 9 [1,6,0,4,0,3,8,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step78121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78122⟩, True.intro⟩, step78123⟩, True.intro⟩, True.intro⟩, step78124⟩, step78125⟩, True.intro⟩, step78126⟩, True.intro⟩
  decide +kernel

theorem step78127 : Forces 13 101 10 [1,6,0,4,0,3,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78128 : Forces 13 101 10 [1,6,9,4,0,3,0,8,0,5,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step78129 : Forces 13 101 10 [1,6,0,4,9,3,0,8,0,5,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138436 : Forces 13 101 11 [1,6,0,4,0,3,9,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138437 : Forces 13 101 11 [1,6,10,4,0,3,9,8,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138438 : Forces 13 101 11 [1,6,0,4,10,3,9,8,0,5,0,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step138439 : Forces 13 101 11 [1,6,0,4,0,3,9,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138440 : Forces 13 101 11 [1,6,0,4,0,3,9,8,0,5,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78130 : Forces 13 101 10 [1,6,0,4,0,3,9,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step138436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138437⟩, True.intro⟩, step138438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138439⟩, True.intro⟩, step138440⟩, True.intro⟩
  decide +kernel

theorem step78131 : Forces 13 101 10 [1,6,0,4,0,3,0,8,9,5,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138441 : Forces 13 101 11 [1,6,0,4,0,3,0,8,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138442 : Forces 13 101 11 [1,6,10,4,0,3,0,8,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step138443 : Forces 13 101 11 [1,6,0,4,10,3,0,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step308358 : Forces 13 101 13 [1,6,0,4,0,3,10,8,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308359 : Forces 13 101 13 [1,6,12,4,0,3,10,8,0,5,9,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step308360 : Forces 13 101 13 [1,6,0,4,12,3,10,8,0,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step308361 : Forces 13 101 13 [1,6,0,4,0,3,10,8,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step215557 : Forces 13 101 12 [1,6,0,4,0,3,10,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step308358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308359⟩, True.intro⟩, step308360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138444 : Forces 13 101 11 [1,6,0,4,0,3,10,8,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step215557
  decide +kernel

theorem step138445 : Forces 13 101 11 [1,6,0,4,0,3,0,8,10,5,9,2] [] Required := by
  refine priced 10004 [(385,p 0x1528e622414834618830c2),(769,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78132 : Forces 13 101 10 [1,6,0,4,0,3,0,8,0,5,9,2] [] Required := by
  refine splitGap ?_ step138441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138442⟩, True.intro⟩, step138443⟩, True.intro⟩, step138444⟩, True.intro⟩, step138445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37041 : Forces 13 101 9 [1,6,0,4,0,3,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step78127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78128⟩, True.intro⟩, step78129⟩, True.intro⟩, step78130⟩, True.intro⟩, step78131⟩, True.intro⟩, step78132⟩, True.intro⟩
  decide +kernel

theorem step37042 : Forces 13 101 9 [1,6,0,4,0,3,0,0,8,5,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a862d265324e61e394834418820c2),(715,p 0x64c5a862d255120e61e394824418820c2)] ?_
  decide +kernel

theorem step78133 : Forces 13 101 10 [1,6,0,4,0,3,0,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78134 : Forces 13 101 10 [1,6,9,4,0,3,0,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step78135 : Forces 13 101 10 [1,6,0,4,9,3,0,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step215558 : Forces 13 101 12 [1,6,0,4,0,3,9,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step215559 : Forces 13 101 12 [1,6,11,4,0,3,9,0,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step215560 : Forces 13 101 12 [1,6,0,4,11,3,9,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step420197 : Forces 13 101 15 [1,6,0,4,0,3,9,11,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420198 : Forces 13 101 15 [1,6,14,4,0,3,9,11,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step447131 : Forces 13 101 17 [1,6,0,4,14,3,9,11,0,5,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447132 : Forces 13 101 17 [1,6,16,4,14,3,9,11,0,5,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step447133 : Forces 13 101 17 [1,6,0,4,14,3,9,11,16,5,8,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step439349 : Forces 13 101 16 [1,6,0,4,14,3,9,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step447131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420199 : Forces 13 101 15 [1,6,0,4,14,3,9,11,0,5,8,2] [] Required := by
  refine advance 9 12 ?_ step439349
  decide +kernel

theorem step420200 : Forces 13 101 15 [1,6,0,4,0,3,9,11,14,5,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step380589 : Forces 13 101 14 [1,6,0,4,0,3,9,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step420197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420198⟩, True.intro⟩, step420199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308362 : Forces 13 101 13 [1,6,0,4,0,3,9,11,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step380589
  decide +kernel

theorem step215561 : Forces 13 101 12 [1,6,0,4,0,3,9,11,0,5,8,2] [] Required := by
  refine advance 5 7 ?_ step308362
  decide +kernel

theorem step215562 : Forces 13 101 12 [1,6,0,4,0,3,9,0,11,5,8,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e21061e314824418820c2),(834,p 0x2a420e21061e314824418820c2),(833,p 0x8420314a)] ?_
  decide +kernel

theorem step138446 : Forces 13 101 11 [1,6,0,4,0,3,9,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step215558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215559⟩, True.intro⟩, step215560⟩, True.intro⟩, True.intro⟩, step215561⟩, step215562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78136 : Forces 13 101 10 [1,6,0,4,0,3,9,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step138446
  decide +kernel

theorem step215563 : Forces 13 101 12 [1,6,0,4,0,3,0,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215564 : Forces 13 101 12 [1,6,11,4,0,3,0,9,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step215565 : Forces 13 101 12 [1,6,0,4,11,3,0,9,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step308363 : Forces 13 101 13 [1,6,0,4,0,3,11,9,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308364 : Forces 13 101 13 [1,6,12,4,0,3,11,9,0,5,8,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step308365 : Forces 13 101 13 [1,6,0,4,12,3,11,9,0,5,8,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308366 : Forces 13 101 13 [1,6,0,4,0,3,11,9,12,5,8,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step215566 : Forces 13 101 12 [1,6,0,4,0,3,11,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step308363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308364⟩, True.intro⟩, step308365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215567 : Forces 13 101 12 [1,6,0,4,0,3,0,9,11,5,8,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a314824318818c2)] ?_
  decide +kernel

theorem step138447 : Forces 13 101 11 [1,6,0,4,0,3,0,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step215563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215564⟩, True.intro⟩, step215565⟩, True.intro⟩, step215566⟩, True.intro⟩, step215567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78137 : Forces 13 101 10 [1,6,0,4,0,3,0,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step138447
  decide +kernel

theorem step78138 : Forces 13 101 10 [1,6,0,4,0,3,0,0,9,5,8,2] [] Required := by
  refine priced 20 [(1,p 0x55320e61e314824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2),(1,p 0x5511ce61e314824318818c2)] ?_
  decide +kernel

theorem step37043 : Forces 13 101 9 [1,6,0,4,0,3,0,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step78133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78134⟩, True.intro⟩, step78135⟩, True.intro⟩, step78136⟩, step78137⟩, step78138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16599 : Forces 13 101 8 [1,6,0,4,0,3,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step37037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37038⟩, True.intro⟩, step37039⟩, True.intro⟩, step37040⟩, step37041⟩, step37042⟩, True.intro⟩, step37043⟩, True.intro⟩
  decide +kernel

theorem step7613 : Forces 13 101 7 [1,6,0,4,0,3,0,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step16599
  decide +kernel

theorem step7614 : Forces 13 101 7 [1,0,6,4,0,3,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(27,p 0xc98b51965930e622414820a31a3082),(245,p 0xc98b51965528e62241481ca31a3082),(27,p 0xc98b51965528e62241481ca3162882),(924,p 0xc98b51955120e61a314818a3122082),(380,p 0xc98b51545120e60e1882),(218,p 0xc5ac89e39cc)] ?_
  decide +kernel

theorem step7615 : Forces 13 101 7 [1,0,0,4,6,3,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step16600 : Forces 13 101 8 [1,0,0,4,0,3,6,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step16601 : Forces 13 101 8 [1,7,0,4,0,3,6,0,0,5,0,2] [] Required := by
  refine priced 10000 [(110,p 0x64c5a8cb2620e29062241483c618830c2),(1044,p 0x64c5a8caa4a0e21061e394824418820c2),(165,p 0x64c5a8aa6420e21061e394824418820c2),(219,p 0x64c5a8aa6420e21061e314824418820c2),(550,p 0xc5ac4210)] ?_
  decide +kernel

theorem step16602 : Forces 13 101 8 [1,0,7,4,0,3,6,0,0,5,0,2] [] Required := by
  refine priced 100 [(10,p 0x64c5a8caa520e25061e394818a3122082),(3,p 0x64c5a8aa2420e21061e314814a3122082),(2,p 0xc98b51544841c420c14a5122082),(5,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step16603 : Forces 13 101 8 [1,0,0,4,7,3,6,0,0,5,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step16604 : Forces 13 101 8 [1,0,0,4,0,3,6,7,0,5,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16605 : Forces 13 101 8 [1,0,0,4,0,3,6,0,7,5,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step16606 : Forces 13 101 8 [1,0,0,4,0,3,6,0,0,5,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7616 : Forces 13 101 7 [1,0,0,4,0,3,6,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16601⟩, step16602⟩, True.intro⟩, step16603⟩, True.intro⟩, True.intro⟩, step16604⟩, step16605⟩, True.intro⟩, step16606⟩, True.intro⟩
  decide +kernel

theorem step16607 : Forces 13 101 8 [1,0,0,4,0,3,0,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step78139 : Forces 13 101 10 [1,7,0,4,0,3,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78140 : Forces 13 101 10 [1,7,9,4,0,3,0,6,0,5,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step78141 : Forces 13 101 10 [1,7,0,4,9,3,0,6,0,5,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78142 : Forces 13 101 10 [1,7,0,4,0,3,9,6,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0524e292622414834418820c2),(2,p 0xc98b51529281e314824418820c2)] ?_
  decide +kernel

theorem step78143 : Forces 13 101 10 [1,7,0,4,0,3,0,6,9,5,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138448 : Forces 13 101 11 [1,7,0,4,0,3,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138449 : Forces 13 101 11 [1,7,10,4,0,3,0,6,0,5,9,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step138450 : Forces 13 101 11 [1,7,0,4,10,3,0,6,0,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step138451 : Forces 13 101 11 [1,7,0,4,0,3,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step138452 : Forces 13 101 11 [1,7,0,4,0,3,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step78144 : Forces 13 101 10 [1,7,0,4,0,3,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step138448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138449⟩, True.intro⟩, step138450⟩, True.intro⟩, step138451⟩, True.intro⟩, step138452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37044 : Forces 13 101 9 [1,7,0,4,0,3,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step78139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78140⟩, True.intro⟩, step78141⟩, True.intro⟩, step78142⟩, True.intro⟩, step78143⟩, True.intro⟩, step78144⟩, True.intro⟩
  decide +kernel

theorem step16608 : Forces 13 101 8 [1,7,0,4,0,3,0,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step37044
  decide +kernel

theorem step16609 : Forces 13 101 8 [1,0,7,4,0,3,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(476,p 0x64c5a8c98941528e622394818a3122082),(147,p 0x64c5a8c96941120e61a314818a3122082),(128,p 0x64c5a8a94941120e61a314814a3122082),(787,p 0x64c5a8a92941120e61a314814a3122082),(129,p 0xc98b51525282241cc18a5122082)] ?_
  decide +kernel

theorem step16610 : Forces 13 101 8 [1,0,0,4,7,3,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16611 : Forces 13 101 8 [1,0,0,4,0,3,7,6,0,5,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16612 : Forces 13 101 8 [1,0,0,4,0,3,0,6,7,5,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step37045 : Forces 13 101 9 [1,0,0,4,0,3,0,6,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step37046 : Forces 13 101 9 [1,8,0,4,0,3,0,6,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37047 : Forces 13 101 9 [1,0,8,4,0,3,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step37048 : Forces 13 101 9 [1,0,0,4,8,3,0,6,0,5,7,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step37049 : Forces 13 101 9 [1,0,0,4,0,3,8,6,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step37050 : Forces 13 101 9 [1,0,0,4,0,3,0,6,8,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step16613 : Forces 13 101 8 [1,0,0,4,0,3,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step37045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37046⟩, step37047⟩, True.intro⟩, step37048⟩, True.intro⟩, step37049⟩, True.intro⟩, step37050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7617 : Forces 13 101 7 [1,0,0,4,0,3,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step16607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16608⟩, step16609⟩, True.intro⟩, step16610⟩, True.intro⟩, step16611⟩, True.intro⟩, step16612⟩, True.intro⟩, step16613⟩, True.intro⟩
  decide +kernel

theorem step7618 : Forces 13 101 7 [1,0,0,4,0,3,0,0,6,5,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step16614 : Forces 13 101 8 [1,0,0,4,0,3,0,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step16615 : Forces 13 101 8 [1,7,0,4,0,3,0,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16616 : Forces 13 101 8 [1,0,7,4,0,3,0,0,0,5,6,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step16617 : Forces 13 101 8 [1,0,0,4,7,3,0,0,0,5,6,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step16618 : Forces 13 101 8 [1,0,0,4,0,3,7,0,0,5,6,2] [] Required := by
  refine priced 5001 [(139,p 0x1964c41c620c44829079a3082),(347,p 0x1954841c420c3c72904922082),(139,p 0x194c841c420c3c72904922082),(278,p 0x842038a1082),(69,p 0x21080a1082)] ?_
  decide +kernel

theorem step78145 : Forces 13 101 10 [1,0,0,4,0,3,0,7,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step308367 : Forces 13 101 13 [1,9,0,4,0,3,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308368 : Forces 13 101 13 [1,9,12,4,0,3,0,7,0,5,6,2] [] Required := by
  refine priced 10000 [(196,p 0x1931282641cc3c62903146),(196,p 0xc98941320e61a3148),(196,p 0xc94941120e61a3148),(1765,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step420201 : Forces 13 101 15 [1,9,0,4,12,3,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420202 : Forces 13 101 15 [1,9,14,4,12,3,0,7,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step420203 : Forces 13 101 15 [1,9,0,4,12,3,14,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step420204 : Forces 13 101 15 [1,9,0,4,12,3,0,7,14,5,6,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step380590 : Forces 13 101 14 [1,9,0,4,12,3,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step420201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420203⟩, True.intro⟩, step420204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308369 : Forces 13 101 13 [1,9,0,4,12,3,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step380590
  decide +kernel

theorem step420205 : Forces 13 101 15 [1,9,0,4,0,3,12,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step447134 : Forces 13 101 17 [1,9,14,4,0,3,12,7,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step447135 : Forces 13 101 17 [1,9,14,4,16,3,12,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step447136 : Forces 13 101 17 [1,9,14,4,0,3,12,7,16,5,6,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step439350 : Forces 13 101 16 [1,9,14,4,0,3,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step447134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420206 : Forces 13 101 15 [1,9,14,4,0,3,12,7,0,5,6,2] [] Required := by
  refine advance 5 7 ?_ step439350
  decide +kernel

theorem step447137 : Forces 13 101 17 [1,9,0,4,14,3,12,7,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447138 : Forces 13 101 17 [1,9,16,4,14,3,12,7,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step447139 : Forces 13 101 17 [1,9,0,4,14,3,12,7,16,5,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439351 : Forces 13 101 16 [1,9,0,4,14,3,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step447137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420207 : Forces 13 101 15 [1,9,0,4,14,3,12,7,0,5,6,2] [] Required := by
  refine advance 5 7 ?_ step439351
  decide +kernel

theorem step420208 : Forces 13 101 15 [1,9,0,4,0,3,12,7,14,5,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step380591 : Forces 13 101 14 [1,9,0,4,0,3,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step420205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420206⟩, True.intro⟩, step420207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308370 : Forces 13 101 13 [1,9,0,4,0,3,12,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step380591
  decide +kernel

theorem step308371 : Forces 13 101 13 [1,9,0,4,0,3,0,7,12,5,6,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step215568 : Forces 13 101 12 [1,9,0,4,0,3,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step308367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308368⟩, True.intro⟩, step308369⟩, True.intro⟩, step308370⟩, True.intro⟩, step308371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138453 : Forces 13 101 11 [1,9,0,4,0,3,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step215568
  decide +kernel

theorem step78146 : Forces 13 101 10 [1,9,0,4,0,3,0,7,0,5,6,2] [] Required := by
  refine advance 0 2 ?_ step138453
  decide +kernel

theorem step78147 : Forces 13 101 10 [1,0,9,4,0,3,0,7,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step78148 : Forces 13 101 10 [1,0,0,4,9,3,0,7,0,5,6,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step78149 : Forces 13 101 10 [1,0,0,4,0,3,9,7,0,5,6,2] [] Required := by
  refine priced 10002 [(667,p 0xc98940a49c524c4482906922082),(333,p 0x3252504482906922082),(2000,p 0x38a1082)] ?_
  decide +kernel

theorem step78150 : Forces 13 101 10 [1,0,0,4,0,3,0,7,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step37051 : Forces 13 101 9 [1,0,0,4,0,3,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step78145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78146⟩, step78147⟩, True.intro⟩, step78148⟩, True.intro⟩, step78149⟩, True.intro⟩, step78150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16619 : Forces 13 101 8 [1,0,0,4,0,3,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step37051
  decide +kernel

theorem step16620 : Forces 13 101 8 [1,0,0,4,0,3,0,0,7,5,6,2] [] Required := by
  refine priced 10001 [(182,p 0xcaa49cc4472905922082),(545,p 0xca641cc3c72905922082),(182,p 0x9a641cc3c62904922082),(546,p 0x9a241cc3c62904922082),(272,p 0x99e39cc34629048a1082)] ?_
  decide +kernel

theorem step7619 : Forces 13 101 7 [1,0,0,4,0,3,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step16614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16615⟩, step16616⟩, True.intro⟩, step16617⟩, True.intro⟩, step16618⟩, step16619⟩, step16620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2996 : Forces 13 101 6 [1,0,0,4,0,3,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7613⟩, step7614⟩, True.intro⟩, step7615⟩, True.intro⟩, step7616⟩, step7617⟩, step7618⟩, True.intro⟩, step7619⟩, True.intro⟩
  decide +kernel

theorem step7620 : Forces 13 101 7 [1,0,0,4,0,3,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step7621 : Forces 13 101 7 [1,6,0,4,0,3,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7622 : Forces 13 101 7 [1,0,6,4,0,3,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x6595d324e61e394818a3122082),(454,p 0x6594d324e61e314818a3122082),(455,p 0x6574d120e61a314814a3122082),(303,p 0x32aa6890730d14a4122082),(151,p 0x294a2239ce),(455,p 0x4210)] ?_
  decide +kernel

theorem step7623 : Forces 13 101 7 [1,0,0,4,6,3,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(244,p 0x65965324e610728839079a3082),(20,p 0x65965324e610728739069a3082),(468,p 0x65965324e61072873905962882),(244,p 0x6595d320e61072873905962882),(20,p 0x6594cf1ce60e72873905962882),(447,p 0x65344f1ce60a1082)] ?_
  decide +kernel

theorem step37052 : Forces 13 101 9 [1,0,0,4,0,3,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step37053 : Forces 13 101 9 [1,8,0,4,0,3,6,0,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step37054 : Forces 13 101 9 [1,0,8,4,0,3,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(1000,p 0x32caa4a0e25061e394818a3122082),(667,p 0x19553210710830d14a4122082),(333,p 0xa5284210)] ?_
  decide +kernel

theorem step37055 : Forces 13 101 9 [1,0,0,4,8,3,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(326,p 0x32cb2620e250612828841089e3882),(435,p 0x32ca64a0e21061082884107962882),(869,p 0x1955121070a1082)] ?_
  decide +kernel

theorem step138454 : Forces 13 101 11 [1,0,0,4,0,3,6,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step308372 : Forces 13 101 13 [1,10,0,4,0,3,6,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step380592 : Forces 13 101 14 [1,10,12,4,0,3,6,8,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step380593 : Forces 13 101 14 [1,10,12,4,13,3,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step380594 : Forces 13 101 14 [1,10,12,4,0,3,6,8,13,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step439352 : Forces 13 101 16 [1,10,12,4,0,3,6,8,0,13,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step439353 : Forces 13 101 16 [1,10,12,4,15,3,6,8,0,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step439354 : Forces 13 101 16 [1,10,12,4,0,3,6,8,15,13,5,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step420209 : Forces 13 101 15 [1,10,12,4,0,3,6,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step439352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380595 : Forces 13 101 14 [1,10,12,4,0,3,6,8,0,13,5,2] [] Required := by
  refine advance 6 8 ?_ step420209
  decide +kernel

theorem step308373 : Forces 13 101 13 [1,10,12,4,0,3,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step380592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380594⟩, step380595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308374 : Forces 13 101 13 [1,10,0,4,12,3,6,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step308375 : Forces 13 101 13 [1,10,0,4,0,3,6,8,12,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0xc98a48c520628e31462649483c618830c2),(741,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step308376 : Forces 13 101 13 [1,10,0,4,0,3,6,8,0,12,5,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step215569 : Forces 13 101 12 [1,10,0,4,0,3,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step308372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308373⟩, True.intro⟩, step308374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308375⟩, step308376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138455 : Forces 13 101 11 [1,10,0,4,0,3,6,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step215569
  decide +kernel

theorem step138456 : Forces 13 101 11 [1,0,10,4,0,3,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step138457 : Forces 13 101 11 [1,0,0,4,10,3,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step138458 : Forces 13 101 11 [1,0,0,4,0,3,6,8,10,0,5,2] [] Required := by
  refine priced 9997 [(163,p 0x19314918a40c51c628c4c92909a24082),(93,p 0x19314918a40c51c628c4c92906922082),(1026,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step138459 : Forces 13 101 11 [1,0,0,4,0,3,6,8,0,10,5,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step78151 : Forces 13 101 10 [1,0,0,4,0,3,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step138454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138455⟩, step138456⟩, True.intro⟩, step138457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138458⟩, step138459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37056 : Forces 13 101 9 [1,0,0,4,0,3,6,8,0,0,5,2] [] Required := by
  refine advance 5 7 ?_ step78151
  decide +kernel

theorem step37057 : Forces 13 101 9 [1,0,0,4,0,3,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(312,p 0x32629254941c4a0c3c72906922082),(626,p 0x32629254941c4a0c3c72904922082),(312,p 0x3262924c941c4a0c3c72904922082),(313,p 0x325a924c941c420c3c72904922082),(312,p 0xa1082)] ?_
  decide +kernel

theorem step138460 : Forces 13 101 11 [1,0,0,4,0,3,6,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step308377 : Forces 13 101 13 [1,10,0,4,0,3,6,0,0,8,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308378 : Forces 13 101 13 [1,10,12,4,0,3,6,0,0,8,5,2] [] Required := by
  refine priced 11 [(1,p 0xca64a0e21061e3948),(1,p 0xca6420e21061e3148),(2,p 0x4210)] ?_
  decide +kernel

theorem step308379 : Forces 13 101 13 [1,10,0,4,12,3,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step420210 : Forces 13 101 15 [1,10,0,4,0,3,6,12,0,8,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420211 : Forces 13 101 15 [1,10,14,4,0,3,6,12,0,8,5,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step420212 : Forces 13 101 15 [1,10,0,4,14,3,6,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step420213 : Forces 13 101 15 [1,10,0,4,0,3,6,12,14,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step380596 : Forces 13 101 14 [1,10,0,4,0,3,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step420210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420211⟩, True.intro⟩, step420212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308380 : Forces 13 101 13 [1,10,0,4,0,3,6,12,0,8,5,2] [] Required := by
  refine advance 9 11 ?_ step380596
  decide +kernel

theorem step308381 : Forces 13 101 13 [1,10,0,4,0,3,6,0,12,8,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step215570 : Forces 13 101 12 [1,10,0,4,0,3,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step308377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308378⟩, True.intro⟩, step308379⟩, True.intro⟩, True.intro⟩, step308380⟩, step308381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138461 : Forces 13 101 11 [1,10,0,4,0,3,6,0,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step215570
  decide +kernel

theorem step138462 : Forces 13 101 11 [1,0,10,4,0,3,6,0,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xcaa4a0e25061e394818a3122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step138463 : Forces 13 101 11 [1,0,0,4,10,3,6,0,0,8,5,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138464 : Forces 13 101 11 [1,0,0,4,0,3,6,10,0,8,5,2] [] Required := by
  refine priced 9998 [(476,p 0xc98940c49c624c4c829079a3082),(159,p 0x4a5234629048a1082),(1746,p 0x12948529448a1082)] ?_
  decide +kernel

theorem step138465 : Forces 13 101 11 [1,0,0,4,0,3,6,0,10,8,5,2] [] Required := by
  refine priced 10002 [(714,p 0x54941c4a0c3c72904922082),(357,p 0x4c941c420c3c72904922082),(358,p 0x4c941c420c3c62904922082),(357,p 0x4c841c420c3c629048e1882)] ?_
  decide +kernel

theorem step78152 : Forces 13 101 10 [1,0,0,4,0,3,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step138460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138461⟩, step138462⟩, True.intro⟩, step138463⟩, True.intro⟩, True.intro⟩, step138464⟩, step138465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37058 : Forces 13 101 9 [1,0,0,4,0,3,6,0,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step78152
  decide +kernel

theorem step16621 : Forces 13 101 8 [1,0,0,4,0,3,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step37052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37053⟩, step37054⟩, True.intro⟩, step37055⟩, True.intro⟩, True.intro⟩, step37056⟩, step37057⟩, step37058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7624 : Forces 13 101 7 [1,0,0,4,0,3,6,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16621
  decide +kernel

end Pure13L101
