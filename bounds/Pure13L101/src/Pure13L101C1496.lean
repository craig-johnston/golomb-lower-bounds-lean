import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8537 : Forces 13 101 7 [1,0,0,4,0,5,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc4472905962882),(1,p 0x19316a329a641cc3c62904922082),(1,p 0x19316a269a239cc34529038e1882)] ?_
  decide +kernel

theorem step41109 : Forces 13 101 9 [1,6,0,4,0,5,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step41110 : Forces 13 101 9 [1,6,8,4,0,5,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step41111 : Forces 13 101 9 [1,6,0,4,8,5,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8cb2a90730839441c834618830c2),(834,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step85269 : Forces 13 101 10 [1,6,0,4,0,5,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85270 : Forces 13 101 10 [1,6,9,4,0,5,8,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step85271 : Forces 13 101 10 [1,6,0,4,9,5,8,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step146554 : Forces 13 101 11 [1,6,0,4,0,5,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146555 : Forces 13 101 11 [1,6,10,4,0,5,8,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146556 : Forces 13 101 11 [1,6,0,4,10,5,8,9,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c98940a49c524c34518828c2),(1,p 0x3262d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step146557 : Forces 13 101 11 [1,6,0,4,0,5,8,9,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146558 : Forces 13 101 11 [1,6,0,4,0,5,8,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step85272 : Forces 13 101 10 [1,6,0,4,0,5,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146555⟩, True.intro⟩, step146556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146557⟩, True.intro⟩, step146558⟩, True.intro⟩
  decide +kernel

theorem step85273 : Forces 13 101 10 [1,6,0,4,0,5,8,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step146559 : Forces 13 101 11 [1,6,0,4,0,5,8,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step146560 : Forces 13 101 11 [1,6,10,4,0,5,8,0,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146561 : Forces 13 101 11 [1,6,0,4,10,5,8,0,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step441197 : Forces 13 101 16 [1,6,0,4,0,5,8,10,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441198 : Forces 13 101 16 [1,6,15,4,0,5,8,10,0,3,9,2] [] Required := by
  refine priced 9 [(1,p 0x1929281e3148),(1,p 0x1525281a3148)] ?_
  decide +kernel

theorem step448205 : Forces 13 101 17 [1,6,0,4,15,5,8,10,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448206 : Forces 13 101 17 [1,6,16,4,15,5,8,10,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step448207 : Forces 13 101 17 [1,6,0,4,15,5,8,10,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step441199 : Forces 13 101 16 [1,6,0,4,15,5,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step448205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441200 : Forces 13 101 16 [1,6,0,4,0,5,8,10,15,3,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step424088 : Forces 13 101 15 [1,6,0,4,0,5,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step441197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441198⟩, True.intro⟩, step441199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387366 : Forces 13 101 14 [1,6,0,4,0,5,8,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424088
  decide +kernel

theorem step318319 : Forces 13 101 13 [1,6,0,4,0,5,8,10,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step387366
  decide +kernel

theorem step225032 : Forces 13 101 12 [1,6,0,4,0,5,8,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318319
  decide +kernel

theorem step146562 : Forces 13 101 11 [1,6,0,4,0,5,8,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225032
  decide +kernel

theorem step146563 : Forces 13 101 11 [1,6,0,4,0,5,8,0,10,3,9,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step85274 : Forces 13 101 10 [1,6,0,4,0,5,8,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step146559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146560⟩, True.intro⟩, step146561⟩, True.intro⟩, True.intro⟩, step146562⟩, step146563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41112 : Forces 13 101 9 [1,6,0,4,0,5,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85270⟩, True.intro⟩, step85271⟩, True.intro⟩, True.intro⟩, step85272⟩, step85273⟩, True.intro⟩, step85274⟩, True.intro⟩
  decide +kernel

theorem step85275 : Forces 13 101 10 [1,6,0,4,0,5,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85276 : Forces 13 101 10 [1,6,9,4,0,5,0,8,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step85277 : Forces 13 101 10 [1,6,0,4,9,5,0,8,0,3,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step146564 : Forces 13 101 11 [1,6,0,4,0,5,9,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146565 : Forces 13 101 11 [1,6,10,4,0,5,9,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146566 : Forces 13 101 11 [1,6,0,4,10,5,9,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step146567 : Forces 13 101 11 [1,6,0,4,0,5,9,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step225033 : Forces 13 101 12 [1,6,0,4,0,5,9,8,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step225034 : Forces 13 101 12 [1,6,11,4,0,5,9,8,0,3,10,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step225035 : Forces 13 101 12 [1,6,0,4,11,5,9,8,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step225036 : Forces 13 101 12 [1,6,0,4,0,5,9,8,11,3,10,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step146568 : Forces 13 101 11 [1,6,0,4,0,5,9,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step225033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225034⟩, True.intro⟩, step225035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85278 : Forces 13 101 10 [1,6,0,4,0,5,9,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146565⟩, True.intro⟩, step146566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146567⟩, True.intro⟩, step146568⟩, True.intro⟩
  decide +kernel

theorem step85279 : Forces 13 101 10 [1,6,0,4,0,5,0,8,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146569 : Forces 13 101 11 [1,6,0,4,0,5,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146570 : Forces 13 101 11 [1,6,10,4,0,5,0,8,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146571 : Forces 13 101 11 [1,6,0,4,10,5,0,8,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387367 : Forces 13 101 14 [1,6,0,4,0,5,10,8,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387368 : Forces 13 101 14 [1,6,13,4,0,5,10,8,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step387369 : Forces 13 101 14 [1,6,0,4,13,5,10,8,0,3,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step387370 : Forces 13 101 14 [1,6,0,4,0,5,10,8,13,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step318320 : Forces 13 101 13 [1,6,0,4,0,5,10,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step387367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387368⟩, True.intro⟩, step387369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225037 : Forces 13 101 12 [1,6,0,4,0,5,10,8,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318320
  decide +kernel

theorem step146572 : Forces 13 101 11 [1,6,0,4,0,5,10,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225037
  decide +kernel

theorem step146573 : Forces 13 101 11 [1,6,0,4,0,5,0,8,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85280 : Forces 13 101 10 [1,6,0,4,0,5,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step146569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146570⟩, True.intro⟩, step146571⟩, True.intro⟩, step146572⟩, True.intro⟩, step146573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41113 : Forces 13 101 9 [1,6,0,4,0,5,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step85275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85276⟩, True.intro⟩, step85277⟩, True.intro⟩, step85278⟩, True.intro⟩, step85279⟩, True.intro⟩, step85280⟩, True.intro⟩
  decide +kernel

theorem step41114 : Forces 13 101 9 [1,6,0,4,0,5,0,0,8,3,0,2] [] Required := by
  refine priced 10001 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d255120e61e314824418820c2),(312,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step85281 : Forces 13 101 10 [1,6,0,4,0,5,0,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85282 : Forces 13 101 10 [1,6,9,4,0,5,0,0,0,3,8,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step85283 : Forces 13 101 10 [1,6,0,4,9,5,0,0,0,3,8,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step85284 : Forces 13 101 10 [1,6,0,4,0,5,9,0,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step318321 : Forces 13 101 13 [1,6,0,4,0,5,0,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318322 : Forces 13 101 13 [1,6,12,4,0,5,0,9,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step424089 : Forces 13 101 15 [1,6,0,4,12,5,0,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step424090 : Forces 13 101 15 [1,6,14,4,12,5,0,9,0,3,8,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step441201 : Forces 13 101 16 [1,6,0,4,12,5,14,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441202 : Forces 13 101 16 [1,6,15,4,12,5,14,9,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step441203 : Forces 13 101 16 [1,6,0,4,12,5,14,9,15,3,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step424091 : Forces 13 101 15 [1,6,0,4,12,5,14,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424092 : Forces 13 101 15 [1,6,0,4,12,5,0,9,14,3,8,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step387371 : Forces 13 101 14 [1,6,0,4,12,5,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424091⟩, True.intro⟩, step424092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318323 : Forces 13 101 13 [1,6,0,4,12,5,0,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387371
  decide +kernel

theorem step424093 : Forces 13 101 15 [1,6,0,4,0,5,12,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step424094 : Forces 13 101 15 [1,6,14,4,0,5,12,9,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step441204 : Forces 13 101 16 [1,6,0,4,14,5,12,9,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441205 : Forces 13 101 16 [1,6,15,4,14,5,12,9,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step441206 : Forces 13 101 16 [1,6,0,4,14,5,12,9,15,3,8,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step424095 : Forces 13 101 15 [1,6,0,4,14,5,12,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step441204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424096 : Forces 13 101 15 [1,6,0,4,0,5,12,9,14,3,8,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step387372 : Forces 13 101 14 [1,6,0,4,0,5,12,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step424093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424094⟩, True.intro⟩, step424095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318324 : Forces 13 101 13 [1,6,0,4,0,5,12,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387372
  decide +kernel

theorem step318325 : Forces 13 101 13 [1,6,0,4,0,5,0,9,12,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step225038 : Forces 13 101 12 [1,6,0,4,0,5,0,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318322⟩, True.intro⟩, step318323⟩, True.intro⟩, step318324⟩, True.intro⟩, step318325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146574 : Forces 13 101 11 [1,6,0,4,0,5,0,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step225038
  decide +kernel

theorem step85285 : Forces 13 101 10 [1,6,0,4,0,5,0,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146574
  decide +kernel

theorem step85286 : Forces 13 101 10 [1,6,0,4,0,5,0,0,9,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x5d324e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step41115 : Forces 13 101 9 [1,6,0,4,0,5,0,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step85281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85282⟩, True.intro⟩, step85283⟩, True.intro⟩, step85284⟩, step85285⟩, step85286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18521 : Forces 13 101 8 [1,6,0,4,0,5,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step41109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41110⟩, True.intro⟩, step41111⟩, True.intro⟩, step41112⟩, step41113⟩, step41114⟩, True.intro⟩, step41115⟩, True.intro⟩
  decide +kernel

theorem step8538 : Forces 13 101 7 [1,6,0,4,0,5,0,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18521
  decide +kernel

theorem step8539 : Forces 13 101 7 [1,0,6,4,0,5,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(185,p 0xc98b51965930e622414820a31a3082),(906,p 0xc98b51955120e61e314818a3122082),(205,p 0x64c5a8baa890730d14a4122082),(83,p 0x19316a2a8a241cc14a5122082),(164,p 0xc98b51545120e60e1882),(83,p 0xc98b51345120e60e1882)] ?_
  decide +kernel

theorem step8540 : Forces 13 101 7 [1,0,0,4,6,5,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(433,p 0xc98b51965324e610728839069a3082),(34,p 0xc98b51965324e61072873905962882),(433,p 0xc98b51965320e61072873905962882),(300,p 0xc98b5154511ce60e728739048a1082),(400,p 0x3262d44d11ce70a1082)] ?_
  decide +kernel

theorem step18522 : Forces 13 101 8 [1,0,0,4,0,5,6,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step85287 : Forces 13 101 10 [1,7,0,4,0,5,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step85288 : Forces 13 101 10 [1,7,9,4,0,5,6,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step85289 : Forces 13 101 10 [1,7,0,4,9,5,6,0,0,3,0,2] [] Required := by
  refine priced 10003 [(455,p 0x3262d4659290714830841442083c618830c2),(454,p 0xc98b51954841c420c2c418820c2),(909,p 0xc98b51544841c18c6)] ?_
  decide +kernel

theorem step146575 : Forces 13 101 11 [1,7,0,4,0,5,6,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146576 : Forces 13 101 11 [1,7,10,4,0,5,6,9,0,3,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a326250292714931120a40e51862883142),(1389,p 0xc98b51529281a2948),(555,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step146577 : Forces 13 101 11 [1,7,0,4,10,5,6,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step146578 : Forces 13 101 11 [1,7,0,4,0,5,6,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146579 : Forces 13 101 11 [1,7,0,4,0,5,6,9,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step85290 : Forces 13 101 10 [1,7,0,4,0,5,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146576⟩, True.intro⟩, step146577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146578⟩, True.intro⟩, step146579⟩, True.intro⟩
  decide +kernel

theorem step85291 : Forces 13 101 10 [1,7,0,4,0,5,6,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step85292 : Forces 13 101 10 [1,7,0,4,0,5,6,0,0,3,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step41116 : Forces 13 101 9 [1,7,0,4,0,5,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step85287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85288⟩, True.intro⟩, step85289⟩, True.intro⟩, True.intro⟩, step85290⟩, step85291⟩, True.intro⟩, step85292⟩, True.intro⟩
  decide +kernel

theorem step18523 : Forces 13 101 8 [1,7,0,4,0,5,6,0,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41116
  decide +kernel

theorem step18524 : Forces 13 101 8 [1,0,7,4,0,5,6,0,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step18525 : Forces 13 101 8 [1,0,0,4,7,5,6,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 11 ?_
  decide +kernel

theorem step18526 : Forces 13 101 8 [1,0,0,4,0,5,6,7,0,3,0,2] [] Required := by
  refine priced 10005 [(442,p 0x64c5a8c98940c49c524c44829079a3082),(221,p 0x64c5a8c98940c49c524c4482906962882),(241,p 0x19316a2a4a503452904922082),(602,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18527 : Forces 13 101 8 [1,0,0,4,0,5,6,0,7,3,0,2] [] Required := by
  refine priced 9999 [(244,p 0x64c5a862d264a41c520c4472905922082),(976,p 0x64c5a862d254941c420c3c72905922082),(243,p 0x64c5a862d24c941c420c3c62904922082)] ?_
  decide +kernel

theorem step18528 : Forces 13 101 8 [1,0,0,4,0,5,6,0,0,3,7,2] [] Required := by
  refine priced 5001 [(139,p 0x1964c41c620c44829079a3082),(347,p 0x1954841c420c3c72904922082),(139,p 0x194c841c420c3c72904922082),(278,p 0x842038a1082),(69,p 0x21080a1082)] ?_
  decide +kernel

theorem step8541 : Forces 13 101 7 [1,0,0,4,0,5,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step18522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18523⟩, step18524⟩, True.intro⟩, step18525⟩, True.intro⟩, True.intro⟩, step18526⟩, step18527⟩, True.intro⟩, step18528⟩, True.intro⟩
  decide +kernel

theorem step18529 : Forces 13 101 8 [1,0,0,4,0,5,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step85293 : Forces 13 101 10 [1,7,0,4,0,5,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85294 : Forces 13 101 10 [1,7,9,4,0,5,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step85295 : Forces 13 101 10 [1,7,0,4,9,5,0,6,0,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x3262d464c4a0a94730839441c83c618830c2),(454,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step146580 : Forces 13 101 11 [1,7,0,4,0,5,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146581 : Forces 13 101 11 [1,7,10,4,0,5,9,6,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step146582 : Forces 13 101 11 [1,7,0,4,10,5,9,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step146583 : Forces 13 101 11 [1,7,0,4,0,5,9,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146584 : Forces 13 101 11 [1,7,0,4,0,5,9,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step85296 : Forces 13 101 10 [1,7,0,4,0,5,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146581⟩, True.intro⟩, step146582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146583⟩, True.intro⟩, step146584⟩, True.intro⟩
  decide +kernel

theorem step85297 : Forces 13 101 10 [1,7,0,4,0,5,0,6,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146585 : Forces 13 101 11 [1,7,0,4,0,5,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146586 : Forces 13 101 11 [1,7,10,4,0,5,0,6,0,3,9,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step146587 : Forces 13 101 11 [1,7,0,4,10,5,0,6,0,3,9,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step387373 : Forces 13 101 14 [1,7,0,4,0,5,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387374 : Forces 13 101 14 [1,7,13,4,0,5,10,6,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step387375 : Forces 13 101 14 [1,7,0,4,13,5,10,6,0,3,9,2] [] Required := by
  refine priced 9997 [(833,p 0xc98940a49c524c34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step387376 : Forces 13 101 14 [1,7,0,4,0,5,10,6,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step318326 : Forces 13 101 13 [1,7,0,4,0,5,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387374⟩, True.intro⟩, step387375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225039 : Forces 13 101 12 [1,7,0,4,0,5,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318326
  decide +kernel

theorem step146588 : Forces 13 101 11 [1,7,0,4,0,5,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step225039
  decide +kernel

theorem step146589 : Forces 13 101 11 [1,7,0,4,0,5,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85298 : Forces 13 101 10 [1,7,0,4,0,5,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146586⟩, True.intro⟩, step146587⟩, True.intro⟩, step146588⟩, True.intro⟩, step146589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41117 : Forces 13 101 9 [1,7,0,4,0,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85294⟩, True.intro⟩, step85295⟩, True.intro⟩, step85296⟩, True.intro⟩, step85297⟩, True.intro⟩, step85298⟩, True.intro⟩
  decide +kernel

theorem step18530 : Forces 13 101 8 [1,7,0,4,0,5,0,6,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41117
  decide +kernel

theorem step18531 : Forces 13 101 8 [1,0,7,4,0,5,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step18532 : Forces 13 101 8 [1,0,0,4,7,5,0,6,0,3,0,2] [] Required := by
  refine priced 9999 [(667,p 0x64c5a8c98941528e612728839069a3082),(166,p 0x64c5a8c98941120e610728839069a3082),(834,p 0x316b0a1082)] ?_
  decide +kernel

theorem step18533 : Forces 13 101 8 [1,0,0,4,0,5,7,6,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step18534 : Forces 13 101 8 [1,0,0,4,0,5,0,6,7,3,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step41118 : Forces 13 101 9 [1,0,0,4,0,5,0,6,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step41119 : Forces 13 101 9 [1,8,0,4,0,5,0,6,0,3,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step41120 : Forces 13 101 9 [1,0,8,4,0,5,0,6,0,3,7,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step41121 : Forces 13 101 9 [1,0,0,4,8,5,0,6,0,3,7,2] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step41122 : Forces 13 101 9 [1,0,0,4,0,5,8,6,0,3,7,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940c49c4a4c4482906962882),(385,p 0x2c529048a1082),(1538,p 0x38a1082)] ?_
  decide +kernel

theorem step41123 : Forces 13 101 9 [1,0,0,4,0,5,0,6,8,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step18535 : Forces 13 101 8 [1,0,0,4,0,5,0,6,0,3,7,2] [] Required := by
  refine splitGap ?_ step41118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41119⟩, step41120⟩, True.intro⟩, step41121⟩, True.intro⟩, step41122⟩, True.intro⟩, step41123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8542 : Forces 13 101 7 [1,0,0,4,0,5,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step18529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18530⟩, step18531⟩, True.intro⟩, step18532⟩, True.intro⟩, step18533⟩, True.intro⟩, step18534⟩, True.intro⟩, step18535⟩, True.intro⟩
  decide +kernel

theorem step8543 : Forces 13 101 7 [1,0,0,4,0,5,0,0,6,3,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step18536 : Forces 13 101 8 [1,0,0,4,0,5,0,0,0,3,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step18537 : Forces 13 101 8 [1,7,0,4,0,5,0,0,0,3,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step18538 : Forces 13 101 8 [1,0,7,4,0,5,0,0,0,3,6,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step18539 : Forces 13 101 8 [1,0,0,4,7,5,0,0,0,3,6,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step18540 : Forces 13 101 8 [1,0,0,4,0,5,7,0,0,3,6,2] [] Required := by
  refine priced 5001 [(139,p 0x1964c41c620c44829079a3082),(347,p 0x1954841c420c3c72904922082),(139,p 0x194c841c420c3c72904922082),(278,p 0x842038a1082),(69,p 0x21080a1082)] ?_
  decide +kernel

theorem step146590 : Forces 13 101 11 [1,0,0,4,0,5,0,7,0,3,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step146591 : Forces 13 101 11 [1,10,0,4,0,5,0,7,0,3,6,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step146592 : Forces 13 101 11 [1,0,10,4,0,5,0,7,0,3,6,2] [] Required := by
  refine priced 10002 [(1111,p 0xc94941120e61e314818a3122082),(556,p 0x64a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step146593 : Forces 13 101 11 [1,0,0,4,10,5,0,7,0,3,6,2] [] Required := by
  refine priced 10003 [(215,p 0xc98941320e610728839079a3082),(858,p 0xc98941320e61072883906922082),(43,p 0x3262504473986922082)] ?_
  decide +kernel

theorem step146594 : Forces 13 101 11 [1,0,0,4,0,5,10,7,0,3,6,2] [] Required := by
  refine priced 10000 [(909,p 0xc98940a49c4a4c4482906922082),(909,p 0x529448a1082),(909,p 0x38a1082),(455,p 0xa1082)] ?_
  decide +kernel

theorem step146595 : Forces 13 101 11 [1,0,0,4,0,5,0,7,10,3,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step85299 : Forces 13 101 10 [1,0,0,4,0,5,0,7,0,3,6,2] [] Required := by
  refine splitGap ?_ step146590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step146591⟩, step146592⟩, True.intro⟩, step146593⟩, True.intro⟩, step146594⟩, True.intro⟩, step146595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41124 : Forces 13 101 9 [1,0,0,4,0,5,0,7,0,3,6,2] [] Required := by
  refine advance 9 11 ?_ step85299
  decide +kernel

theorem step18541 : Forces 13 101 8 [1,0,0,4,0,5,0,7,0,3,6,2] [] Required := by
  refine advance 10 12 ?_ step41124
  decide +kernel

theorem step18542 : Forces 13 101 8 [1,0,0,4,0,5,0,0,7,3,6,2] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4c829079a3082),(128,p 0xcae59cc44829069a3082),(45,p 0xcaa51cc44729069a3082),(21,p 0xca241cc4472906922082),(12,p 0xca241cc4462904922082),(145,p 0xca241cc3c62904922082),(762,p 0xaa241cc3c62904922082),(21,p 0xaa241cc3c629048e1882),(157,p 0xaa241cc3c629038e1882),(20,p 0x9a241cc3c629038e1882),(140,p 0x8a241cc3c629038e1882),(66,p 0x22890730629438e1882),(140,p 0x2278e730629438e1882)] ?_
  decide +kernel

theorem step8544 : Forces 13 101 7 [1,0,0,4,0,5,0,0,0,3,6,2] [] Required := by
  refine splitGap ?_ step18536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18537⟩, step18538⟩, True.intro⟩, step18539⟩, True.intro⟩, step18540⟩, step18541⟩, step18542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3258 : Forces 13 101 6 [1,0,0,4,0,5,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step8537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8538⟩, step8539⟩, True.intro⟩, step8540⟩, True.intro⟩, step8541⟩, step8542⟩, step8543⟩, True.intro⟩, step8544⟩, True.intro⟩
  decide +kernel

end Pure13L101
