import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32274 : Forces 14 118 11 [1,3,0,8,0,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32275 : Forces 14 118 11 [1,3,10,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd96b5154c841c79a2948),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step60360 : Forces 14 118 12 [1,3,0,8,10,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60361 : Forces 14 118 12 [1,3,11,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step104070 : Forces 14 118 13 [1,3,0,8,10,11,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104071 : Forces 14 118 13 [1,3,12,8,10,11,6,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step104072 : Forces 14 118 13 [1,3,0,8,10,11,6,12,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step104073 : Forces 14 118 13 [1,3,0,8,10,11,6,0,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step104074 : Forces 14 118 13 [1,3,0,8,10,11,6,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60362 : Forces 14 118 12 [1,3,0,8,10,11,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104072⟩, step104073⟩, True.intro⟩, step104074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104075 : Forces 14 118 13 [1,3,0,8,10,0,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104076 : Forces 14 118 13 [1,3,12,8,10,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step104077 : Forces 14 118 13 [1,3,0,8,10,12,6,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step104078 : Forces 14 118 13 [1,3,0,8,10,0,6,11,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104079 : Forces 14 118 13 [1,3,0,8,10,0,6,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60363 : Forces 14 118 12 [1,3,0,8,10,0,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104076⟩, True.intro⟩, True.intro⟩, step104077⟩, True.intro⟩, True.intro⟩, step104078⟩, True.intro⟩, step104079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60364 : Forces 14 118 12 [1,3,0,8,10,0,6,0,11,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step60365 : Forces 14 118 12 [1,3,0,8,10,0,6,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32276 : Forces 14 118 11 [1,3,0,8,10,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60361⟩, True.intro⟩, True.intro⟩, step60362⟩, True.intro⟩, step60363⟩, step60364⟩, True.intro⟩, step60365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60366 : Forces 14 118 12 [1,3,0,8,0,10,6,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step60367 : Forces 14 118 12 [1,3,11,8,0,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad45d5290712830f1ca40a51852882942),(334,p 0x366ad45d5250710830f1ca40a51852882942),(1333,p 0x6cb5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step104080 : Forces 14 118 13 [1,3,0,8,11,10,6,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104081 : Forces 14 118 13 [1,3,12,8,11,10,6,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144086 : Forces 14 118 14 [1,3,0,8,11,10,6,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144087 : Forces 14 118 14 [1,3,13,8,11,10,6,12,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144088 : Forces 14 118 14 [1,3,0,8,11,10,6,12,13,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144089 : Forces 14 118 14 [1,3,0,8,11,10,6,12,0,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104082 : Forces 14 118 13 [1,3,0,8,11,10,6,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144088⟩, True.intro⟩, step144089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104083 : Forces 14 118 13 [1,3,0,8,11,10,6,0,12,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step104084 : Forces 14 118 13 [1,3,0,8,11,10,6,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60368 : Forces 14 118 12 [1,3,0,8,11,10,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104082⟩, step104083⟩, True.intro⟩, step104084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104085 : Forces 14 118 13 [1,3,0,8,0,10,6,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104086 : Forces 14 118 13 [1,3,12,8,0,10,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144090 : Forces 14 118 14 [1,3,0,8,12,10,6,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144091 : Forces 14 118 14 [1,3,13,8,12,10,6,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step144092 : Forces 14 118 14 [1,3,0,8,12,10,6,11,13,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step144093 : Forces 14 118 14 [1,3,0,8,12,10,6,11,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104087 : Forces 14 118 13 [1,3,0,8,12,10,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144092⟩, True.intro⟩, step144093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144094 : Forces 14 118 14 [1,3,0,8,0,10,6,11,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144095 : Forces 14 118 14 [1,3,13,8,0,10,6,11,12,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step144096 : Forces 14 118 14 [1,3,0,8,13,10,6,11,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144097 : Forces 14 118 14 [1,3,0,8,0,10,6,11,12,9,13,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step104088 : Forces 14 118 13 [1,3,0,8,0,10,6,11,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144095⟩, True.intro⟩, step144096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104089 : Forces 14 118 13 [1,3,0,8,0,10,6,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step60369 : Forces 14 118 12 [1,3,0,8,0,10,6,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104086⟩, True.intro⟩, step104087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104088⟩, True.intro⟩, step104089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104090 : Forces 14 118 13 [1,3,0,8,0,10,6,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104091 : Forces 14 118 13 [1,3,12,8,0,10,6,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step104092 : Forces 14 118 13 [1,3,0,8,12,10,6,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step144098 : Forces 14 118 14 [1,3,0,8,0,10,6,12,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144099 : Forces 14 118 14 [1,3,13,8,0,10,6,12,11,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144100 : Forces 14 118 14 [1,3,0,8,13,10,6,12,11,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step144101 : Forces 14 118 14 [1,3,0,8,0,10,6,12,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104093 : Forces 14 118 13 [1,3,0,8,0,10,6,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144099⟩, True.intro⟩, step144100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104094 : Forces 14 118 13 [1,3,0,8,0,10,6,0,11,9,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60370 : Forces 14 118 12 [1,3,0,8,0,10,6,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step104090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104091⟩, True.intro⟩, step104092⟩, True.intro⟩, True.intro⟩, step104093⟩, True.intro⟩, True.intro⟩, step104094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60371 : Forces 14 118 12 [1,3,0,8,0,10,6,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32277 : Forces 14 118 11 [1,3,0,8,0,10,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60367⟩, True.intro⟩, step60368⟩, True.intro⟩, True.intro⟩, step60369⟩, step60370⟩, True.intro⟩, step60371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60372 : Forces 14 118 12 [1,3,0,8,0,0,6,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step60373 : Forces 14 118 12 [1,3,11,8,0,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad454a4a0524e44f18a40a51852882942),(715,p 0x6cb5a8a94940949c89a2948),(714,p 0x365ad45494a079a2948)] ?_
  decide +kernel

theorem step104095 : Forces 14 118 13 [1,3,0,8,11,0,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104096 : Forces 14 118 13 [1,3,12,8,11,0,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144102 : Forces 14 118 14 [1,3,0,8,11,12,6,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144103 : Forces 14 118 14 [1,3,13,8,11,12,6,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144104 : Forces 14 118 14 [1,3,0,8,11,12,6,10,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step144105 : Forces 14 118 14 [1,3,0,8,11,12,6,10,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104097 : Forces 14 118 13 [1,3,0,8,11,12,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144104⟩, True.intro⟩, step144105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104098 : Forces 14 118 13 [1,3,0,8,11,0,6,10,12,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104099 : Forces 14 118 13 [1,3,0,8,11,0,6,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60374 : Forces 14 118 12 [1,3,0,8,11,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104096⟩, True.intro⟩, True.intro⟩, step104097⟩, True.intro⟩, True.intro⟩, step104098⟩, True.intro⟩, step104099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104100 : Forces 14 118 13 [1,3,0,8,0,11,6,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104101 : Forces 14 118 13 [1,3,12,8,0,11,6,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144106 : Forces 14 118 14 [1,3,0,8,12,11,6,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144107 : Forces 14 118 14 [1,3,13,8,12,11,6,10,0,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144108 : Forces 14 118 14 [1,3,0,8,12,11,6,10,13,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step144109 : Forces 14 118 14 [1,3,0,8,12,11,6,10,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104102 : Forces 14 118 13 [1,3,0,8,12,11,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step144106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144108⟩, True.intro⟩, step144109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144110 : Forces 14 118 14 [1,3,0,8,0,11,6,10,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144111 : Forces 14 118 14 [1,3,13,8,0,11,6,10,12,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step144112 : Forces 14 118 14 [1,3,0,8,13,11,6,10,12,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144113 : Forces 14 118 14 [1,3,0,8,0,11,6,10,12,9,13,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step104103 : Forces 14 118 13 [1,3,0,8,0,11,6,10,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step144110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144111⟩, True.intro⟩, step144112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104104 : Forces 14 118 13 [1,3,0,8,0,11,6,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60375 : Forces 14 118 12 [1,3,0,8,0,11,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step104100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104101⟩, True.intro⟩, step104102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104103⟩, True.intro⟩, step104104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104105 : Forces 14 118 13 [1,3,0,8,0,0,6,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104106 : Forces 14 118 13 [1,3,12,8,0,0,6,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step104107 : Forces 14 118 13 [1,3,0,8,12,0,6,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step144114 : Forces 14 118 14 [1,3,0,8,0,12,6,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144115 : Forces 14 118 14 [1,3,13,8,0,12,6,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step144116 : Forces 14 118 14 [1,3,0,8,13,12,6,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144117 : Forces 14 118 14 [1,3,0,8,0,12,6,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step104108 : Forces 14 118 13 [1,3,0,8,0,12,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step144114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144115⟩, True.intro⟩, step144116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104109 : Forces 14 118 13 [1,3,0,8,0,0,6,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step60376 : Forces 14 118 12 [1,3,0,8,0,0,6,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step104105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104106⟩, True.intro⟩, step104107⟩, step104108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60377 : Forces 14 118 12 [1,3,0,8,0,0,6,10,0,9,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32278 : Forces 14 118 11 [1,3,0,8,0,0,6,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step60372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60373⟩, True.intro⟩, step60374⟩, step60375⟩, True.intro⟩, True.intro⟩, step60376⟩, True.intro⟩, step60377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60378 : Forces 14 118 12 [1,3,0,8,0,0,6,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step60379 : Forces 14 118 12 [1,3,11,8,0,0,6,0,10,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step60380 : Forces 14 118 12 [1,3,0,8,11,0,6,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step104110 : Forces 14 118 13 [1,3,0,8,0,11,6,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step144118 : Forces 14 118 14 [1,3,12,8,0,11,6,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step144119 : Forces 14 118 14 [1,3,12,8,13,11,6,0,10,9,0,5,2] [] Required := by
  refine collision 0 4 4 6 24 ?_
  decide +kernel

theorem step144120 : Forces 14 118 14 [1,3,12,8,0,11,6,13,10,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step144121 : Forces 14 118 14 [1,3,12,8,0,11,6,0,10,9,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step104111 : Forces 14 118 13 [1,3,12,8,0,11,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144119⟩, True.intro⟩, True.intro⟩, step144120⟩, True.intro⟩, True.intro⟩, step144121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104112 : Forces 14 118 13 [1,3,0,8,12,11,6,0,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step144122 : Forces 14 118 14 [1,3,0,8,0,11,6,12,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144123 : Forces 14 118 14 [1,3,13,8,0,11,6,12,10,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144124 : Forces 14 118 14 [1,3,0,8,13,11,6,12,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144125 : Forces 14 118 14 [1,3,0,8,0,11,6,12,10,9,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104113 : Forces 14 118 13 [1,3,0,8,0,11,6,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144123⟩, True.intro⟩, step144124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104114 : Forces 14 118 13 [1,3,0,8,0,11,6,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60381 : Forces 14 118 12 [1,3,0,8,0,11,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step104110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104111⟩, True.intro⟩, step104112⟩, True.intro⟩, True.intro⟩, step104113⟩, True.intro⟩, True.intro⟩, step104114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104115 : Forces 14 118 13 [1,3,0,8,0,0,6,11,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104116 : Forces 14 118 13 [1,3,12,8,0,0,6,11,10,9,0,5,2] [] Required := by
  refine priced 9998 [(263,p 0x6cd5a862d24cf1ca40a51852882942),(263,p 0x6cd5a85ad24cf1ca40a51852882942),(263,p 0x6cd5a85ad244f18a40a51852882942),(1053,p 0x6cb5a889a2948)] ?_
  decide +kernel

theorem step104117 : Forces 14 118 13 [1,3,0,8,12,0,6,11,10,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step144126 : Forces 14 118 14 [1,3,0,8,0,12,6,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144127 : Forces 14 118 14 [1,3,13,8,0,12,6,11,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step144128 : Forces 14 118 14 [1,3,0,8,13,12,6,11,10,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144129 : Forces 14 118 14 [1,3,0,8,0,12,6,11,10,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104118 : Forces 14 118 13 [1,3,0,8,0,12,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step144126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144127⟩, True.intro⟩, step144128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104119 : Forces 14 118 13 [1,3,0,8,0,0,6,11,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step60382 : Forces 14 118 12 [1,3,0,8,0,0,6,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step104115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104116⟩, True.intro⟩, step104117⟩, step104118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60383 : Forces 14 118 12 [1,3,0,8,0,0,6,0,10,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step32279 : Forces 14 118 11 [1,3,0,8,0,0,6,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step60378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60379⟩, True.intro⟩, step60380⟩, step60381⟩, True.intro⟩, step60382⟩, True.intro⟩, True.intro⟩, step60383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60384 : Forces 14 118 12 [1,3,0,8,0,0,6,0,0,9,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c9a2394834518828c2),(2,p 0x1554941c89e314824418820c2),(2,p 0x4d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step60385 : Forces 14 118 12 [1,3,11,8,0,0,6,0,0,9,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step60386 : Forces 14 118 12 [1,3,0,8,11,0,6,0,0,9,10,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step60387 : Forces 14 118 12 [1,3,0,8,0,11,6,0,0,9,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step60388 : Forces 14 118 12 [1,3,0,8,0,0,6,11,0,9,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step60389 : Forces 14 118 12 [1,3,0,8,0,0,6,0,11,9,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step32280 : Forces 14 118 11 [1,3,0,8,0,0,6,0,0,9,10,5,2] [] Required := by
  refine splitGap ?_ step60384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60385⟩, True.intro⟩, step60386⟩, step60387⟩, True.intro⟩, step60388⟩, step60389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17430 : Forces 14 118 10 [1,3,0,8,0,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32275⟩, True.intro⟩, step32276⟩, step32277⟩, True.intro⟩, step32278⟩, step32279⟩, True.intro⟩, step32280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32281 : Forces 14 118 11 [1,3,0,8,0,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32282 : Forces 14 118 11 [1,3,10,8,0,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step60390 : Forces 14 118 12 [1,3,0,8,10,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60391 : Forces 14 118 12 [1,3,11,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step104120 : Forces 14 118 13 [1,3,0,8,10,11,6,0,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6b948389418420a34518828c2),(2,p 0x6d554941c420c24418820c2),(2,p 0x2a9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104121 : Forces 14 118 13 [1,3,12,8,10,11,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step104122 : Forces 14 118 13 [1,3,0,8,10,11,6,12,0,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step144130 : Forces 14 118 14 [1,3,0,8,10,11,6,0,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144131 : Forces 14 118 14 [1,3,13,8,10,11,6,0,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176490 : Forces 14 118 16 [1,3,0,8,10,11,6,13,12,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176491 : Forces 14 118 16 [1,3,15,8,10,11,6,13,12,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step176492 : Forces 14 118 16 [1,3,0,8,10,11,6,13,12,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step166266 : Forces 14 118 15 [1,3,0,8,10,11,6,13,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step176490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144132 : Forces 14 118 14 [1,3,0,8,10,11,6,13,12,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166266
  decide +kernel

theorem step144133 : Forces 14 118 14 [1,3,0,8,10,11,6,0,12,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step104123 : Forces 14 118 13 [1,3,0,8,10,11,6,0,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step144130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144132⟩, True.intro⟩, step144133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104124 : Forces 14 118 13 [1,3,0,8,10,11,6,0,0,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step60392 : Forces 14 118 12 [1,3,0,8,10,11,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step104120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104122⟩, step104123⟩, step104124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104125 : Forces 14 118 13 [1,3,0,8,10,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104126 : Forces 14 118 13 [1,3,12,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step104127 : Forces 14 118 13 [1,3,0,8,10,12,6,11,0,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step144134 : Forces 14 118 14 [1,3,0,8,10,0,6,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144135 : Forces 14 118 14 [1,3,13,8,10,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144136 : Forces 14 118 14 [1,3,0,8,10,13,6,11,12,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step144137 : Forces 14 118 14 [1,3,0,8,10,0,6,11,12,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step104128 : Forces 14 118 13 [1,3,0,8,10,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step144134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144135⟩, True.intro⟩, True.intro⟩, step144136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144138 : Forces 14 118 14 [1,3,0,8,10,0,6,11,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144139 : Forces 14 118 14 [1,3,13,8,10,0,6,11,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176493 : Forces 14 118 16 [1,3,0,8,10,13,6,11,0,12,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step176494 : Forces 14 118 16 [1,3,15,8,10,13,6,11,0,12,9,5,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step176495 : Forces 14 118 16 [1,3,0,8,10,13,6,11,15,12,9,5,2] [] Required := by
  refine collision 7 9 9 12 26 ?_
  decide +kernel

theorem step166267 : Forces 14 118 15 [1,3,0,8,10,13,6,11,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step176493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144140 : Forces 14 118 14 [1,3,0,8,10,13,6,11,0,12,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166267
  decide +kernel

theorem step144141 : Forces 14 118 14 [1,3,0,8,10,0,6,11,13,12,9,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104129 : Forces 14 118 13 [1,3,0,8,10,0,6,11,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step144138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144139⟩, True.intro⟩, True.intro⟩, step144140⟩, True.intro⟩, True.intro⟩, step144141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60393 : Forces 14 118 12 [1,3,0,8,10,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step104125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104126⟩, True.intro⟩, True.intro⟩, step104127⟩, True.intro⟩, True.intro⟩, step104128⟩, step104129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104130 : Forces 14 118 13 [1,3,0,8,10,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104131 : Forces 14 118 13 [1,3,12,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step104132 : Forces 14 118 13 [1,3,0,8,10,12,6,0,11,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step104133 : Forces 14 118 13 [1,3,0,8,10,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step104134 : Forces 14 118 13 [1,3,0,8,10,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60394 : Forces 14 118 12 [1,3,0,8,10,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step104130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104131⟩, True.intro⟩, True.intro⟩, step104132⟩, True.intro⟩, step104133⟩, True.intro⟩, step104134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104135 : Forces 14 118 13 [1,3,0,8,10,0,6,0,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104136 : Forces 14 118 13 [1,3,12,8,10,0,6,0,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step104137 : Forces 14 118 13 [1,3,0,8,10,12,6,0,0,11,9,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step104138 : Forces 14 118 13 [1,3,0,8,10,0,6,12,0,11,9,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step104139 : Forces 14 118 13 [1,3,0,8,10,0,6,0,12,11,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60395 : Forces 14 118 12 [1,3,0,8,10,0,6,0,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step104135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104136⟩, True.intro⟩, True.intro⟩, step104137⟩, True.intro⟩, step104138⟩, step104139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32283 : Forces 14 118 11 [1,3,0,8,10,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step60390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60391⟩, True.intro⟩, True.intro⟩, step60392⟩, True.intro⟩, step60393⟩, step60394⟩, step60395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32284 : Forces 14 118 11 [1,3,0,8,0,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step32285 : Forces 14 118 11 [1,3,0,8,0,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step60396 : Forces 14 118 12 [1,3,0,8,0,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step60397 : Forces 14 118 12 [1,3,11,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step104140 : Forces 14 118 13 [1,3,0,8,11,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104141 : Forces 14 118 13 [1,3,12,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step144142 : Forces 14 118 14 [1,3,0,8,11,12,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144143 : Forces 14 118 14 [1,3,13,8,11,12,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144144 : Forces 14 118 14 [1,3,0,8,11,12,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step144145 : Forces 14 118 14 [1,3,0,8,11,12,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step104142 : Forces 14 118 13 [1,3,0,8,11,12,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144144⟩, True.intro⟩, step144145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144146 : Forces 14 118 14 [1,3,0,8,11,0,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144147 : Forces 14 118 14 [1,3,13,8,11,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144148 : Forces 14 118 14 [1,3,0,8,11,13,6,12,10,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step144149 : Forces 14 118 14 [1,3,0,8,11,0,6,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step104143 : Forces 14 118 13 [1,3,0,8,11,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144147⟩, True.intro⟩, True.intro⟩, step144148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104144 : Forces 14 118 13 [1,3,0,8,11,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60398 : Forces 14 118 12 [1,3,0,8,11,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step104140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104141⟩, True.intro⟩, True.intro⟩, step104142⟩, True.intro⟩, step104143⟩, True.intro⟩, step104144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104145 : Forces 14 118 13 [1,3,0,8,0,11,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step104146 : Forces 14 118 13 [1,3,12,8,0,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step144150 : Forces 14 118 14 [1,3,0,8,12,11,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144151 : Forces 14 118 14 [1,3,13,8,12,11,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144152 : Forces 14 118 14 [1,3,0,8,12,11,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step144153 : Forces 14 118 14 [1,3,0,8,12,11,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step104147 : Forces 14 118 13 [1,3,0,8,12,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144152⟩, True.intro⟩, step144153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144154 : Forces 14 118 14 [1,3,0,8,0,11,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144155 : Forces 14 118 14 [1,3,13,8,0,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176496 : Forces 14 118 16 [1,3,0,8,13,11,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176497 : Forces 14 118 16 [1,3,15,8,13,11,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step176498 : Forces 14 118 16 [1,3,0,8,13,11,6,12,10,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step166268 : Forces 14 118 15 [1,3,0,8,13,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144156 : Forces 14 118 14 [1,3,0,8,13,11,6,12,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166268
  decide +kernel

theorem step144157 : Forces 14 118 14 [1,3,0,8,0,11,6,12,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step104148 : Forces 14 118 13 [1,3,0,8,0,11,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144155⟩, True.intro⟩, step144156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104149 : Forces 14 118 13 [1,3,0,8,0,11,6,0,10,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step60399 : Forces 14 118 12 [1,3,0,8,0,11,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step104145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104146⟩, True.intro⟩, step104147⟩, True.intro⟩, True.intro⟩, step104148⟩, True.intro⟩, step104149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104150 : Forces 14 118 13 [1,3,0,8,0,0,6,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step104151 : Forces 14 118 13 [1,3,12,8,0,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step144158 : Forces 14 118 14 [1,3,0,8,12,0,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144159 : Forces 14 118 14 [1,3,13,8,12,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176499 : Forces 14 118 16 [1,3,0,8,12,13,6,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176500 : Forces 14 118 16 [1,3,15,8,12,13,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step176501 : Forces 14 118 16 [1,3,0,8,12,13,6,11,10,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step166269 : Forces 14 118 15 [1,3,0,8,12,13,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144160 : Forces 14 118 14 [1,3,0,8,12,13,6,11,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step166269
  decide +kernel

theorem step144161 : Forces 14 118 14 [1,3,0,8,12,0,6,11,10,13,9,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step104152 : Forces 14 118 13 [1,3,0,8,12,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144159⟩, True.intro⟩, True.intro⟩, step144160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144162 : Forces 14 118 14 [1,3,0,8,0,12,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144163 : Forces 14 118 14 [1,3,13,8,0,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144164 : Forces 14 118 14 [1,3,0,8,13,12,6,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144165 : Forces 14 118 14 [1,3,0,8,0,12,6,11,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step104153 : Forces 14 118 13 [1,3,0,8,0,12,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step144162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144163⟩, True.intro⟩, step144164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104154 : Forces 14 118 13 [1,3,0,8,0,0,6,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step60400 : Forces 14 118 12 [1,3,0,8,0,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step104150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104151⟩, True.intro⟩, step104152⟩, step104153⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60401 : Forces 14 118 12 [1,3,0,8,0,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step32286 : Forces 14 118 11 [1,3,0,8,0,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step60396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60397⟩, True.intro⟩, step60398⟩, step60399⟩, True.intro⟩, step60400⟩, True.intro⟩, step60401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60402 : Forces 14 118 12 [1,3,0,8,0,0,6,0,0,10,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b5ca41c9a2394834518828c2),(2,p 0x1554941c89e314824418820c2),(2,p 0x4d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step60403 : Forces 14 118 12 [1,3,11,8,0,0,6,0,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step60404 : Forces 14 118 12 [1,3,0,8,11,0,6,0,0,10,9,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step60405 : Forces 14 118 12 [1,3,0,8,0,11,6,0,0,10,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xba64a0e21061e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step104155 : Forces 14 118 13 [1,3,0,8,0,0,6,11,0,10,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step104156 : Forces 14 118 13 [1,3,12,8,0,0,6,11,0,10,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step144166 : Forces 14 118 14 [1,3,0,8,12,0,6,11,0,10,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144167 : Forces 14 118 14 [1,3,13,8,12,0,6,11,0,10,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step144168 : Forces 14 118 14 [1,3,0,8,12,13,6,11,0,10,9,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step144169 : Forces 14 118 14 [1,3,0,8,12,0,6,11,13,10,9,5,2] [] Required := by
  refine collision 7 9 9 12 24 ?_
  decide +kernel

theorem step104157 : Forces 14 118 13 [1,3,0,8,12,0,6,11,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step144166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144167⟩, True.intro⟩, True.intro⟩, step144168⟩, True.intro⟩, True.intro⟩, step144169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104158 : Forces 14 118 13 [1,3,0,8,0,12,6,11,0,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step104159 : Forces 14 118 13 [1,3,0,8,0,0,6,11,12,10,9,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step60406 : Forces 14 118 12 [1,3,0,8,0,0,6,11,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step104155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104156⟩, True.intro⟩, step104157⟩, step104158⟩, True.intro⟩, True.intro⟩, step104159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60407 : Forces 14 118 12 [1,3,0,8,0,0,6,0,11,10,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step32287 : Forces 14 118 11 [1,3,0,8,0,0,6,0,0,10,9,5,2] [] Required := by
  refine splitGap ?_ step60402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60403⟩, True.intro⟩, step60404⟩, step60405⟩, True.intro⟩, step60406⟩, step60407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17431 : Forces 14 118 10 [1,3,0,8,0,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32282⟩, True.intro⟩, step32283⟩, step32284⟩, True.intro⟩, step32285⟩, step32286⟩, step32287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17432 : Forces 14 118 10 [1,3,0,0,8,0,6,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
