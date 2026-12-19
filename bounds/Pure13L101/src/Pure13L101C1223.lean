import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37001 : Forces 13 101 9 [1,5,0,4,0,3,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37002 : Forces 13 101 9 [1,5,8,4,0,3,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step37003 : Forces 13 101 9 [1,5,0,4,8,3,0,0,0,7,0,2] [] Required := by
  refine priced 10005 [(202,p 0x64c5a8cb2a94730939441c834618830c2),(556,p 0x64c5a8cb2992730839441c834618830c2),(909,p 0x3262d45513c739818c6),(151,p 0xc5ac4210)] ?_
  decide +kernel

theorem step78063 : Forces 13 101 10 [1,5,0,4,0,3,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step78064 : Forces 13 101 10 [1,5,9,4,0,3,8,0,0,7,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4655290712831120a40e51872883942),(690,p 0x64c5a8ca64a0e21061e3148),(1207,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step78065 : Forces 13 101 10 [1,5,0,4,9,3,8,0,0,7,0,2] [] Required := by
  refine priced 10006 [(227,p 0x3262d4659290714830941442083c718838c2),(228,p 0x3262d4659290714830941442083c618830c2),(909,p 0xc98b5154c841c420c24318818c2),(1363,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step138370 : Forces 13 101 11 [1,5,0,4,0,3,8,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138371 : Forces 13 101 11 [1,5,10,4,0,3,8,9,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step138372 : Forces 13 101 11 [1,5,0,4,10,3,8,9,0,7,0,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step138373 : Forces 13 101 11 [1,5,0,4,0,3,8,9,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step138374 : Forces 13 101 11 [1,5,0,4,0,3,8,9,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step78066 : Forces 13 101 10 [1,5,0,4,0,3,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step138370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138371⟩, True.intro⟩, step138372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138373⟩, True.intro⟩, step138374⟩, True.intro⟩
  decide +kernel

theorem step78067 : Forces 13 101 10 [1,5,0,4,0,3,8,0,9,7,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step78068 : Forces 13 101 10 [1,5,0,4,0,3,8,0,0,7,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37004 : Forces 13 101 9 [1,5,0,4,0,3,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step78063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78064⟩, True.intro⟩, step78065⟩, True.intro⟩, True.intro⟩, step78066⟩, step78067⟩, True.intro⟩, step78068⟩, True.intro⟩
  decide +kernel

theorem step78069 : Forces 13 101 10 [1,5,0,4,0,3,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78070 : Forces 13 101 10 [1,5,9,4,0,3,0,8,0,7,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step78071 : Forces 13 101 10 [1,5,0,4,9,3,0,8,0,7,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138375 : Forces 13 101 11 [1,5,0,4,0,3,9,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138376 : Forces 13 101 11 [1,5,10,4,0,3,9,8,0,7,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step138377 : Forces 13 101 11 [1,5,0,4,10,3,9,8,0,7,0,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step138378 : Forces 13 101 11 [1,5,0,4,0,3,9,8,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step138379 : Forces 13 101 11 [1,5,0,4,0,3,9,8,0,7,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78072 : Forces 13 101 10 [1,5,0,4,0,3,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step138375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138376⟩, True.intro⟩, step138377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138378⟩, True.intro⟩, step138379⟩, True.intro⟩
  decide +kernel

theorem step78073 : Forces 13 101 10 [1,5,0,4,0,3,0,8,9,7,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138380 : Forces 13 101 11 [1,5,0,4,0,3,0,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138381 : Forces 13 101 11 [1,5,10,4,0,3,0,8,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step138382 : Forces 13 101 11 [1,5,0,4,10,3,0,8,0,7,9,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step138383 : Forces 13 101 11 [1,5,0,4,0,3,10,8,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step138384 : Forces 13 101 11 [1,5,0,4,0,3,0,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step78074 : Forces 13 101 10 [1,5,0,4,0,3,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step138380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138381⟩, True.intro⟩, step138382⟩, True.intro⟩, step138383⟩, True.intro⟩, step138384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37005 : Forces 13 101 9 [1,5,0,4,0,3,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step78069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78070⟩, True.intro⟩, step78071⟩, True.intro⟩, step78072⟩, True.intro⟩, step78073⟩, True.intro⟩, step78074⟩, True.intro⟩
  decide +kernel

theorem step78075 : Forces 13 101 10 [1,5,0,4,0,3,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78076 : Forces 13 101 10 [1,5,9,4,0,3,0,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78077 : Forces 13 101 10 [1,5,0,4,9,3,0,0,8,7,0,2] [] Required := by
  refine priced 9999 [(417,p 0x3262d4316932a94730939441c834618830c2),(416,p 0x3262d4316932992730839439c834618830c2),(834,p 0xb5ac39ce),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step78078 : Forces 13 101 10 [1,5,0,4,0,3,9,0,8,7,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step78079 : Forces 13 101 10 [1,5,0,4,0,3,0,9,8,7,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138385 : Forces 13 101 11 [1,5,0,4,0,3,0,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138386 : Forces 13 101 11 [1,5,10,4,0,3,0,0,8,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step138387 : Forces 13 101 11 [1,5,0,4,10,3,0,0,8,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x1544739839ca24418820c2),(2,p 0x133c739818c6)] ?_
  decide +kernel

theorem step138388 : Forces 13 101 11 [1,5,0,4,0,3,10,0,8,7,9,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x2a420e21061e394824418820c2)] ?_
  decide +kernel

theorem step138389 : Forces 13 101 11 [1,5,0,4,0,3,0,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step78080 : Forces 13 101 10 [1,5,0,4,0,3,0,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step138385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138386⟩, True.intro⟩, step138387⟩, True.intro⟩, step138388⟩, step138389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37006 : Forces 13 101 9 [1,5,0,4,0,3,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step78075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78076⟩, True.intro⟩, step78077⟩, True.intro⟩, step78078⟩, step78079⟩, True.intro⟩, True.intro⟩, step78080⟩, True.intro⟩
  decide +kernel

theorem step78081 : Forces 13 101 10 [1,5,0,4,0,3,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78082 : Forces 13 101 10 [1,5,9,4,0,3,0,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step78083 : Forces 13 101 10 [1,5,0,4,9,3,0,0,0,7,8,2] [] Required := by
  refine priced 10004 [(345,p 0xcb2992730839441c834618830c2),(345,p 0xcae992730839439c834618830c2),(1724,p 0x5513c739818c6)] ?_
  decide +kernel

theorem step215468 : Forces 13 101 12 [1,5,0,4,0,3,9,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step215469 : Forces 13 101 12 [1,5,11,4,0,3,9,0,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step215470 : Forces 13 101 12 [1,5,0,4,11,3,9,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step380548 : Forces 13 101 14 [1,5,0,4,0,3,9,11,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380549 : Forces 13 101 14 [1,5,13,4,0,3,9,11,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step380550 : Forces 13 101 14 [1,5,0,4,13,3,9,11,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step380551 : Forces 13 101 14 [1,5,0,4,0,3,9,11,13,7,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step308257 : Forces 13 101 13 [1,5,0,4,0,3,9,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step380548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380549⟩, True.intro⟩, step380550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215471 : Forces 13 101 12 [1,5,0,4,0,3,9,11,0,7,8,2] [] Required := by
  refine advance 5 7 ?_ step308257
  decide +kernel

theorem step215472 : Forces 13 101 12 [1,5,0,4,0,3,9,0,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step138390 : Forces 13 101 11 [1,5,0,4,0,3,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step215468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215469⟩, True.intro⟩, step215470⟩, True.intro⟩, True.intro⟩, step215471⟩, step215472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78084 : Forces 13 101 10 [1,5,0,4,0,3,9,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step138390
  decide +kernel

theorem step215473 : Forces 13 101 12 [1,5,0,4,0,3,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215474 : Forces 13 101 12 [1,5,11,4,0,3,0,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step215475 : Forces 13 101 12 [1,5,0,4,11,3,0,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step308258 : Forces 13 101 13 [1,5,0,4,0,3,11,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308259 : Forces 13 101 13 [1,5,12,4,0,3,11,9,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308260 : Forces 13 101 13 [1,5,0,4,12,3,11,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308261 : Forces 13 101 13 [1,5,0,4,0,3,11,9,12,7,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step215476 : Forces 13 101 12 [1,5,0,4,0,3,11,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step308258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308259⟩, True.intro⟩, step308260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308262 : Forces 13 101 13 [1,5,0,4,0,3,0,9,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308263 : Forces 13 101 13 [1,5,12,4,0,3,0,9,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308264 : Forces 13 101 13 [1,5,0,4,12,3,0,9,11,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308265 : Forces 13 101 13 [1,5,0,4,0,3,12,9,11,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215477 : Forces 13 101 12 [1,5,0,4,0,3,0,9,11,7,8,2] [] Required := by
  refine splitGap ?_ step308262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308263⟩, True.intro⟩, step308264⟩, True.intro⟩, step308265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138391 : Forces 13 101 11 [1,5,0,4,0,3,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step215473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215474⟩, True.intro⟩, step215475⟩, True.intro⟩, step215476⟩, True.intro⟩, step215477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78085 : Forces 13 101 10 [1,5,0,4,0,3,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step138391
  decide +kernel

theorem step215478 : Forces 13 101 12 [1,5,0,4,0,3,0,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215479 : Forces 13 101 12 [1,5,11,4,0,3,0,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step215480 : Forces 13 101 12 [1,5,0,4,11,3,0,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step215481 : Forces 13 101 12 [1,5,0,4,0,3,11,0,9,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step308266 : Forces 13 101 13 [1,5,0,4,0,3,0,11,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308267 : Forces 13 101 13 [1,5,12,4,0,3,0,11,9,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step308268 : Forces 13 101 13 [1,5,0,4,12,3,0,11,9,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step308269 : Forces 13 101 13 [1,5,0,4,0,3,12,11,9,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step215482 : Forces 13 101 12 [1,5,0,4,0,3,0,11,9,7,8,2] [] Required := by
  refine splitGap ?_ step308266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308267⟩, True.intro⟩, step308268⟩, True.intro⟩, step308269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138392 : Forces 13 101 11 [1,5,0,4,0,3,0,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step215478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215479⟩, True.intro⟩, step215480⟩, True.intro⟩, step215481⟩, step215482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78086 : Forces 13 101 10 [1,5,0,4,0,3,0,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step138392
  decide +kernel

theorem step37007 : Forces 13 101 9 [1,5,0,4,0,3,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step78081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78082⟩, True.intro⟩, step78083⟩, True.intro⟩, step78084⟩, step78085⟩, step78086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16581 : Forces 13 101 8 [1,5,0,4,0,3,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step37001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37002⟩, True.intro⟩, step37003⟩, True.intro⟩, step37004⟩, step37005⟩, step37006⟩, True.intro⟩, step37007⟩, True.intro⟩
  decide +kernel

end Pure13L101
