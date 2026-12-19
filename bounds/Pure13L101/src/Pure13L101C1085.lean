import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34891 : Forces 13 101 9 [1,5,0,3,0,4,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34892 : Forces 13 101 9 [1,5,8,3,0,4,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step34893 : Forces 13 101 9 [1,5,0,3,8,4,0,7,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step74488 : Forces 13 101 10 [1,5,0,3,0,4,8,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74489 : Forces 13 101 10 [1,5,9,3,0,4,8,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step74490 : Forces 13 101 10 [1,5,0,3,9,4,8,7,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step74491 : Forces 13 101 10 [1,5,0,3,0,4,8,7,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step134352 : Forces 13 101 11 [1,5,0,3,0,4,8,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134353 : Forces 13 101 11 [1,5,10,3,0,4,8,7,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step134354 : Forces 13 101 11 [1,5,0,3,10,4,8,7,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step134355 : Forces 13 101 11 [1,5,0,3,0,4,8,7,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step134356 : Forces 13 101 11 [1,5,0,3,0,4,8,7,0,9,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step74492 : Forces 13 101 10 [1,5,0,3,0,4,8,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step134352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134353⟩, True.intro⟩, step134354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134355⟩, True.intro⟩, step134356⟩, True.intro⟩
  decide +kernel

theorem step134357 : Forces 13 101 11 [1,5,0,3,0,4,8,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step134358 : Forces 13 101 11 [1,5,10,3,0,4,8,7,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step134359 : Forces 13 101 11 [1,5,0,3,10,4,8,7,0,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step134360 : Forces 13 101 11 [1,5,0,3,0,4,8,7,10,0,9,2] [] Required := by
  refine priced 9996 [(106,p 0xc98a48c520628e314626494844718838c2),(958,p 0x32629229481e394824418820c2),(425,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step134361 : Forces 13 101 11 [1,5,0,3,0,4,8,7,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step74493 : Forces 13 101 10 [1,5,0,3,0,4,8,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step134357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134358⟩, True.intro⟩, step134359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134360⟩, step134361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34894 : Forces 13 101 9 [1,5,0,3,0,4,8,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step74488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74489⟩, True.intro⟩, step74490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74491⟩, step74492⟩, step74493⟩, True.intro⟩
  decide +kernel

theorem step74494 : Forces 13 101 10 [1,5,0,3,0,4,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74495 : Forces 13 101 10 [1,5,9,3,0,4,0,7,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step74496 : Forces 13 101 10 [1,5,0,3,9,4,0,7,8,0,0,2] [] Required := by
  refine priced 9998 [(167,p 0x32c98a48c520c94730939449c834618830c2),(666,p 0x32c98a48c520a92730939439c834618830c2),(1167,p 0x325294)] ?_
  decide +kernel

theorem step74497 : Forces 13 101 10 [1,5,0,3,0,4,9,7,8,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74498 : Forces 13 101 10 [1,5,0,3,0,4,0,7,8,9,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134362 : Forces 13 101 11 [1,5,0,3,0,4,0,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134363 : Forces 13 101 11 [1,5,10,3,0,4,0,7,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step134364 : Forces 13 101 11 [1,5,0,3,10,4,0,7,8,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730839441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step134365 : Forces 13 101 11 [1,5,0,3,0,4,10,7,8,0,9,2] [] Required := by
  refine priced 9996 [(106,p 0xc98a48c520628e314626494844718838c2),(958,p 0x32629229481e394824418820c2),(425,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step134366 : Forces 13 101 11 [1,5,0,3,0,4,0,7,8,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74499 : Forces 13 101 10 [1,5,0,3,0,4,0,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step134362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134363⟩, True.intro⟩, step134364⟩, True.intro⟩, step134365⟩, True.intro⟩, True.intro⟩, step134366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34895 : Forces 13 101 9 [1,5,0,3,0,4,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step74494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74495⟩, True.intro⟩, step74496⟩, True.intro⟩, step74497⟩, True.intro⟩, True.intro⟩, step74498⟩, step74499⟩, True.intro⟩
  decide +kernel

theorem step74500 : Forces 13 101 10 [1,5,0,3,0,4,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74501 : Forces 13 101 10 [1,5,9,3,0,4,0,7,0,8,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74502 : Forces 13 101 10 [1,5,0,3,9,4,0,7,0,8,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134367 : Forces 13 101 11 [1,5,0,3,0,4,9,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134368 : Forces 13 101 11 [1,5,10,3,0,4,9,7,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step134369 : Forces 13 101 11 [1,5,0,3,10,4,9,7,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step134370 : Forces 13 101 11 [1,5,0,3,0,4,9,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134371 : Forces 13 101 11 [1,5,0,3,0,4,9,7,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step74503 : Forces 13 101 10 [1,5,0,3,0,4,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step134367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134368⟩, True.intro⟩, step134369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134370⟩, True.intro⟩, step134371⟩, True.intro⟩
  decide +kernel

theorem step74504 : Forces 13 101 10 [1,5,0,3,0,4,0,7,9,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134372 : Forces 13 101 11 [1,5,0,3,0,4,0,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134373 : Forces 13 101 11 [1,5,10,3,0,4,0,7,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step134374 : Forces 13 101 11 [1,5,0,3,10,4,0,7,0,8,9,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step134375 : Forces 13 101 11 [1,5,0,3,0,4,10,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step134376 : Forces 13 101 11 [1,5,0,3,0,4,0,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step74505 : Forces 13 101 10 [1,5,0,3,0,4,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step134372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134373⟩, True.intro⟩, step134374⟩, True.intro⟩, step134375⟩, True.intro⟩, step134376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34896 : Forces 13 101 9 [1,5,0,3,0,4,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step74500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74501⟩, True.intro⟩, step74502⟩, True.intro⟩, step74503⟩, True.intro⟩, step74504⟩, True.intro⟩, step74505⟩, True.intro⟩
  decide +kernel

theorem step74506 : Forces 13 101 10 [1,5,0,3,0,4,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74507 : Forces 13 101 10 [1,5,9,3,0,4,0,7,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step74508 : Forces 13 101 10 [1,5,0,3,9,4,0,7,0,0,8,2] [] Required := by
  refine priced 10006 [(313,p 0x1964c4a0a92730839441c834618830c2),(312,p 0x1964c4a0a92730839441c834518828c2),(313,p 0x1964b4a0992730839441c834518828c2),(312,p 0x2a4a52)] ?_
  decide +kernel

theorem step210627 : Forces 13 101 12 [1,5,0,3,0,4,9,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210628 : Forces 13 101 12 [1,5,11,3,0,4,9,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step210629 : Forces 13 101 12 [1,5,0,3,11,4,9,7,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x32c98940949c4a4c34618830c2),(1667,p 0x2a4a52),(833,p 0x5294)] ?_
  decide +kernel

theorem step303213 : Forces 13 101 13 [1,5,0,3,0,4,9,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303214 : Forces 13 101 13 [1,5,12,3,0,4,9,7,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step303215 : Forces 13 101 13 [1,5,0,3,12,4,9,7,11,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step303216 : Forces 13 101 13 [1,5,0,3,0,4,9,7,11,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step210630 : Forces 13 101 12 [1,5,0,3,0,4,9,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step303213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303214⟩, True.intro⟩, step303215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303217 : Forces 13 101 13 [1,5,0,3,0,4,9,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303218 : Forces 13 101 13 [1,5,12,3,0,4,9,7,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step303219 : Forces 13 101 13 [1,5,0,3,12,4,9,7,0,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step303220 : Forces 13 101 13 [1,5,0,3,0,4,9,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step210631 : Forces 13 101 12 [1,5,0,3,0,4,9,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step303217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303218⟩, True.intro⟩, step303219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134377 : Forces 13 101 11 [1,5,0,3,0,4,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step210627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210628⟩, True.intro⟩, step210629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210630⟩, step210631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74509 : Forces 13 101 10 [1,5,0,3,0,4,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134377
  decide +kernel

theorem step210632 : Forces 13 101 12 [1,5,0,3,0,4,0,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210633 : Forces 13 101 12 [1,5,11,3,0,4,0,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step210634 : Forces 13 101 12 [1,5,0,3,11,4,0,7,9,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520992730839441c834618830c2)] ?_
  decide +kernel

theorem step303221 : Forces 13 101 13 [1,5,0,3,0,4,11,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303222 : Forces 13 101 13 [1,5,12,3,0,4,11,7,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step303223 : Forces 13 101 13 [1,5,0,3,12,4,11,7,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step303224 : Forces 13 101 13 [1,5,0,3,0,4,11,7,9,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step210635 : Forces 13 101 12 [1,5,0,3,0,4,11,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step303221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303222⟩, True.intro⟩, step303223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303225 : Forces 13 101 13 [1,5,0,3,0,4,0,7,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303226 : Forces 13 101 13 [1,5,12,3,0,4,0,7,9,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step303227 : Forces 13 101 13 [1,5,0,3,12,4,0,7,9,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step303228 : Forces 13 101 13 [1,5,0,3,0,4,12,7,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step210636 : Forces 13 101 12 [1,5,0,3,0,4,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step303225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303226⟩, True.intro⟩, step303227⟩, True.intro⟩, step303228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134378 : Forces 13 101 11 [1,5,0,3,0,4,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step210632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210633⟩, True.intro⟩, step210634⟩, True.intro⟩, step210635⟩, True.intro⟩, True.intro⟩, step210636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74510 : Forces 13 101 10 [1,5,0,3,0,4,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134378
  decide +kernel

theorem step210637 : Forces 13 101 12 [1,5,0,3,0,4,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210638 : Forces 13 101 12 [1,5,11,3,0,4,0,7,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step210639 : Forces 13 101 12 [1,5,0,3,11,4,0,7,0,9,8,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0a94730939441c834618830c2),(435,p 0x64c4a0a92730839441c834618830c2),(218,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step303229 : Forces 13 101 13 [1,5,0,3,0,4,11,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303230 : Forces 13 101 13 [1,5,12,3,0,4,11,7,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303231 : Forces 13 101 13 [1,5,0,3,12,4,11,7,0,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303232 : Forces 13 101 13 [1,5,0,3,0,4,11,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step210640 : Forces 13 101 12 [1,5,0,3,0,4,11,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step303229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303230⟩, True.intro⟩, step303231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303233 : Forces 13 101 13 [1,5,0,3,0,4,0,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303234 : Forces 13 101 13 [1,5,12,3,0,4,0,7,11,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303235 : Forces 13 101 13 [1,5,0,3,12,4,0,7,11,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303236 : Forces 13 101 13 [1,5,0,3,0,4,12,7,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step210641 : Forces 13 101 12 [1,5,0,3,0,4,0,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step303233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303234⟩, True.intro⟩, step303235⟩, True.intro⟩, step303236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134379 : Forces 13 101 11 [1,5,0,3,0,4,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step210637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210638⟩, True.intro⟩, step210639⟩, True.intro⟩, step210640⟩, True.intro⟩, step210641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74511 : Forces 13 101 10 [1,5,0,3,0,4,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134379
  decide +kernel

theorem step34897 : Forces 13 101 9 [1,5,0,3,0,4,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step74506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74507⟩, True.intro⟩, step74508⟩, True.intro⟩, step74509⟩, True.intro⟩, step74510⟩, step74511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15520 : Forces 13 101 8 [1,5,0,3,0,4,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step34891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34892⟩, True.intro⟩, step34893⟩, True.intro⟩, step34894⟩, True.intro⟩, step34895⟩, step34896⟩, step34897⟩, True.intro⟩
  decide +kernel

theorem step34898 : Forces 13 101 9 [1,5,0,3,0,4,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34899 : Forces 13 101 9 [1,5,8,3,0,4,0,0,7,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step34900 : Forces 13 101 9 [1,5,0,3,8,4,0,0,7,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730839439c834618830c2),(834,p 0x19294a2239ce),(833,p 0x64a52839ce)] ?_
  decide +kernel

theorem step34901 : Forces 13 101 9 [1,5,0,3,0,4,8,0,7,0,0,2] [] Required := by
  refine priced 10003 [(357,p 0x65931492a4a0e25061e394834518828c2),(1072,p 0x65931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step74512 : Forces 13 101 10 [1,5,0,3,0,4,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74513 : Forces 13 101 10 [1,5,9,3,0,4,0,8,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step74514 : Forces 13 101 10 [1,5,0,3,9,4,0,8,7,0,0,2] [] Required := by
  refine priced 9998 [(167,p 0x32c98a48c520c94730939449c834618830c2),(666,p 0x32c98a48c520a92730939439c834618830c2),(1167,p 0x325294)] ?_
  decide +kernel

theorem step74515 : Forces 13 101 10 [1,5,0,3,0,4,9,8,7,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74516 : Forces 13 101 10 [1,5,0,3,0,4,0,8,7,9,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134380 : Forces 13 101 11 [1,5,0,3,0,4,0,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134381 : Forces 13 101 11 [1,5,10,3,0,4,0,8,7,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step134382 : Forces 13 101 11 [1,5,0,3,10,4,0,8,7,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730839441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step134383 : Forces 13 101 11 [1,5,0,3,0,4,10,8,7,0,9,2] [] Required := by
  refine priced 9996 [(106,p 0xc98a48c520628e314626494844718838c2),(958,p 0x32629229481e394824418820c2),(425,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step134384 : Forces 13 101 11 [1,5,0,3,0,4,0,8,7,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74517 : Forces 13 101 10 [1,5,0,3,0,4,0,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step134380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134381⟩, True.intro⟩, step134382⟩, True.intro⟩, step134383⟩, True.intro⟩, True.intro⟩, step134384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34902 : Forces 13 101 9 [1,5,0,3,0,4,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step74512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74513⟩, True.intro⟩, step74514⟩, True.intro⟩, step74515⟩, True.intro⟩, True.intro⟩, step74516⟩, step74517⟩, True.intro⟩
  decide +kernel

theorem step74518 : Forces 13 101 10 [1,5,0,3,0,4,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74519 : Forces 13 101 10 [1,5,9,3,0,4,0,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step74520 : Forces 13 101 10 [1,5,0,3,9,4,0,0,7,8,0,2] [] Required := by
  refine priced 9997 [(588,p 0x3262d4316932a92730739439c834518828c2),(588,p 0x3262d431692a990730739439c82c418820c2),(589,p 0x316b2239ce)] ?_
  decide +kernel

theorem step74521 : Forces 13 101 10 [1,5,0,3,0,4,9,0,7,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74522 : Forces 13 101 10 [1,5,0,3,0,4,0,9,7,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134385 : Forces 13 101 11 [1,5,0,3,0,4,0,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134386 : Forces 13 101 11 [1,5,10,3,0,4,0,0,7,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step134387 : Forces 13 101 11 [1,5,0,3,10,4,0,0,7,8,9,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step134388 : Forces 13 101 11 [1,5,0,3,0,4,10,0,7,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step134389 : Forces 13 101 11 [1,5,0,3,0,4,0,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step74523 : Forces 13 101 10 [1,5,0,3,0,4,0,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step134385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134386⟩, True.intro⟩, step134387⟩, True.intro⟩, step134388⟩, step134389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34903 : Forces 13 101 9 [1,5,0,3,0,4,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step74518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74519⟩, True.intro⟩, step74520⟩, True.intro⟩, step74521⟩, step74522⟩, True.intro⟩, True.intro⟩, step74523⟩, True.intro⟩
  decide +kernel

theorem step74524 : Forces 13 101 10 [1,5,0,3,0,4,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74525 : Forces 13 101 10 [1,5,9,3,0,4,0,0,7,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step74526 : Forces 13 101 10 [1,5,0,3,9,4,0,0,7,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839439c834618830c2),(1667,p 0x294a2239ce),(833,p 0xa52839ce)] ?_
  decide +kernel

theorem step74527 : Forces 13 101 10 [1,5,0,3,0,4,9,0,7,0,8,2] [] Required := by
  refine priced 10003 [(625,p 0x1931492a4a0e25061e39482c418820c2),(313,p 0x1931492a4a0e25061e394824418820c2),(312,p 0x193149264a0e25061e394824418820c2),(313,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step210642 : Forces 13 101 12 [1,5,0,3,0,4,0,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210643 : Forces 13 101 12 [1,5,11,3,0,4,0,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step210644 : Forces 13 101 12 [1,5,0,3,11,4,0,9,7,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520992730839441c834618830c2)] ?_
  decide +kernel

theorem step303237 : Forces 13 101 13 [1,5,0,3,0,4,11,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303238 : Forces 13 101 13 [1,5,12,3,0,4,11,9,7,0,8,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step303239 : Forces 13 101 13 [1,5,0,3,12,4,11,9,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step303240 : Forces 13 101 13 [1,5,0,3,0,4,11,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step210645 : Forces 13 101 12 [1,5,0,3,0,4,11,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step303237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303238⟩, True.intro⟩, step303239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303241 : Forces 13 101 13 [1,5,0,3,0,4,0,9,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303242 : Forces 13 101 13 [1,5,12,3,0,4,0,9,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step303243 : Forces 13 101 13 [1,5,0,3,12,4,0,9,7,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step303244 : Forces 13 101 13 [1,5,0,3,0,4,12,9,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step210646 : Forces 13 101 12 [1,5,0,3,0,4,0,9,7,11,8,2] [] Required := by
  refine splitGap ?_ step303241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303242⟩, True.intro⟩, step303243⟩, True.intro⟩, step303244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134390 : Forces 13 101 11 [1,5,0,3,0,4,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step210642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210643⟩, True.intro⟩, step210644⟩, True.intro⟩, step210645⟩, True.intro⟩, True.intro⟩, step210646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74528 : Forces 13 101 10 [1,5,0,3,0,4,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134390
  decide +kernel

theorem step210647 : Forces 13 101 12 [1,5,0,3,0,4,0,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210648 : Forces 13 101 12 [1,5,11,3,0,4,0,0,7,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step303245 : Forces 13 101 13 [1,5,0,3,11,4,0,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step303246 : Forces 13 101 13 [1,5,12,3,11,4,0,0,7,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303247 : Forces 13 101 13 [1,5,0,3,11,4,12,0,7,9,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step303248 : Forces 13 101 13 [1,5,0,3,11,4,0,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step210649 : Forces 13 101 12 [1,5,0,3,11,4,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step303245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303247⟩, step303248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210650 : Forces 13 101 12 [1,5,0,3,0,4,11,0,7,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step303249 : Forces 13 101 13 [1,5,0,3,0,4,0,11,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303250 : Forces 13 101 13 [1,5,12,3,0,4,0,11,7,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303251 : Forces 13 101 13 [1,5,0,3,12,4,0,11,7,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303252 : Forces 13 101 13 [1,5,0,3,0,4,12,11,7,9,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step210651 : Forces 13 101 12 [1,5,0,3,0,4,0,11,7,9,8,2] [] Required := by
  refine splitGap ?_ step303249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303250⟩, True.intro⟩, step303251⟩, True.intro⟩, step303252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134391 : Forces 13 101 11 [1,5,0,3,0,4,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step210647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210648⟩, True.intro⟩, step210649⟩, True.intro⟩, step210650⟩, step210651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74529 : Forces 13 101 10 [1,5,0,3,0,4,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134391
  decide +kernel

theorem step34904 : Forces 13 101 9 [1,5,0,3,0,4,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step74524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74525⟩, True.intro⟩, step74526⟩, True.intro⟩, step74527⟩, step74528⟩, True.intro⟩, step74529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15521 : Forces 13 101 8 [1,5,0,3,0,4,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step34898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34899⟩, True.intro⟩, step34900⟩, True.intro⟩, step34901⟩, step34902⟩, True.intro⟩, step34903⟩, step34904⟩, True.intro⟩
  decide +kernel

end Pure13L101
