import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32218 : Forces 13 101 9 [1,3,0,6,0,5,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step32219 : Forces 13 101 9 [1,3,8,6,0,5,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step32220 : Forces 13 101 9 [1,3,0,6,8,5,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step68593 : Forces 13 101 10 [1,3,0,6,0,5,8,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step68594 : Forces 13 101 10 [1,3,9,6,0,5,8,7,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step68595 : Forces 13 101 10 [1,3,0,6,9,5,8,7,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step68596 : Forces 13 101 10 [1,3,0,6,0,5,8,7,9,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0xcb2529229481e314824418820c2)] ?_
  decide +kernel

theorem step125306 : Forces 13 101 11 [1,3,0,6,0,5,8,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125307 : Forces 13 101 11 [1,3,10,6,0,5,8,7,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step125308 : Forces 13 101 11 [1,3,0,6,10,5,8,7,0,9,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step125309 : Forces 13 101 11 [1,3,0,6,0,5,8,7,10,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step199432 : Forces 13 101 12 [1,3,0,6,0,5,8,7,0,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step199433 : Forces 13 101 12 [1,3,11,6,0,5,8,7,0,9,10,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step414092 : Forces 13 101 15 [1,3,0,6,11,5,8,7,0,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414093 : Forces 13 101 15 [1,3,14,6,11,5,8,7,0,9,10,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step414094 : Forces 13 101 15 [1,3,0,6,11,5,8,7,14,9,10,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step368931 : Forces 13 101 14 [1,3,0,6,11,5,8,7,0,9,10,2] [] Required := by
  refine splitGap ?_ step414092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289277 : Forces 13 101 13 [1,3,0,6,11,5,8,7,0,9,10,2] [] Required := by
  refine advance 5 7 ?_ step368931
  decide +kernel

theorem step199434 : Forces 13 101 12 [1,3,0,6,11,5,8,7,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step289277
  decide +kernel

theorem step199435 : Forces 13 101 12 [1,3,0,6,0,5,8,7,11,9,10,2] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step125310 : Forces 13 101 11 [1,3,0,6,0,5,8,7,0,9,10,2] [] Required := by
  refine splitGap ?_ step199432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199433⟩, True.intro⟩, step199434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68597 : Forces 13 101 10 [1,3,0,6,0,5,8,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step125306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125307⟩, True.intro⟩, step125308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125309⟩, True.intro⟩, step125310⟩, True.intro⟩
  decide +kernel

theorem step125311 : Forces 13 101 11 [1,3,0,6,0,5,8,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step125312 : Forces 13 101 11 [1,3,10,6,0,5,8,7,0,0,9,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step125313 : Forces 13 101 11 [1,3,0,6,10,5,8,7,0,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step289278 : Forces 13 101 13 [1,3,0,6,0,5,8,7,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289279 : Forces 13 101 13 [1,3,12,6,0,5,8,7,10,0,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step289280 : Forces 13 101 13 [1,3,0,6,12,5,8,7,10,0,9,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step289281 : Forces 13 101 13 [1,3,0,6,0,5,8,7,10,12,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step199436 : Forces 13 101 12 [1,3,0,6,0,5,8,7,10,0,9,2] [] Required := by
  refine splitGap ?_ step289278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289279⟩, True.intro⟩, step289280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125314 : Forces 13 101 11 [1,3,0,6,0,5,8,7,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199436
  decide +kernel

theorem step289282 : Forces 13 101 13 [1,3,0,6,0,5,8,7,0,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289283 : Forces 13 101 13 [1,3,12,6,0,5,8,7,0,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step414095 : Forces 13 101 15 [1,3,0,6,12,5,8,7,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step414096 : Forces 13 101 15 [1,3,14,6,12,5,8,7,0,10,9,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step414097 : Forces 13 101 15 [1,3,0,6,12,5,8,7,14,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step368932 : Forces 13 101 14 [1,3,0,6,12,5,8,7,0,10,9,2] [] Required := by
  refine splitGap ?_ step414095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289284 : Forces 13 101 13 [1,3,0,6,12,5,8,7,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step368932
  decide +kernel

theorem step289285 : Forces 13 101 13 [1,3,0,6,0,5,8,7,12,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step199437 : Forces 13 101 12 [1,3,0,6,0,5,8,7,0,10,9,2] [] Required := by
  refine splitGap ?_ step289282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289283⟩, True.intro⟩, step289284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125315 : Forces 13 101 11 [1,3,0,6,0,5,8,7,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199437
  decide +kernel

theorem step68598 : Forces 13 101 10 [1,3,0,6,0,5,8,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step125311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125312⟩, True.intro⟩, step125313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125314⟩, step125315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32221 : Forces 13 101 9 [1,3,0,6,0,5,8,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step68593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68594⟩, True.intro⟩, step68595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68596⟩, step68597⟩, step68598⟩, True.intro⟩
  decide +kernel

theorem step68599 : Forces 13 101 10 [1,3,0,6,0,5,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68600 : Forces 13 101 10 [1,3,9,6,0,5,0,7,8,0,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step68601 : Forces 13 101 10 [1,3,0,6,9,5,0,7,8,0,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step68602 : Forces 13 101 10 [1,3,0,6,0,5,9,7,8,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step125316 : Forces 13 101 11 [1,3,0,6,0,5,0,7,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125317 : Forces 13 101 11 [1,3,10,6,0,5,0,7,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a099273111ca40a51852882942),(1,p 0x19316a18b49320e61e3148),(1,p 0xc98b5111ce61a2948)] ?_
  decide +kernel

theorem step125318 : Forces 13 101 11 [1,3,0,6,10,5,0,7,8,9,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step125319 : Forces 13 101 11 [1,3,0,6,0,5,10,7,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step199438 : Forces 13 101 12 [1,3,0,6,0,5,0,7,8,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199439 : Forces 13 101 12 [1,3,11,6,0,5,0,7,8,9,10,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step199440 : Forces 13 101 12 [1,3,0,6,11,5,0,7,8,9,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step199441 : Forces 13 101 12 [1,3,0,6,0,5,11,7,8,9,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step125320 : Forces 13 101 11 [1,3,0,6,0,5,0,7,8,9,10,2] [] Required := by
  refine splitGap ?_ step199438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199439⟩, True.intro⟩, step199440⟩, True.intro⟩, step199441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68603 : Forces 13 101 10 [1,3,0,6,0,5,0,7,8,9,0,2] [] Required := by
  refine splitGap ?_ step125316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125317⟩, True.intro⟩, step125318⟩, True.intro⟩, step125319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125320⟩, True.intro⟩
  decide +kernel

theorem step125321 : Forces 13 101 11 [1,3,0,6,0,5,0,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125322 : Forces 13 101 11 [1,3,10,6,0,5,0,7,8,0,9,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step125323 : Forces 13 101 11 [1,3,0,6,10,5,0,7,8,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step125324 : Forces 13 101 11 [1,3,0,6,0,5,10,7,8,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step289286 : Forces 13 101 13 [1,3,0,6,0,5,0,7,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289287 : Forces 13 101 13 [1,3,12,6,0,5,0,7,8,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step289288 : Forces 13 101 13 [1,3,0,6,12,5,0,7,8,10,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step289289 : Forces 13 101 13 [1,3,0,6,0,5,12,7,8,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step199442 : Forces 13 101 12 [1,3,0,6,0,5,0,7,8,10,9,2] [] Required := by
  refine splitGap ?_ step289286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289287⟩, True.intro⟩, step289288⟩, True.intro⟩, step289289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125325 : Forces 13 101 11 [1,3,0,6,0,5,0,7,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step199442
  decide +kernel

theorem step68604 : Forces 13 101 10 [1,3,0,6,0,5,0,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step125321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125322⟩, True.intro⟩, step125323⟩, True.intro⟩, step125324⟩, True.intro⟩, True.intro⟩, step125325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32222 : Forces 13 101 9 [1,3,0,6,0,5,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step68599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68600⟩, True.intro⟩, step68601⟩, True.intro⟩, step68602⟩, True.intro⟩, True.intro⟩, step68603⟩, step68604⟩, True.intro⟩
  decide +kernel

theorem step68605 : Forces 13 101 10 [1,3,0,6,0,5,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68606 : Forces 13 101 10 [1,3,9,6,0,5,0,7,0,8,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step68607 : Forces 13 101 10 [1,3,0,6,9,5,0,7,0,8,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step125326 : Forces 13 101 11 [1,3,0,6,0,5,9,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125327 : Forces 13 101 11 [1,3,10,6,0,5,9,7,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step125328 : Forces 13 101 11 [1,3,0,6,10,5,9,7,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step125329 : Forces 13 101 11 [1,3,0,6,0,5,9,7,10,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step199443 : Forces 13 101 12 [1,3,0,6,0,5,9,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step199444 : Forces 13 101 12 [1,3,11,6,0,5,9,7,0,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step199445 : Forces 13 101 12 [1,3,0,6,11,5,9,7,0,8,10,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step199446 : Forces 13 101 12 [1,3,0,6,0,5,9,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step125330 : Forces 13 101 11 [1,3,0,6,0,5,9,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step199443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199444⟩, True.intro⟩, step199445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68608 : Forces 13 101 10 [1,3,0,6,0,5,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step125326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125327⟩, True.intro⟩, step125328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125329⟩, True.intro⟩, step125330⟩, True.intro⟩
  decide +kernel

theorem step125331 : Forces 13 101 11 [1,3,0,6,0,5,0,7,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125332 : Forces 13 101 11 [1,3,10,6,0,5,0,7,9,8,0,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step125333 : Forces 13 101 11 [1,3,0,6,10,5,0,7,9,8,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step125334 : Forces 13 101 11 [1,3,0,6,0,5,10,7,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step199447 : Forces 13 101 12 [1,3,0,6,0,5,0,7,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199448 : Forces 13 101 12 [1,3,11,6,0,5,0,7,9,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step199449 : Forces 13 101 12 [1,3,0,6,11,5,0,7,9,8,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step199450 : Forces 13 101 12 [1,3,0,6,0,5,11,7,9,8,10,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step125335 : Forces 13 101 11 [1,3,0,6,0,5,0,7,9,8,10,2] [] Required := by
  refine splitGap ?_ step199447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199448⟩, True.intro⟩, step199449⟩, True.intro⟩, step199450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68609 : Forces 13 101 10 [1,3,0,6,0,5,0,7,9,8,0,2] [] Required := by
  refine splitGap ?_ step125331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125332⟩, True.intro⟩, step125333⟩, True.intro⟩, step125334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125335⟩, True.intro⟩
  decide +kernel

theorem step125336 : Forces 13 101 11 [1,3,0,6,0,5,0,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125337 : Forces 13 101 11 [1,3,10,6,0,5,0,7,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step289290 : Forces 13 101 13 [1,3,0,6,10,5,0,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289291 : Forces 13 101 13 [1,3,12,6,10,5,0,7,0,8,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289292 : Forces 13 101 13 [1,3,0,6,10,5,12,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step289293 : Forces 13 101 13 [1,3,0,6,10,5,0,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199451 : Forces 13 101 12 [1,3,0,6,10,5,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step289290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289292⟩, True.intro⟩, step289293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125338 : Forces 13 101 11 [1,3,0,6,10,5,0,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step199451
  decide +kernel

theorem step125339 : Forces 13 101 11 [1,3,0,6,0,5,10,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step125340 : Forces 13 101 11 [1,3,0,6,0,5,0,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step68610 : Forces 13 101 10 [1,3,0,6,0,5,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step125336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125337⟩, True.intro⟩, step125338⟩, True.intro⟩, step125339⟩, True.intro⟩, step125340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32223 : Forces 13 101 9 [1,3,0,6,0,5,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step68605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68606⟩, True.intro⟩, step68607⟩, True.intro⟩, step68608⟩, True.intro⟩, step68609⟩, True.intro⟩, step68610⟩, True.intro⟩
  decide +kernel

theorem step68611 : Forces 13 101 10 [1,3,0,6,0,5,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68612 : Forces 13 101 10 [1,3,9,6,0,5,0,7,0,0,8,2] [] Required := by
  refine priced 10003 [(667,p 0x1964c4a0992730f18a40c51852882942),(1333,p 0x32992941120e61a2948),(667,p 0x4a52)] ?_
  decide +kernel

theorem step199452 : Forces 13 101 12 [1,3,0,6,9,5,0,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step199453 : Forces 13 101 12 [1,3,11,6,9,5,0,7,0,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step199454 : Forces 13 101 12 [1,3,0,6,9,5,11,7,0,0,8,2] [] Required := by
  refine priced 9997 [(417,p 0x659312814938a4984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step199455 : Forces 13 101 12 [1,3,0,6,9,5,0,7,11,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520992730839441c834618830c2)] ?_
  decide +kernel

theorem step289294 : Forces 13 101 13 [1,3,0,6,9,5,0,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289295 : Forces 13 101 13 [1,3,12,6,9,5,0,7,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step289296 : Forces 13 101 13 [1,3,0,6,9,5,12,7,0,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step289297 : Forces 13 101 13 [1,3,0,6,9,5,0,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step199456 : Forces 13 101 12 [1,3,0,6,9,5,0,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step289294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289296⟩, True.intro⟩, step289297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125341 : Forces 13 101 11 [1,3,0,6,9,5,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step199452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199454⟩, True.intro⟩, step199455⟩, step199456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68613 : Forces 13 101 10 [1,3,0,6,9,5,0,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125341
  decide +kernel

theorem step199457 : Forces 13 101 12 [1,3,0,6,0,5,9,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step199458 : Forces 13 101 12 [1,3,11,6,0,5,9,7,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 21 ?_
  decide +kernel

theorem step199459 : Forces 13 101 12 [1,3,0,6,11,5,9,7,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step289298 : Forces 13 101 13 [1,3,0,6,0,5,9,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289299 : Forces 13 101 13 [1,3,12,6,0,5,9,7,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step289300 : Forces 13 101 13 [1,3,0,6,12,5,9,7,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step368933 : Forces 13 101 14 [1,3,0,6,0,5,9,7,11,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step368934 : Forces 13 101 14 [1,3,13,6,0,5,9,7,11,12,8,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step368935 : Forces 13 101 14 [1,3,0,6,13,5,9,7,11,12,8,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step289301 : Forces 13 101 13 [1,3,0,6,0,5,9,7,11,12,8,2] [] Required := by
  refine splitGap ?_ step368933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368934⟩, True.intro⟩, step368935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199460 : Forces 13 101 12 [1,3,0,6,0,5,9,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step289298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289299⟩, True.intro⟩, step289300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199461 : Forces 13 101 12 [1,3,0,6,0,5,9,7,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step125342 : Forces 13 101 11 [1,3,0,6,0,5,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step199457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199458⟩, True.intro⟩, step199459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199460⟩, step199461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68614 : Forces 13 101 10 [1,3,0,6,0,5,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125342
  decide +kernel

theorem step199462 : Forces 13 101 12 [1,3,0,6,0,5,0,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199463 : Forces 13 101 12 [1,3,11,6,0,5,0,7,9,0,8,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step199464 : Forces 13 101 12 [1,3,0,6,11,5,0,7,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step199465 : Forces 13 101 12 [1,3,0,6,0,5,11,7,9,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step289302 : Forces 13 101 13 [1,3,0,6,0,5,0,7,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289303 : Forces 13 101 13 [1,3,12,6,0,5,0,7,9,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step368936 : Forces 13 101 14 [1,3,0,6,12,5,0,7,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step368937 : Forces 13 101 14 [1,3,13,6,12,5,0,7,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step368938 : Forces 13 101 14 [1,3,0,6,12,5,13,7,9,11,8,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step289304 : Forces 13 101 13 [1,3,0,6,12,5,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step368936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step368937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step368938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289305 : Forces 13 101 13 [1,3,0,6,0,5,12,7,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step199466 : Forces 13 101 12 [1,3,0,6,0,5,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step289302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289303⟩, True.intro⟩, step289304⟩, True.intro⟩, step289305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125343 : Forces 13 101 11 [1,3,0,6,0,5,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step199462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199463⟩, True.intro⟩, step199464⟩, True.intro⟩, step199465⟩, True.intro⟩, True.intro⟩, step199466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68615 : Forces 13 101 10 [1,3,0,6,0,5,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125343
  decide +kernel

theorem step199467 : Forces 13 101 12 [1,3,0,6,0,5,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199468 : Forces 13 101 12 [1,3,11,6,0,5,0,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step199469 : Forces 13 101 12 [1,3,0,6,11,5,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step289306 : Forces 13 101 13 [1,3,0,6,0,5,11,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289307 : Forces 13 101 13 [1,3,12,6,0,5,11,7,0,9,8,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step289308 : Forces 13 101 13 [1,3,0,6,12,5,11,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289309 : Forces 13 101 13 [1,3,0,6,0,5,11,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step199470 : Forces 13 101 12 [1,3,0,6,0,5,11,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step289306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289307⟩, True.intro⟩, step289308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289310 : Forces 13 101 13 [1,3,0,6,0,5,0,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289311 : Forces 13 101 13 [1,3,12,6,0,5,0,7,11,9,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step289312 : Forces 13 101 13 [1,3,0,6,12,5,0,7,11,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step289313 : Forces 13 101 13 [1,3,0,6,0,5,12,7,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step199471 : Forces 13 101 12 [1,3,0,6,0,5,0,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step289310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289311⟩, True.intro⟩, step289312⟩, True.intro⟩, step289313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125344 : Forces 13 101 11 [1,3,0,6,0,5,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step199467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199468⟩, True.intro⟩, step199469⟩, True.intro⟩, step199470⟩, True.intro⟩, step199471⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68616 : Forces 13 101 10 [1,3,0,6,0,5,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step125344
  decide +kernel

theorem step32224 : Forces 13 101 9 [1,3,0,6,0,5,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step68611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68612⟩, True.intro⟩, step68613⟩, True.intro⟩, step68614⟩, True.intro⟩, step68615⟩, step68616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14455 : Forces 13 101 8 [1,3,0,6,0,5,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step32218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32219⟩, True.intro⟩, step32220⟩, True.intro⟩, step32221⟩, True.intro⟩, step32222⟩, step32223⟩, step32224⟩, True.intro⟩
  decide +kernel

end Pure13L101
