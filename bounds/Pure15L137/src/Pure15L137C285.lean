import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7602 : Forces 15 137 11 [1,6,9,0,0,0,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a278c41852082902),(2,p 0x3aeae5a9254941c89e68841842082102),(2,p 0x3abaa52924c841c79a2108)] ?_
  decide +kernel

theorem step7603 : Forces 15 137 11 [1,6,9,10,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x1d75d39492e5a0e5531ca40e51862883142),(322,p 0x1d7572d492a520e44f18a40a51852882942),(645,p 0x3adae5a924c941c79a2948),(323,p 0xeaea94a49321071e314a)] ?_
  decide +kernel

theorem step16702 : Forces 15 137 12 [1,6,9,0,10,0,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16703 : Forces 15 137 12 [1,6,9,11,10,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step28356 : Forces 15 137 13 [1,6,9,0,10,11,8,0,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step28357 : Forces 15 137 13 [1,6,9,12,10,11,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step28358 : Forces 15 137 13 [1,6,9,0,10,11,8,12,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step28359 : Forces 15 137 13 [1,6,9,0,10,11,8,0,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step28360 : Forces 15 137 13 [1,6,9,0,10,11,8,0,4,0,12,0,3,2] [] Required := by
  refine priced 10000 [(465,p 0x74e62ce9ca4972d0714830941478e41862083102),(78,p 0x3a73165cb524a92838941868a41842082102),(542,p 0x3a73165cb524992838841858841842082102),(233,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step28361 : Forces 15 137 13 [1,6,9,0,10,11,8,0,4,0,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step16704 : Forces 15 137 12 [1,6,9,0,10,11,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step28356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28358⟩, True.intro⟩, step28359⟩, step28360⟩, step28361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16705 : Forces 15 137 12 [1,6,9,0,10,0,8,11,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step16706 : Forces 15 137 12 [1,6,9,0,10,0,8,0,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step16707 : Forces 15 137 12 [1,6,9,0,10,0,8,0,4,0,11,0,3,2] [] Required := by
  refine priced 9999 [(343,p 0xe9cc59d39492e5a0e54931478e41862083102),(49,p 0xe9cc59d39492e520e4c931478c41852082902),(686,p 0xe9cc5972d492a4a0e44731458a41842082102),(147,p 0x3a73165cb524992838f1cc5162106),(99,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step16708 : Forces 15 137 12 [1,6,9,0,10,0,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7604 : Forces 15 137 11 [1,6,9,0,10,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16703⟩, True.intro⟩, step16704⟩, True.intro⟩, step16705⟩, True.intro⟩, step16706⟩, step16707⟩, step16708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7605 : Forces 15 137 11 [1,6,9,0,0,10,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(85,p 0x1d75d39492e5a0e29062678e41862083102),(342,p 0x1d75d39492e520e29062678e41862083102),(171,p 0x1d7572d492a4a0e25061e68a41842082102),(513,p 0x1d7572d492a4a0e21061e58841842082102),(257,p 0x3abaa529225081a2108)] ?_
  decide +kernel

theorem step7606 : Forces 15 137 11 [1,6,9,0,0,0,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(167,p 0x1d75d2d4916a40b51caa688e41862083102),(1166,p 0x1d7572d4914a40a51c89e58a41842082102),(500,p 0x75754a52479a2108)] ?_
  decide +kernel

theorem step7607 : Forces 15 137 11 [1,6,9,0,0,0,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 5001 [(244,p 0x1d74e5a872d25cb41caa678e41862083102),(61,p 0x1d74e5a872d25ca41caa278c41852082902),(15,p 0x1d74b5a85ad254941c79e58a41842082102),(107,p 0x1d64b5a85ad254941c79a58841842082102),(15,p 0x3a5ad625081e5922106),(259,p 0xe96b5894206962108)] ?_
  decide +kernel

theorem step7608 : Forces 15 137 11 [1,6,9,0,0,0,8,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d398b3a72925cb41caa678e41862083102),(209,p 0x1d398b3a72925cb41caa678e41852082902),(416,p 0x1d398b2e5a9254941c89e58a41842082102),(417,p 0x1d398b2e5a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step7609 : Forces 15 137 11 [1,6,9,0,0,0,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step3097 : Forces 15 137 10 [1,6,9,0,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7603⟩, step7604⟩, step7605⟩, True.intro⟩, step7606⟩, True.intro⟩, step7607⟩, step7608⟩, step7609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7610 : Forces 15 137 11 [1,6,0,9,0,0,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c9a2394834518828c2),(2,p 0x3aeae5a9254941c89e314824418820c2),(2,p 0xeaea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step7611 : Forces 15 137 11 [1,6,10,9,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0x1d75d39492e5a0e5531ca40e51862883142),(322,p 0x1d7572d492a520e44f18a40a51852882942),(645,p 0x3adae5a924c941c79a2948),(323,p 0xeaea94a49321071e314a)] ?_
  decide +kernel

theorem step7612 : Forces 15 137 11 [1,6,0,9,10,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d75d39492e520e4c9314418834518828c2),(263,p 0x1d75d31492e520e4c8314398834518828c2),(527,p 0x1d7592d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step16709 : Forces 15 137 12 [1,6,0,9,0,10,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step16710 : Forces 15 137 12 [1,6,11,9,0,10,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step16711 : Forces 15 137 12 [1,6,0,9,11,10,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x75d74e524b94838a4184a0a34618830c2),(23809,p 0x75d74e524b94838a4184a0a34518828c2),(11905,p 0x75d74e524b9483894184a0a34518828c2),(59524,p 0x3aeae5a9254941c420c2c418820c2),(11905,p 0x1d5d52949264a0e24318818c2),(11904,p 0x1d5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step16712 : Forces 15 137 12 [1,6,0,9,0,10,8,11,4,0,0,0,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0xebae9ca48b520528e294626394834618830c2),(23809,p 0xebae9ca48b520528e294626394834518828c2),(11905,p 0x75d74e5245a90294726394834518828c2),(47619,p 0x3aeae5a9229481e31482c418820c2),(11905,p 0x3aeae5a9229481e29482c418820c2),(11905,p 0x1d5d529491a294824318818c2),(11904,p 0x75754a524314a1c318818c2)] ?_
  decide +kernel

theorem step16713 : Forces 15 137 12 [1,6,0,9,0,10,8,0,4,11,0,0,3,2] [] Required := by
  refine priced 10000 [(220,p 0xeba72d439692e520e29062639483c618830c2),(384,p 0xeba72d439692e520e290622394834518828c2),(330,p 0xeba5ad42d692a520e25061e31482c418820c2),(165,p 0xe96b59321071a294824418820c2)] ?_
  decide +kernel

theorem step16714 : Forces 15 137 12 [1,6,0,9,0,10,8,0,4,0,11,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28362 : Forces 15 137 13 [1,6,0,9,0,10,8,0,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28363 : Forces 15 137 13 [1,6,12,9,0,10,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step28364 : Forces 15 137 13 [1,6,0,9,12,10,8,0,4,0,0,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x3ae9ca4972907148309414420834618830c2),(1,p 0xeb2629254a41c4a0c2c518828c2),(1,p 0xeb25a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step28365 : Forces 15 137 13 [1,6,0,9,0,10,8,12,4,0,0,11,3,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step28366 : Forces 15 137 13 [1,6,0,9,0,10,8,0,4,12,0,11,3,2] [] Required := by
  refine collision 8 10 11 14 16 ?_
  decide +kernel

theorem step28367 : Forces 15 137 13 [1,6,0,9,0,10,8,0,4,0,12,11,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1d39492a520e25061e394834518828c2),(588,p 0x192d492a4a0e25061e394824418820c2),(589,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step16715 : Forces 15 137 12 [1,6,0,9,0,10,8,0,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step28362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28363⟩, True.intro⟩, step28364⟩, True.intro⟩, True.intro⟩, step28365⟩, True.intro⟩, step28366⟩, step28367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7613 : Forces 15 137 11 [1,6,0,9,0,10,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16710⟩, True.intro⟩, step16711⟩, True.intro⟩, True.intro⟩, step16712⟩, True.intro⟩, step16713⟩, step16714⟩, step16715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7614 : Forces 15 137 11 [1,6,0,9,0,0,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(323,p 0x1d75d394916a40a51c9a639482c518828c2),(161,p 0x1d7572d4914a40a51c99e31482c518828c2),(806,p 0x1d7572d4914a40a51c99e31482c418820c2),(323,p 0xc630294a)] ?_
  decide +kernel

theorem step7615 : Forces 15 137 11 [1,6,0,9,0,0,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 10003 [(275,p 0x1d74e5a872d25cb41caa639483c618830c2),(78,p 0x1d74e5a872d25ca41caa6394834518828c2),(353,p 0x1d74e5a872d25ca41caa2394834518828c2),(39,p 0xeae5ad454941c79a294824418820c2),(471,p 0x3a5ad64c841c796294824318818c2)] ?_
  decide +kernel

theorem step7616 : Forces 15 137 11 [1,6,0,9,0,0,8,0,4,0,10,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925ca41c9a2394834518828c2),(1,p 0x1d398b2e5a9254941c89e314824418820c2)] ?_
  decide +kernel

theorem step16716 : Forces 15 137 12 [1,6,0,9,0,0,8,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step16717 : Forces 15 137 12 [1,6,11,9,0,0,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(528,p 0x75d31492a520e4cf1ca40c51852882942),(117,p 0x7572d492a4a0e44f18a40a51852882942),(176,p 0x1d5cb524a9283913c62902946),(88,p 0xeae5a9254941c89e3148),(117,p 0xeae5a9254941c79e3148),(176,p 0xeae5a9254941c79a2948),(499,p 0x2ea94a49321071e314a),(176,p 0x2ea94a49321071e294a)] ?_
  decide +kernel

theorem step28368 : Forces 15 137 13 [1,6,0,9,11,0,8,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step28369 : Forces 15 137 13 [1,6,12,9,11,0,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c99062873103186),(2,p 0x7572d492a4a0e4473143188),(2,p 0x2ea94a49321071e318a)] ?_
  decide +kernel

theorem step28370 : Forces 15 137 13 [1,6,0,9,11,12,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step28371 : Forces 15 137 13 [1,6,0,9,11,0,8,12,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step28372 : Forces 15 137 13 [1,6,0,9,11,0,8,0,4,12,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d431692a520e4c831439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step28373 : Forces 15 137 13 [1,6,0,9,11,0,8,0,4,0,12,10,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x1d39492e520e549314398834618830c2),(23809,p 0x1d39492e520e549314398834518828c2),(11905,p 0x1d39492e520e4c9314398834518828c2),(47619,p 0x172d492a4a0e44731431882c418820c2),(11905,p 0xb96a495250722398a2c418820c2),(11905,p 0xa94a49325071e318a24318818c2),(11904,p 0xa94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step16718 : Forces 15 137 12 [1,6,0,9,11,0,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step28368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28369⟩, True.intro⟩, True.intro⟩, step28370⟩, True.intro⟩, step28371⟩, True.intro⟩, step28372⟩, step28373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28374 : Forces 15 137 13 [1,6,0,9,0,11,8,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28375 : Forces 15 137 13 [1,6,12,9,0,11,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step28376 : Forces 15 137 13 [1,6,0,9,12,11,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 50 [(2,p 0x3ae9ca497290714830941442083c618830c2),(1,p 0x1d74e524a9483894184a0a34518828c2),(2,p 0xeae5a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step28377 : Forces 15 137 13 [1,6,0,9,0,11,8,12,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(133,p 0x3ae9ca48c5205a8e29462a49483c618830c2),(267,p 0x1d5cb524529029471e39482c418820c2),(1067,p 0xeae5a9229481e314824418820c2),(400,p 0x54a524294a)] ?_
  decide +kernel

theorem step38348 : Forces 15 137 15 [1,6,0,9,0,11,8,0,4,12,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38349 : Forces 15 137 15 [1,6,14,9,0,11,8,0,4,12,0,10,3,2] [] Required := by
  refine priced 10003 [(385,p 0x1d396a1ab495290712830f1ca40c51852882942),(769,p 0x3a5ad42d692a4a0e21061e3148),(1154,p 0x5ad62508162948)] ?_
  decide +kernel

theorem step38350 : Forces 15 137 15 [1,6,0,9,14,11,8,0,4,12,0,10,3,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0xb5ac4a101c318818c2),(370,p 0x4210)] ?_
  decide +kernel

theorem step38351 : Forces 15 137 15 [1,6,0,9,0,11,8,14,4,12,0,10,3,2] [] Required := by
  refine priced 9999 [(1333,p 0x3a62d42d691e314824418820c2),(667,p 0xb5ac294a1c318818c2),(2667,p 0x294a)] ?_
  decide +kernel

theorem step38352 : Forces 15 137 15 [1,6,0,9,0,11,8,0,4,12,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35095 : Forces 15 137 14 [1,6,0,9,0,11,8,0,4,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step38348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38349⟩, True.intro⟩, step38350⟩, True.intro⟩, True.intro⟩, step38351⟩, True.intro⟩, True.intro⟩, step38352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28378 : Forces 15 137 13 [1,6,0,9,0,11,8,0,4,12,0,10,3,2] [] Required := by
  refine advance 11 13 ?_ step35095
  decide +kernel

theorem step28379 : Forces 15 137 13 [1,6,0,9,0,11,8,0,4,0,12,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1d39492a520e25061e394834518828c2),(588,p 0x192d492a4a0e25061e394824418820c2),(589,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step16719 : Forces 15 137 12 [1,6,0,9,0,11,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step28374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28375⟩, True.intro⟩, step28376⟩, True.intro⟩, True.intro⟩, step28377⟩, True.intro⟩, step28378⟩, step28379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16720 : Forces 15 137 12 [1,6,0,9,0,0,8,11,4,0,0,10,3,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step16721 : Forces 15 137 12 [1,6,0,9,0,0,8,0,4,11,0,10,3,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step16722 : Forces 15 137 12 [1,6,0,9,0,0,8,0,4,0,11,10,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3a72925ca41caa6394834618830c2),(23809,p 0x3a72925ca41caa6394834518828c2),(11905,p 0x3a72925ca41c9a6394834518828c2),(47619,p 0x2e5a9254941c89e31482c418820c2),(11905,p 0x2e5a9254941c89e29482c418820c2),(11905,p 0x2a52924c941c79a294824318818c2),(11904,p 0xa94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step7617 : Forces 15 137 11 [1,6,0,9,0,0,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16717⟩, True.intro⟩, step16718⟩, step16719⟩, True.intro⟩, step16720⟩, True.intro⟩, step16721⟩, step16722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3098 : Forces 15 137 10 [1,6,0,9,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7611⟩, True.intro⟩, step7612⟩, step7613⟩, True.intro⟩, step7614⟩, True.intro⟩, step7615⟩, step7616⟩, step7617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7618 : Forces 15 137 11 [1,6,0,0,9,0,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16723 : Forces 15 137 12 [1,6,10,0,9,0,8,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16724 : Forces 15 137 12 [1,6,10,11,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step28380 : Forces 15 137 13 [1,6,10,0,9,11,8,0,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a497290712830841478c41852082902),(2,p 0x75d5cb524a92838841868841842082102),(2,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step28381 : Forces 15 137 13 [1,6,10,12,9,11,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step28382 : Forces 15 137 13 [1,6,10,0,9,11,8,12,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step28383 : Forces 15 137 13 [1,6,10,0,9,11,8,0,4,12,0,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step28384 : Forces 15 137 13 [1,6,10,0,9,11,8,0,4,0,12,0,3,2] [] Required := by
  refine priced 10002 [(492,p 0x74e62ce9ca4972d0714830941478e41862083102),(273,p 0x3a73165cb524a92838941868a41842082102),(383,p 0x74e62cb94a4932507162106),(54,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step28385 : Forces 15 137 13 [1,6,10,0,9,11,8,0,4,0,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16725 : Forces 15 137 12 [1,6,10,0,9,11,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step28380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28382⟩, True.intro⟩, step28383⟩, step28384⟩, step28385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16726 : Forces 15 137 12 [1,6,10,0,9,0,8,11,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(165,p 0xebae9ca48b5205a8e4c931478c41852082902),(579,p 0xebac96a48b520528e4c831468a41852082902),(413,p 0x75d5cb524529044731458a41842082102),(496,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step28386 : Forces 15 137 13 [1,6,10,0,9,0,8,0,4,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step28387 : Forces 15 137 13 [1,6,10,12,9,0,8,0,4,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step28388 : Forces 15 137 13 [1,6,10,0,9,12,8,0,4,11,0,0,3,2] [] Required := by
  refine priced 9996 [(650,p 0x75d396a1cb4972d0714830941478e41862083102),(163,p 0x3ab96b5132107122106),(244,p 0x3a5ad64c841c2108),(325,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step28389 : Forces 15 137 13 [1,6,10,0,9,0,8,12,4,11,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step28390 : Forces 15 137 13 [1,6,10,0,9,0,8,0,4,11,12,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x74e62c731439892e5a0e4c931478e41852082902)] ?_
  decide +kernel

theorem step28391 : Forces 15 137 13 [1,6,10,0,9,0,8,0,4,11,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16727 : Forces 15 137 12 [1,6,10,0,9,0,8,0,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step28386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28387⟩, True.intro⟩, step28388⟩, True.intro⟩, step28389⟩, True.intro⟩, True.intro⟩, step28390⟩, step28391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28392 : Forces 15 137 13 [1,6,10,0,9,0,8,0,4,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step28393 : Forces 15 137 13 [1,6,10,12,9,0,8,0,4,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step35096 : Forces 15 137 14 [1,6,10,0,9,12,8,0,4,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step35097 : Forces 15 137 14 [1,6,10,13,9,12,8,0,4,0,11,0,3,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step35098 : Forces 15 137 14 [1,6,10,0,9,12,8,13,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step35099 : Forces 15 137 14 [1,6,10,0,9,12,8,0,4,13,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step35100 : Forces 15 137 14 [1,6,10,0,9,12,8,0,4,0,11,13,3,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28394 : Forces 15 137 13 [1,6,10,0,9,12,8,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step35096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35098⟩, True.intro⟩, step35099⟩, True.intro⟩, step35100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28395 : Forces 15 137 13 [1,6,10,0,9,0,8,12,4,0,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step28396 : Forces 15 137 13 [1,6,10,0,9,0,8,0,4,12,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step28397 : Forces 15 137 13 [1,6,10,0,9,0,8,0,4,0,11,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16728 : Forces 15 137 12 [1,6,10,0,9,0,8,0,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step28392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28393⟩, True.intro⟩, step28394⟩, True.intro⟩, step28395⟩, True.intro⟩, step28396⟩, True.intro⟩, step28397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16729 : Forces 15 137 12 [1,6,10,0,9,0,8,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7619 : Forces 15 137 11 [1,6,10,0,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16724⟩, True.intro⟩, step16725⟩, True.intro⟩, step16726⟩, True.intro⟩, step16727⟩, step16728⟩, step16729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7620 : Forces 15 137 11 [1,6,0,10,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 99 [(5,p 0x1d75d39492e520e4c9314398834518828c2),(3,p 0x1d7592d492a520e4c831439882c518828c2),(1,p 0x1d7572d492a520e4c731439882c518828c2),(1,p 0x1d7572d492a4a0e44731431882c518828c2),(1,p 0xeaea94a49321071e318a24318818c2)] ?_
  decide +kernel

theorem step7621 : Forces 15 137 11 [1,6,0,0,9,10,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(275,p 0x1d75d39492e5a0e290612828f3c618830c2),(275,p 0x1d75d39492e520e290612828f3c618830c2),(153,p 0xebab96a495250712830d2c418820c2),(214,p 0x75d5ca524992838b24318818c2),(276,p 0x75954a524992838b1c318818c2),(30,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step7622 : Forces 15 137 11 [1,6,0,0,9,0,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x1d75d394916a40b51c992628f34518828c2),(454,p 0x1d7572d4914a40a51c990628d2c518828c2),(455,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step7623 : Forces 15 137 11 [1,6,0,0,9,0,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 10002 [(220,p 0x1d74e5a872d25cb41ca92628f34618830c2),(221,p 0x1d74e5a872d25ca41ca92628f34618830c2),(220,p 0x1d74e5a872d25ca41ca92628f34518828c2),(88,p 0x1d74c5a85ad254a41c88e628d2c518828c2),(88,p 0xeae5ad454941c78c628b24318818c2),(396,p 0x3a5ad625080c630b1c318818c2)] ?_
  decide +kernel

theorem step7624 : Forces 15 137 11 [1,6,0,0,9,0,8,0,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x1d398b3a72925ca41c992628f34518828c2),(555,p 0x1d398b2e5a9254941c98e628d2c418820c2)] ?_
  decide +kernel

theorem step16730 : Forces 15 137 12 [1,6,0,0,9,0,8,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16731 : Forces 15 137 12 [1,6,11,0,9,0,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 9999 [(588,p 0x75d39492e520e4c931478c41852082902),(1177,p 0x1954a524990838f18c5162106)] ?_
  decide +kernel

theorem step28398 : Forces 15 137 13 [1,6,0,11,9,0,8,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step28399 : Forces 15 137 13 [1,6,12,11,9,0,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c99062873103186),(2,p 0x7572d492a4a0e4473143188),(2,p 0x2ea94a49321071e318a)] ?_
  decide +kernel

theorem step28400 : Forces 15 137 13 [1,6,0,11,9,12,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step28401 : Forces 15 137 13 [1,6,0,11,9,0,8,12,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step28402 : Forces 15 137 13 [1,6,0,11,9,0,8,0,4,12,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x3a72d431692a520e4c831439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step28403 : Forces 15 137 13 [1,6,0,11,9,0,8,0,4,0,12,10,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x1d39492e520e549314398834618830c2),(23809,p 0x1d39492e520e549314398834518828c2),(11905,p 0x1d39492e520e4c9314398834518828c2),(47619,p 0x172d492a4a0e44731431882c418820c2),(11905,p 0xb96a495250722398a2c418820c2),(11905,p 0xa94a49325071e318a24318818c2),(11904,p 0xa94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step16732 : Forces 15 137 12 [1,6,0,11,9,0,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step28398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28399⟩, True.intro⟩, True.intro⟩, step28400⟩, True.intro⟩, step28401⟩, True.intro⟩, step28402⟩, step28403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16733 : Forces 15 137 12 [1,6,0,0,9,11,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 10003 [(60,p 0x75d39492e520e29061282933c618830c2),(164,p 0x75d39492e520e250612828f3c618830c2),(269,p 0x75d39492e520e250612828f34518828c2),(165,p 0x75d39492a520e250612828f34518828c2),(418,p 0x1b54a524992838b24318818c2),(359,p 0x1754a524990838b1c318818c2)] ?_
  decide +kernel

theorem step16734 : Forces 15 137 12 [1,6,0,0,9,0,8,11,4,0,0,10,3,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step16735 : Forces 15 137 12 [1,6,0,0,9,0,8,0,4,11,0,10,3,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step16736 : Forces 15 137 12 [1,6,0,0,9,0,8,0,4,0,11,10,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x3a72925ca41ca92628f34618830c2),(23809,p 0x3a72925ca41ca92628f34518828c2),(11905,p 0x3a72925ca41c992628f34518828c2),(47619,p 0x2e5a9254941c88e628d2c418820c2),(11905,p 0x2e5a9254941c88e628b2c418820c2),(11905,p 0x2a52924c941c78c628b24318818c2),(11904,p 0x2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7625 : Forces 15 137 11 [1,6,0,0,9,0,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16731⟩, step16732⟩, True.intro⟩, step16733⟩, True.intro⟩, step16734⟩, True.intro⟩, step16735⟩, step16736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3099 : Forces 15 137 10 [1,6,0,0,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7619⟩, step7620⟩, True.intro⟩, step7621⟩, True.intro⟩, step7622⟩, True.intro⟩, step7623⟩, step7624⟩, step7625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7626 : Forces 15 137 11 [1,6,0,0,0,9,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step7627 : Forces 15 137 11 [1,6,10,0,0,9,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step7628 : Forces 15 137 11 [1,6,0,10,0,9,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(365,p 0x1d75d39492e520e29062639483c618830c2),(104,p 0x1d75d39492e520e290626394834518828c2),(312,p 0x1d7572d492a4a0e25061e314824418820c2),(313,p 0x1d7572d492a4a0e21061e314824418820c2),(156,p 0xeaea94a489420294a1c318818c2)] ?_
  decide +kernel

theorem step7629 : Forces 15 137 11 [1,6,0,0,10,9,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(275,p 0x1d75d39492e5a0e290612828f3c618830c2),(275,p 0x1d75d39492e520e290612828f3c618830c2),(153,p 0xebab96a495250712830d2c418820c2),(214,p 0x75d5ca524992838b24318818c2),(276,p 0x75954a524992838b1c318818c2),(30,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step7630 : Forces 15 137 11 [1,6,0,0,0,9,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x75d5cb52452903cd24418820c2)] ?_
  decide +kernel

theorem step7631 : Forces 15 137 11 [1,6,0,0,0,9,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 41 [(2,p 0x1d74e5a872d25ca41c520c4cf3c618830c2),(2,p 0x1d74c5a85ad254a41c4a0c3cd24418820c2),(1,p 0x74b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step7632 : Forces 15 137 11 [1,6,0,0,0,9,8,0,4,0,10,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x1d398b3a72925cb41c520c4cf3c618830c2),(40,p 0x1d398b3a72925ca41c4a0c4cf3c618830c2),(79,p 0x1d398b3a72925ca41c4a0c4cf34518828c2),(238,p 0x1d398b2e5a9254941c4a0c3cd24418820c2),(357,p 0x1d398b2e5a924c941c420c3cb24418820c2),(119,p 0x1d398b2e5a924c941c420c3cb24318818c2)] ?_
  decide +kernel

theorem step16737 : Forces 15 137 12 [1,6,0,0,0,9,8,0,4,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step16738 : Forces 15 137 12 [1,6,11,0,0,9,8,0,4,0,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step28404 : Forces 15 137 13 [1,6,0,11,0,9,8,0,4,0,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28405 : Forces 15 137 13 [1,6,12,11,0,9,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 25 [(3,p 0x7572d492a4a0e21061e3148),(1,p 0x32a94a49321071a2948),(1,p 0xcaa529225081a2948),(1,p 0x2ea94a489420314a),(2,p 0x1754a524294a)] ?_
  decide +kernel

theorem step28406 : Forces 15 137 13 [1,6,0,11,12,9,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 50 [(2,p 0x3ae9ca497290714830941442083c618830c2),(1,p 0x1d74e524a9483894184a0a34518828c2),(2,p 0xeae5a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step28407 : Forces 15 137 13 [1,6,0,11,0,9,8,12,4,0,0,10,3,2] [] Required := by
  refine priced 10000 [(133,p 0x3ae9ca48c5205a8e29462a49483c618830c2),(267,p 0x1d5cb524529029471e39482c418820c2),(1067,p 0xeae5a9229481e314824418820c2),(400,p 0x54a524294a)] ?_
  decide +kernel

theorem step28408 : Forces 15 137 13 [1,6,0,11,0,9,8,0,4,12,0,10,3,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290622394834518828c2),(370,p 0x5ad6250816294824318818c2),(1111,p 0x10840529418c6)] ?_
  decide +kernel

theorem step28409 : Forces 15 137 13 [1,6,0,11,0,9,8,0,4,0,12,10,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1d39492a520e25061e394834518828c2),(588,p 0x192d492a4a0e25061e394824418820c2),(589,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step16739 : Forces 15 137 12 [1,6,0,11,0,9,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step28404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28405⟩, True.intro⟩, step28406⟩, True.intro⟩, True.intro⟩, step28407⟩, True.intro⟩, step28408⟩, step28409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16740 : Forces 15 137 12 [1,6,0,0,11,9,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 9998 [(288,p 0x75d39492e520e29061282913c618830c2),(216,p 0x75d39492e520e250612828f34518828c2),(143,p 0x75d39492a520e250612828f34518828c2),(504,p 0x1b54a524992838b24318818c2),(216,p 0x5d529491284091c318818c2)] ?_
  decide +kernel

theorem step16741 : Forces 15 137 12 [1,6,0,0,0,9,8,11,4,0,0,10,3,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step16742 : Forces 15 137 12 [1,6,0,0,0,9,8,0,4,11,0,10,3,2] [] Required := by
  refine collision 8 10 11 14 15 ?_
  decide +kernel

theorem step16743 : Forces 15 137 12 [1,6,0,0,0,9,8,0,4,0,11,10,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x3a72925ca41c520c4cf34618830c2),(23809,p 0x3a72925ca41c520c4cf34518828c2),(11905,p 0x3a72925ca41c4a0c4cf34518828c2),(47619,p 0x2e5a9254941c420c3cd2c418820c2),(11905,p 0x2e5a9254941c420c3cb2c418820c2),(11905,p 0x152949264a0e34b24318818c2),(11904,p 0x15294926420e3491c318818c2)] ?_
  decide +kernel

theorem step7633 : Forces 15 137 11 [1,6,0,0,0,9,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step16737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16738⟩, step16739⟩, step16740⟩, True.intro⟩, True.intro⟩, step16741⟩, True.intro⟩, step16742⟩, step16743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3100 : Forces 15 137 10 [1,6,0,0,0,9,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7627⟩, step7628⟩, step7629⟩, True.intro⟩, True.intro⟩, step7630⟩, True.intro⟩, step7631⟩, step7632⟩, step7633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3101 : Forces 15 137 10 [1,6,0,0,0,0,8,9,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0x3aeba62922d4814a3934cf2c518828c2),(98,p 0x3aeb25a922d4814a39344d2c518828c2),(388,p 0x3aeae5a92294814a3933cd2c418820c2),(194,p 0x1d7572d4914a4113cb24418820c2),(97,p 0xeb2a94a48f34b1c318818c2),(194,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step3102 : Forces 15 137 10 [1,6,0,0,0,0,8,0,4,9,0,0,3,2] [] Required := by
  refine priced 9997 [(139,p 0x3ae9cb50e5a4b9683954cf3c618830c2),(139,p 0x3ae9cb50e5a4b9483954cf34518828c2),(416,p 0x3ae9cb50e5a4b94839544f34518828c2),(139,p 0x3ab96b50b5a4a92838f34b24418820c2),(417,p 0x74b5ac990838f34b24318818c2)] ?_
  decide +kernel

theorem step3103 : Forces 15 137 10 [1,6,0,0,0,0,8,0,4,0,9,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x3a731674e524b9683934cf3c618830c2),(1,p 0x3a731674e524b9483934cf34518828c2),(1,p 0x3a73165cb524a9283933cd2c418820c2),(2,p 0x3a73165cb524a9283913cb24418820c2)] ?_
  decide +kernel

end Pure15L137
