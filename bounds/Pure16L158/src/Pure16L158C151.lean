import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4335 : Forces 16 158 11 [1,3,0,0,0,0,0,9,0,6,0,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a325a505d54cf34618830c2),(4,p 0x7df356a325a5055344f34518828c2),(4,p 0x7d92d6a2e52504d13cb24418820c2),(2,p 0x64b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step4336 : Forces 16 158 11 [1,3,10,0,0,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step9375 : Forces 16 158 12 [1,3,0,10,0,0,0,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282eaa6394834618830c2),(4,p 0x3ef9ab5192d282a9a2394834518828c2),(4,p 0x3ec96b51729282689e294824418820c2),(2,p 0xc96b5894a479a294a1c318818c2)] ?_
  decide +kernel

theorem step9376 : Forces 16 158 12 [1,3,11,10,0,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9377 : Forces 16 158 12 [1,3,0,10,11,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(169,p 0x1f7cf5a8d989417549314418834618830c2),(226,p 0x1f7cf5a8c969415548314418834618830c2),(170,p 0x1f7cd5a8b9694154c831439882c518828c2),(28,p 0x1f6cc5a8b96941544831439882c518828c2),(254,p 0x1f6cc5a8b96941544731431882c518828c2),(170,p 0x1f64b5a8b94941544731431882c418820c2)] ?_
  decide +kernel

theorem step9378 : Forces 16 158 12 [1,3,0,10,0,11,0,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622394834618830c2),(555,p 0x1f64b5a8b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9379 : Forces 16 158 12 [1,3,0,10,0,0,11,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(335,p 0x1f7cf5a8c96940b49caa2414834618830c2),(366,p 0x1f7cd5a8b96940a49c9a239482c518828c2),(153,p 0x1f64b5a8b94940a49c89e314824418820c2),(213,p 0x1f64b5a8b94940949c89a294824418820c2),(61,p 0xdae5ad454a4a079a294824418820c2),(31,p 0xcae5ad45494a0796294824318818c2)] ?_
  decide +kernel

theorem step9380 : Forces 16 158 12 [1,3,0,10,0,0,0,9,11,6,0,0,8,5,2] [] Required := by
  refine priced 84 [(3,p 0x1f7cf5a872d231682eaa6414834618830c2),(2,p 0x1f6cc5a85ad22d682a89e31482c518828c2),(4,p 0xfb25ad42d692689e314824418820c2),(1,p 0xdae5ad42d692679a294824418820c2)] ?_
  decide +kernel

theorem step9381 : Forces 16 158 12 [1,3,0,10,0,0,0,9,0,6,11,0,8,5,2] [] Required := by
  refine priced 10001 [(482,p 0x1f3d8b1ec5192d282eaa2414834618830c2),(241,p 0x1f3d8b1ec5192d282eaa239482c518828c2),(241,p 0x18c615292822696294824318818c2),(361,p 0x18c6094a479a294a1c318818c2)] ?_
  decide +kernel

theorem step9382 : Forces 16 158 12 [1,3,0,10,0,0,0,9,0,6,0,11,8,5,2] [] Required := by
  refine priced 10004 [(278,p 0xf9eb5192d282aaa239482c518828c2),(278,p 0xf9eb51729282a8a239482c518828c2),(555,p 0xc98b51529282289a314824418820c2),(556,p 0xb96b51529282279a29481c318818c2),(555,p 0x94a479a294a)] ?_
  decide +kernel

theorem step4337 : Forces 16 158 11 [1,3,0,10,0,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9376⟩, True.intro⟩, step9377⟩, step9378⟩, step9379⟩, True.intro⟩, step9380⟩, True.intro⟩, step9381⟩, step9382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9383 : Forces 16 158 12 [1,3,0,0,10,0,0,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282ea92628f34618830c2),(4,p 0x3ef9ab5192d282a990628f34518828c2),(4,p 0x3ec96b51729282688e628b24418820c2),(2,p 0xc96b5894a478c63091c318818c2)] ?_
  decide +kernel

theorem step9384 : Forces 16 158 12 [1,3,11,0,10,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9385 : Forces 16 158 12 [1,3,0,11,10,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(169,p 0x1f7cf5a8d989417549314418834618830c2),(226,p 0x1f7cf5a8c969415548314418834618830c2),(170,p 0x1f7cd5a8b9694154c831439882c518828c2),(28,p 0x1f6cc5a8b96941544831439882c518828c2),(254,p 0x1f6cc5a8b96941544731431882c518828c2),(170,p 0x1f64b5a8b94941544731431882c418820c2)] ?_
  decide +kernel

theorem step9386 : Forces 16 158 12 [1,3,0,0,10,11,0,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(127,p 0x1f7cf5a8c96941728e612729134618830c2),(126,p 0x1f7cf5a8c96941728e612728f34618830c2),(127,p 0x1f7cf5a8c96941528e612728f34618830c2),(253,p 0x1f7cf5a8c96941528e610728f34618830c2),(126,p 0xfae5ad454a4a088e730b24318818c2),(633,p 0xdae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step9387 : Forces 16 158 12 [1,3,0,0,10,0,11,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9388 : Forces 16 158 12 [1,3,0,0,10,0,0,9,11,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(408,p 0x1f7cf5a86ad231682ea94629134618830c2),(204,p 0x1f6cc5a85ad22d682a88e628d2c518828c2),(204,p 0x7d72d6a2678c628b24318818c2),(817,p 0x6d72d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step9389 : Forces 16 158 12 [1,3,0,0,10,0,0,9,0,6,11,0,8,5,2] [] Required := by
  refine priced 10001 [(590,p 0x1f3d8b1ec5192d282ea92628f34618830c2),(90,p 0x1f3d8b1ec5172d282a890628d2c518828c2),(136,p 0x1f358b18c5172d282a88e628d2c518828c2),(227,p 0x18c60a4a488c63091c318818c2),(68,p 0x18c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step9390 : Forces 16 158 12 [1,3,0,0,10,0,0,9,0,6,0,11,8,5,2] [] Required := by
  refine priced 10000 [(243,p 0xf9eb5192d282aa90629134618830c2),(278,p 0xf9cb51729282a890628f2c518828c2),(104,p 0xc98b515292826890628d2c518828c2),(1215,p 0xc96b51529282278c628b1c318818c2)] ?_
  decide +kernel

theorem step4338 : Forces 16 158 11 [1,3,0,0,10,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9384⟩, step9385⟩, True.intro⟩, step9386⟩, step9387⟩, True.intro⟩, step9388⟩, True.intro⟩, step9389⟩, step9390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9391 : Forces 16 158 12 [1,3,0,0,0,10,0,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d282e51cc4cf34618830c2),(4,p 0x3ef9ab5192d282a49cc44f34518828c2),(4,p 0x3ec96b51729282641cc3cb24418820c2),(2,p 0xc96b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9392 : Forces 16 158 12 [1,3,11,0,0,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9393 : Forces 16 158 12 [1,3,0,11,0,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0x1f7cf5a8c96941728e622394834618830c2),(555,p 0x1f64b5a8b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step9394 : Forces 16 158 12 [1,3,0,0,11,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(127,p 0x1f7cf5a8c96941728e612729134618830c2),(126,p 0x1f7cf5a8c96941728e612728f34618830c2),(127,p 0x1f7cf5a8c96941528e612728f34618830c2),(253,p 0x1f7cf5a8c96941528e610728f34618830c2),(126,p 0xfae5ad454a4a088e730b24318818c2),(633,p 0xdae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step15144 : Forces 16 158 13 [1,3,0,0,0,10,11,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49c524c4cf34618830c2),(4,p 0x1f7cd5a8c96940a49c4a4c44f34518828c2),(4,p 0xfb25ad45ca4a04a4e3cb24418820c2),(2,p 0x64b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step15145 : Forces 16 158 13 [1,3,12,0,0,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step15146 : Forces 16 158 13 [1,3,0,12,0,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10004 [(556,p 0xfbe7ad464b4a05a4e292622414834618830c2),(555,p 0x7d92d6a2e525025271e294824418820c2)] ?_
  decide +kernel

theorem step15147 : Forces 16 158 13 [1,3,0,0,12,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(342,p 0xfbe7ad464b4a05a4e292614929134618830c2),(342,p 0xfbe7ad464b4a0524e292612928f34618830c2),(171,p 0x1f5cb5a8a94940b1c318818c2),(427,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step15148 : Forces 16 158 13 [1,3,0,0,0,10,11,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step15149 : Forces 16 158 13 [1,3,0,0,0,10,11,9,0,6,12,0,8,5,2] [] Required := by
  refine priced 10000 [(113,p 0xf9ec58f628c98940b49c524c4cf34618830c2),(452,p 0xf9ec58f628c96940b49c524c4cf34618830c2),(113,p 0xf9ec58f628c96940b49c524c44f2c518828c2),(113,p 0x3e63165ca4a04a4e3cb24418820c2),(508,p 0xc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step15150 : Forces 16 158 13 [1,3,0,0,0,10,11,9,0,6,0,12,8,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step9395 : Forces 16 158 12 [1,3,0,0,0,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step15144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15145⟩, step15146⟩, step15147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15148⟩, True.intro⟩, step15149⟩, step15150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9396 : Forces 16 158 12 [1,3,0,0,0,10,0,9,11,6,0,0,8,5,2] [] Required := by
  refine priced 9998 [(91,p 0x1f7cf5a86ad231682e51cc4cf34618830c2),(454,p 0x1f7cf5a862d22d682e51cc4cf34618830c2),(364,p 0xfb25ad42d692641cc34d24418820c2),(182,p 0x7572d6a2239cc34b24318818c2),(182,p 0x6d72d6a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step9397 : Forces 16 158 12 [1,3,0,0,0,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine priced 10001 [(482,p 0x1f3d8b1ec5192d282e51cc4cf34618830c2),(241,p 0x1f3d8b1ec5192d282e51cc44f34518828c2),(120,p 0x18c61525282239cc2c91c318818c2),(482,p 0x18c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9398 : Forces 16 158 12 [1,3,0,0,0,10,0,9,0,6,0,11,8,5,2] [] Required := by
  refine priced 10001 [(231,p 0xf9eb5192d282a51cc4d134618830c2),(371,p 0xf9eb5192d282a49cc44d2c518828c2),(278,p 0xc96b51529282241cc3cd24418820c2),(139,p 0xc96b51529282241cc34b24418820c2),(324,p 0xb96b51529282241cc34b1c318818c2),(138,p 0xb96b51529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step4339 : Forces 16 158 11 [1,3,0,0,0,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9392⟩, step9393⟩, step9394⟩, True.intro⟩, step9395⟩, True.intro⟩, step9396⟩, True.intro⟩, step9397⟩, step9398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9399 : Forces 16 158 12 [1,3,0,0,0,0,10,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5192d281693954cf34618830c2),(4,p 0x3ef9ab5192d2814939344f34518828c2),(4,p 0x3ec96b51729281293913cb24418820c2),(2,p 0x192d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9400 : Forces 16 158 12 [1,3,11,0,0,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step9401 : Forces 16 158 12 [1,3,0,11,0,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1f7cf5a8c96940b49caa2414834618830c2),(416,p 0x1f7cd5a8b96940a49c9a239482c518828c2),(417,p 0x1f64b5a8b94940949c89e294824418820c2),(139,p 0xcae5ad45494a079629481c318818c2)] ?_
  decide +kernel

theorem step9402 : Forces 16 158 12 [1,3,0,0,11,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step9403 : Forces 16 158 12 [1,3,0,0,0,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 10001 [(333,p 0x1f7cf5a8c96940b49c524c4d134618830c2),(334,p 0x1f7ce5a8b96940a49c524c44f2c518828c2),(333,p 0xfb25ad454a4a04a4e3cb24418820c2),(333,p 0x195cb5a852522c91c318818c2)] ?_
  decide +kernel

theorem step9404 : Forces 16 158 12 [1,3,0,0,0,0,10,9,11,6,0,0,8,5,2] [] Required := by
  refine priced 10002 [(71,p 0x1f7cf5a86ad2316816b3954cf34618830c2),(286,p 0x1f7cf5a862d22d6816b3954cf34618830c2),(72,p 0x1f7cf5a862d22d6816b39544f2c518828c2),(785,p 0x7d92d6a16b4913cb24418820c2),(357,p 0x6572d6a1a59618c6)] ?_
  decide +kernel

theorem step9405 : Forces 16 158 12 [1,3,0,0,0,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine priced 10004 [(541,p 0x1f3d8b1ec5192d281693954cf34618830c2),(180,p 0x1f3d8b1ec5192d2816939544f2c518828c2),(90,p 0xc630a92940d2c91c318818c2),(540,p 0x318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9406 : Forces 16 158 12 [1,3,0,0,0,0,10,9,0,6,0,11,8,5,2] [] Required := by
  refine collision 6 8 11 13 19 ?_
  decide +kernel

theorem step4340 : Forces 16 158 11 [1,3,0,0,0,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step9399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9400⟩, step9401⟩, step9402⟩, step9403⟩, True.intro⟩, True.intro⟩, step9404⟩, True.intro⟩, step9405⟩, step9406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4341 : Forces 16 158 11 [1,3,0,0,0,0,0,9,10,6,0,0,8,5,2] [] Required := by
  refine priced 10006 [(440,p 0x3ef9eb50d5a462d05d54d134618830c2),(109,p 0x1f64b5a85ad25513cd2c418820c2),(165,p 0x1f64b5a85ad24d13cb24418820c2),(110,p 0x1f64b5a85ad24d134b24418820c2),(165,p 0x1f5cb5a85ad24cf34b24418820c2),(55,p 0x1b5cb5a85ad244d34b1c318818c2),(330,p 0xdae5ad444d34b1c318818c2),(55,p 0xcae5ad444d2cb1c318818c2)] ?_
  decide +kernel

theorem step4342 : Forces 16 158 11 [1,3,0,0,0,0,0,9,0,6,10,0,8,5,2] [] Required := by
  refine priced 10006 [(94,p 0x3e7b163d8a3e62505d74d134618830c2),(374,p 0x3e7b163d8a325a505d545134618830c2),(141,p 0x3e7b163d8a325a505d544f2c518828c2),(94,p 0x3e7b16398a325a505d344d2c518828c2),(585,p 0xc6304a523cd2c91c318818c2),(515,p 0x94a479a59218c6)] ?_
  decide +kernel

theorem step4343 : Forces 16 158 11 [1,3,0,0,0,0,0,9,0,6,0,10,8,5,2] [] Required := by
  refine priced 10003 [(26,p 0x1f3d6a3e72505d54cf34618830c2),(25,p 0x1f3d6a36625055544f34618830c2),(52,p 0x1f3d6a36625055344f34518828c2),(25,p 0x1f3d6a325a5055344f34518828c2),(308,p 0x1f3d6a2e5a5055344f34518828c2),(77,p 0x1f3d6a2e5a5055344d2c518828c2),(461,p 0x192d6a2a525045134b24318818c2),(1000,p 0x172d6a2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step1665 : Forces 16 158 10 [1,3,0,0,0,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step4335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4336⟩, step4337⟩, step4338⟩, step4339⟩, step4340⟩, True.intro⟩, step4341⟩, True.intro⟩, step4342⟩, step4343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1666 : Forces 16 158 10 [1,3,0,0,0,0,0,0,9,6,0,0,8,5,2] [] Required := by
  refine collision 8 10 12 15 15 ?_
  decide +kernel

theorem step1667 : Forces 16 158 10 [1,3,0,0,0,0,0,0,0,6,9,0,8,5,2] [] Required := by
  refine collision 9 11 12 15 15 ?_
  decide +kernel

theorem step1668 : Forces 16 158 10 [1,3,0,0,0,0,0,0,0,6,0,9,8,5,2] [] Required := by
  refine priced 10000 [(173,p 0x3e7ad46d75d544f34618830c2),(58,p 0x3e72d465755344f34518828c2),(174,p 0x3e6ad465755344f34518828c2),(173,p 0x3e6ad45d755344f2c518828c2),(405,p 0x365ad45d54d13cd24418820c2),(404,p 0x2e5ad455344f34b1c318818c2),(87,p 0x5ad64d13cd2c91c318818c2),(144,p 0xb5ac9a279a59218c6)] ?_
  decide +kernel

theorem step811 : Forces 16 158 9 [1,3,0,0,0,0,0,0,0,0,6,0,0,5,2] [8] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f6575d54cf34618830c2),(4,p 0x3ef9ec59b65755344f34518828c2),(4,p 0x3ef98c5975d54d13cb24418820c2),(2,p 0xf98c6154d13cd2c91c318818c2)] ?_
  decide +kernel

end Pure16L158
