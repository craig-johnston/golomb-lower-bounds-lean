import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4389 : Forces 16 158 11 [1,3,0,0,0,8,0,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d92d282e51cc4cf34618830c2),(4,p 0xfbe7b166d92d282a49cc44f34518828c2),(4,p 0xfbe63165d729282641cc3cb24418820c2),(2,p 0x3e63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9474 : Forces 16 158 12 [1,3,10,0,0,8,0,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ec96941728e62678c41862083102),(4,p 0x7df3d8b36c96941524e62278c41852082902),(4,p 0x7df318b2eb94941320e61e58841842082102),(2,p 0x1f318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step9475 : Forces 16 158 12 [1,3,10,11,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(806,p 0x3ef9ec59b64b4a0a9273111ca40c51852882942),(65,p 0x7df358b2eb92941120e61a2948),(194,p 0x7d9318b2eb92941120e61a2948),(32,p 0x7d9318b2ea92941120e61a2948),(32,p 0x1f64c62cbaa4a50447398294a),(226,p 0x7cc630baa4a50447398294a),(32,p 0x35ad2a4a52)] ?_
  decide +kernel

theorem step9476 : Forces 16 158 12 [1,3,10,0,11,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(448,p 0x3ef9ec59f64b4a0b94730939478c41862083102),(149,p 0x3ef9ec59b64b4a0a92730939478c41862083102),(149,p 0x3ef9ec59b64b4a0992730839468c41862083102),(448,p 0x1f64c62cba64a504473982108),(299,p 0xd6b44a52)] ?_
  decide +kernel

theorem step9477 : Forces 16 158 12 [1,3,10,0,0,8,11,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(248,p 0x3ef9ec59f64c4a05a4e2d262688e41872083902),(207,p 0x3ef9ec59b64b4a0524e25262278c41852082902),(206,p 0x3ef9ec59964b4a0524e25262268a41852082902),(41,p 0x3ef9ec5995cb4a04a4e25262268a41852082902),(124,p 0xfb263165d325281a48841842082102),(786,p 0xfb263165d32528162108)] ?_
  decide +kernel

theorem step9478 : Forces 16 158 12 [1,3,10,0,0,8,0,9,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ec599314916a41524e62268c41852082902),(278,p 0x1f64c62cb94a4911ce61a48841842082102),(556,p 0x1f64c62cb94a4911ce61a2108)] ?_
  decide +kernel

theorem step9479 : Forces 16 158 12 [1,3,10,0,0,8,0,9,0,11,6,0,0,5,2] [] Required := by
  refine priced 5002 [(345,p 0x3ef9ec58f628c98941728e62278c41862083102),(172,p 0x7cc6304a521ce7162108),(345,p 0xd6b44a521ce7162108),(345,p 0x39ce)] ?_
  decide +kernel

theorem step9480 : Forces 16 158 12 [1,3,10,0,0,8,0,9,0,0,6,11,0,5,2] [] Required := by
  refine priced 10002 [(115,p 0x3e7b583dab3ec98941728e62678c41862083102),(690,p 0x3e7b583dab36c96941524e62278c41852082902),(172,p 0x3e7b583dab32b96941324e61e58841842082102),(57,p 0x3dad2e99294111ce61a2108)] ?_
  decide +kernel

theorem step9481 : Forces 16 158 12 [1,3,10,0,0,8,0,9,0,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step4390 : Forces 16 158 11 [1,3,10,0,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step9474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9475⟩, step9476⟩, True.intro⟩, step9477⟩, True.intro⟩, step9478⟩, step9479⟩, True.intro⟩, step9480⟩, step9481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9482 : Forces 16 158 12 [1,3,0,10,0,8,0,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ec96941728e626394834618830c2),(4,p 0x7df3d8b36c96941524e622394834518828c2),(4,p 0x7df318b2eb94941320e61e294824418820c2),(2,p 0x7cc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step9483 : Forces 16 158 12 [1,3,11,10,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(806,p 0x3ef9ec59b64b4a0a9273111ca40c51852882942),(65,p 0x7df358b2eb92941120e61a2948),(194,p 0x7d9318b2eb92941120e61a2948),(32,p 0x7d9318b2ea92941120e61a2948),(32,p 0x1f64c62cbaa4a50447398294a),(226,p 0x7cc630baa4a50447398294a),(32,p 0x35ad2a4a52)] ?_
  decide +kernel

theorem step9484 : Forces 16 158 12 [1,3,0,10,11,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(13,p 0x3ef9ec59f64b4a0b94730939441c83c718838c2),(292,p 0x3ef9ec59f64b4a0b94730939439c834618830c2),(14,p 0x3ef9ec59b64b4a0b92730939439c834618830c2),(504,p 0x3ef9ec59b64b4a0a92730839439c834518828c2),(14,p 0x3ef9ec5995cb4a0a92730839439c834518828c2),(106,p 0x1f64c62cbae4a504c839839ca2c518828c2)] ?_
  decide +kernel

theorem step9485 : Forces 16 158 12 [1,3,0,10,0,8,11,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(373,p 0x3ef9ec59f64b4a05a4e292622414834618830c2),(305,p 0x3ef9ec5995cb4a0524e25262239482c518828c2),(169,p 0x3ef9ec5995cb4a04a4e25261e314824418820c2),(272,p 0x1f6cc62cbae4a5025271a294824418820c2),(22,p 0xfb663165d525281a294824418820c2)] ?_
  decide +kernel

theorem step9486 : Forces 16 158 12 [1,3,0,10,0,8,0,9,11,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(21,p 0x3ef9ec59f354918a4172ce626414834618830c2),(533,p 0x3ef9ec59b314916a41728e622394834618830c2),(391,p 0x3ef9ec5992d4916a41324e61e31482c418820c2),(102,p 0x3ed98c5972d4914a41320e61a314824418820c2),(41,p 0xd6b439ce)] ?_
  decide +kernel

theorem step9487 : Forces 16 158 12 [1,3,0,10,0,8,0,9,0,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x3ef9ec58f628d9894172ce622414834618830c2),(404,p 0x3ef9ec58f628c96941728e622414834618830c2),(151,p 0x3ef9ec58f628c96941728e622394834618830c2),(253,p 0x7d9318b2e4a50447398294a24418820c2)] ?_
  decide +kernel

theorem step9488 : Forces 16 158 12 [1,3,0,10,0,8,0,9,0,0,6,11,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x3e7b583dab3ed9894192ce622394834618830c2),(42,p 0x3e7b583dab3ac96941524e622394834518828c2),(808,p 0x3e7b583dab36c96941524e622394834518828c2),(42,p 0x3e7b583dab36c96941524e61a314824418820c2),(60,p 0x3e7b583dab32c96941524e61a314824418820c2),(42,p 0x3e7b583dab32c96941320e61a294824418820c2)] ?_
  decide +kernel

theorem step15240 : Forces 16 158 13 [1,3,0,10,0,8,0,9,0,0,6,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ec96941728e626394834618830c2),(4,p 0x1f3d8b36c96941524e622394834518828c2),(4,p 0x1f318b2eb94941320e61e294824418820c2),(2,p 0xc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step15241 : Forces 16 158 13 [1,3,12,10,0,8,0,9,0,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step15242 : Forces 16 158 13 [1,3,0,10,12,8,0,9,0,0,6,0,11,5,2] [] Required := by
  refine priced 10002 [(34,p 0xf9ec59f64b4a0b94730939441c83c718838c2),(326,p 0xf9ec59f64b4a0b94730939439c834618830c2),(34,p 0xf9ec59b64b4a0a92730939439c834618830c2),(411,p 0xf9ec59b64b4a0a92730839439c834518828c2),(34,p 0xf9ec5995cb4a0a92730839439c834518828c2),(120,p 0x63185d325282239cc24418820c2)] ?_
  decide +kernel

theorem step15243 : Forces 16 158 13 [1,3,0,10,0,8,12,9,0,0,6,0,11,5,2] [] Required := by
  refine priced 10001 [(127,p 0xf9ec59f64b4a05a4e2d2622414834618830c2),(253,p 0xf9ec59f64b4a05a4e292622414834618830c2),(295,p 0xf9ec5995cb4a0524e25262239482c518828c2),(169,p 0xf9ec5995ca4a04a4e25261e314824418820c2),(295,p 0x6cc62cbae4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step19023 : Forces 16 158 14 [1,3,0,10,0,8,0,9,12,0,6,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19024 : Forces 16 158 14 [1,3,13,10,0,8,0,9,12,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step19025 : Forces 16 158 14 [1,3,0,10,13,8,0,9,12,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19026 : Forces 16 158 14 [1,3,0,10,0,8,13,9,12,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19027 : Forces 16 158 14 [1,3,0,10,0,8,0,9,12,13,6,0,11,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3e7b163d8a18c49728e622394834618830c2),(111,p 0xf9ac59320e61a314824418820c2),(222,p 0xd98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step19028 : Forces 16 158 14 [1,3,0,10,0,8,0,9,12,0,6,13,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15244 : Forces 16 158 13 [1,3,0,10,0,8,0,9,12,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step19023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19024⟩, True.intro⟩, step19025⟩, True.intro⟩, step19026⟩, True.intro⟩, True.intro⟩, step19027⟩, True.intro⟩, step19028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15245 : Forces 16 158 13 [1,3,0,10,0,8,0,9,0,12,6,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step15246 : Forces 16 158 13 [1,3,0,10,0,8,0,9,0,0,6,12,11,5,2] [] Required := by
  refine collision 10 12 12 15 18 ?_
  decide +kernel

theorem step9489 : Forces 16 158 12 [1,3,0,10,0,8,0,9,0,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step15240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15241⟩, True.intro⟩, step15242⟩, True.intro⟩, step15243⟩, True.intro⟩, step15244⟩, step15245⟩, True.intro⟩, step15246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4391 : Forces 16 158 11 [1,3,0,10,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step9482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9483⟩, True.intro⟩, step9484⟩, True.intro⟩, step9485⟩, True.intro⟩, step9486⟩, step9487⟩, True.intro⟩, step9488⟩, step9489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4392 : Forces 16 158 11 [1,3,0,0,10,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x7df3d8b3ec96941728e612728f34618830c2),(2,p 0x7df3d8b36c96941524e610728f34518828c2),(1,p 0xf98c6154c94a088e73091c318818c2),(1,p 0xf98c61525290e73891c318818c2)] ?_
  decide +kernel

theorem step4393 : Forces 16 158 11 [1,3,0,0,0,8,10,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 999999 [(16032,p 0x7df3d8b3ec98940b49c5a4c4d13c618830c2),(16032,p 0x7df3d8b3ec96940b49c524c45134618830c2),(22044,p 0x7df3d8b32b96940a49c4a4c44f2c518828c2),(31062,p 0x7df3d8b32b96940a49c4a4c44d2c418820c2),(8016,p 0x1f6cc62cbaa4a5034924418820c2),(30060,p 0x1f64c62cba64a5034924318818c2),(5011,p 0x1f318c2e4a522c91c318818c2)] ?_
  decide +kernel

theorem step9490 : Forces 16 158 12 [1,3,0,0,0,8,0,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x7df3d8b3662922d482a49cc44f34518828c2),(4,p 0x7df318b2e5a9229482641cc3cb24418820c2),(2,p 0xf98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9491 : Forces 16 158 12 [1,3,11,0,0,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ec599314916a41524e62268c41852082902),(834,p 0x7d9318b2e52924473986922106)] ?_
  decide +kernel

theorem step9492 : Forces 16 158 12 [1,3,0,11,0,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(21,p 0x3ef9ec59f354918a4172ce626414834618830c2),(533,p 0x3ef9ec59b314916a41728e622394834618830c2),(391,p 0x3ef9ec5992d4916a41324e61e31482c418820c2),(102,p 0x3ed98c5972d4914a41320e61a314824418820c2),(41,p 0xd6b439ce)] ?_
  decide +kernel

theorem step9493 : Forces 16 158 12 [1,3,0,0,11,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step9494 : Forces 16 158 12 [1,3,0,0,0,8,11,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step9495 : Forces 16 158 12 [1,3,0,0,0,8,0,9,10,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(57,p 0x3ef9ec58f6287b1235882e59cc4cf34618830c2),(510,p 0x1f7cf62c7b1431892e51cc4cf34618830c2),(56,p 0x1f7cf62c7b1431892e51cc44f34618830c2),(284,p 0x7df318b2641cc3cb24418820c2),(198,p 0x7cc63039ce2c91c318818c2),(226,p 0x1218c6)] ?_
  decide +kernel

theorem step9496 : Forces 16 158 12 [1,3,0,0,0,8,0,9,10,0,6,11,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3e7b583dab3e62922d482e51cc4cf34618830c2),(7,p 0x3e7b583dab3662922d482a49cc44f34518828c2),(2,p 0x3e7b583dab3262922d482649cc3cb24418820c2),(3,p 0x739c18c6)] ?_
  decide +kernel

theorem step15247 : Forces 16 158 13 [1,3,0,0,0,8,0,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15248 : Forces 16 158 13 [1,3,12,0,0,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step19029 : Forces 16 158 14 [1,3,0,12,0,8,0,9,10,0,6,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19030 : Forces 16 158 14 [1,3,13,12,0,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step19031 : Forces 16 158 14 [1,3,0,12,13,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step19032 : Forces 16 158 14 [1,3,0,12,0,8,13,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19033 : Forces 16 158 14 [1,3,0,12,0,8,0,9,10,13,6,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step19034 : Forces 16 158 14 [1,3,0,12,0,8,0,9,10,0,6,13,11,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step15249 : Forces 16 158 13 [1,3,0,12,0,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step19029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19030⟩, True.intro⟩, step19031⟩, True.intro⟩, step19032⟩, True.intro⟩, True.intro⟩, step19033⟩, True.intro⟩, step19034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15250 : Forces 16 158 13 [1,3,0,0,12,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 10000 [(247,p 0xf9ec59f354916a41728e612728f34618830c2),(123,p 0xf9ec59b314916a41728e612728f34618830c2),(556,p 0xf9ec5992d4916a41524e610728d2c518828c2),(185,p 0x18c61529490e73891c318818c2)] ?_
  decide +kernel

theorem step15251 : Forces 16 158 13 [1,3,0,0,0,8,12,9,10,0,6,0,11,5,2] [] Required := by
  refine priced 9999 [(272,p 0xf9ec59f314916a40b51c5a8c4d134618830c2),(136,p 0x7cf62cc96a48b520528e44f2c518828c2),(136,p 0x7cf62cc96a48b520528e44d24418820c2),(612,p 0x3e6b165cb52452903cd24418820c2),(341,p 0xc6305a943491c318818c2)] ?_
  decide +kernel

theorem step15252 : Forces 16 158 13 [1,3,0,0,0,8,0,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step15253 : Forces 16 158 13 [1,3,0,0,0,8,0,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 10 12 12 15 18 ?_
  decide +kernel

theorem step9497 : Forces 16 158 12 [1,3,0,0,0,8,0,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step15247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15248⟩, step15249⟩, step15250⟩, True.intro⟩, step15251⟩, True.intro⟩, True.intro⟩, step15252⟩, True.intro⟩, step15253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4394 : Forces 16 158 11 [1,3,0,0,0,8,0,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step9490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9491⟩, step9492⟩, step9493⟩, True.intro⟩, step9494⟩, True.intro⟩, True.intro⟩, step9495⟩, True.intro⟩, step9496⟩, step9497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4395 : Forces 16 158 11 [1,3,0,0,0,8,0,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7df3d8b1ec5192d282e51cc44f34618830c2),(370,p 0xf98c61525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step4396 : Forces 16 158 11 [1,3,0,0,0,8,0,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x7cf6b07b566d92d282a49cc44f34518828c2),(1,p 0x7cf6b07b566592d282649cc44b24418820c2)] ?_
  decide +kernel

theorem step9498 : Forces 16 158 12 [1,3,0,0,0,8,0,9,0,0,6,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167d92d282e51cc4cf34618830c2),(4,p 0x3e7b166d92d282a49cc44f34518828c2),(4,p 0x3e63165d729282641cc3cb24418820c2),(2,p 0x63185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step9499 : Forces 16 158 12 [1,3,11,0,0,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step15254 : Forces 16 158 13 [1,3,0,11,0,8,0,9,0,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3ec96941728e626394834618830c2),(4,p 0x1f3d8b36c96941524e622394834518828c2),(4,p 0x1f318b2eb94941320e61e294824418820c2),(2,p 0xc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step15255 : Forces 16 158 13 [1,3,12,11,0,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step15256 : Forces 16 158 13 [1,3,0,11,12,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10002 [(34,p 0xf9ec59f64b4a0b94730939441c83c718838c2),(326,p 0xf9ec59f64b4a0b94730939439c834618830c2),(34,p 0xf9ec59b64b4a0a92730939439c834618830c2),(411,p 0xf9ec59b64b4a0a92730839439c834518828c2),(34,p 0xf9ec5995cb4a0a92730839439c834518828c2),(120,p 0x63185d325282239cc24418820c2)] ?_
  decide +kernel

theorem step15257 : Forces 16 158 13 [1,3,0,11,0,8,12,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 10001 [(83,p 0xf9ec59f64b4a05a4e2d2626414834618830c2),(250,p 0xf9ec59f64b4a05a4e292622414834618830c2),(334,p 0xf9ec5995cb4a0524e25262239482c518828c2),(250,p 0xf9ec5995cb4a04a4e25261e31482c418820c2),(416,p 0x18c6174c94a0294a1c318818c2)] ?_
  decide +kernel

theorem step19035 : Forces 16 158 14 [1,3,0,11,0,8,0,9,12,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19036 : Forces 16 158 14 [1,3,13,11,0,8,0,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19037 : Forces 16 158 14 [1,3,0,11,13,8,0,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19038 : Forces 16 158 14 [1,3,0,11,0,8,13,9,12,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19039 : Forces 16 158 14 [1,3,0,11,0,8,0,9,12,13,6,0,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3e7b163d8a18c49728e622394834618830c2),(111,p 0xf9ac59320e61a314824418820c2),(222,p 0xd98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step19040 : Forces 16 158 14 [1,3,0,11,0,8,0,9,12,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15258 : Forces 16 158 13 [1,3,0,11,0,8,0,9,12,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19036⟩, True.intro⟩, step19037⟩, True.intro⟩, step19038⟩, True.intro⟩, True.intro⟩, step19039⟩, True.intro⟩, step19040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15259 : Forces 16 158 13 [1,3,0,11,0,8,0,9,0,12,6,0,10,5,2] [] Required := by
  refine priced 42 [(3,p 0xf9ec58f628c96941728e622394834618830c2),(1,p 0x6cc62cb94941120e61a294824418820c2)] ?_
  decide +kernel

theorem step15260 : Forces 16 158 13 [1,3,0,11,0,8,0,9,0,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ec96941728e626394834618830c2),(4,p 0x36c96941524e622394834518828c2),(4,p 0x2eb94941320e61e294824418820c2),(2,p 0xa92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step9500 : Forces 16 158 12 [1,3,0,11,0,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15255⟩, True.intro⟩, step15256⟩, True.intro⟩, step15257⟩, True.intro⟩, step15258⟩, step15259⟩, True.intro⟩, step15260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9501 : Forces 16 158 12 [1,3,0,0,11,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 99 [(5,p 0x1f3d8b3ec96941728e612728f34618830c2),(1,p 0x1f3d8b36c96941524e612728f34618830c2),(2,p 0x1f3d8b32b96941324e610728d2c518828c2),(2,p 0xc98c5974c94a088e73091c318818c2),(1,p 0x631855325280e73891c318818c2)] ?_
  decide +kernel

theorem step9502 : Forces 16 158 12 [1,3,0,0,0,8,11,9,0,0,6,0,10,5,2] [] Required := by
  refine priced 9999 [(19,p 0x1f3d8b3ec96940b49c5a4c4d134618830c2),(293,p 0x1f3d8b3ec96940b49c524c45134618830c2),(370,p 0x1f3d8b32b96940a49c4a4c44f2c518828c2),(234,p 0x1f3d8b32b96940949c4a4c44d24418820c2),(507,p 0xc630ba64a502c91c318818c2)] ?_
  decide +kernel

theorem step15261 : Forces 16 158 13 [1,3,0,0,0,8,0,9,11,0,6,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62922d482e51cc4cf34618830c2),(4,p 0x1f3d8b3662922d482a49cc44f34518828c2),(4,p 0x1f318b2e5a9229482641cc3cb24418820c2),(2,p 0x18c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step15262 : Forces 16 158 13 [1,3,12,0,0,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step19041 : Forces 16 158 14 [1,3,0,12,0,8,0,9,11,0,6,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19042 : Forces 16 158 14 [1,3,13,12,0,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step19043 : Forces 16 158 14 [1,3,0,12,13,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine priced 10003 [(388,p 0x7cf62cf98a48b520b94730939439c834618830c2),(232,p 0x7cf62cd98a48b520a92730939439c834618830c2),(233,p 0x7cf62cc98a48b520a92730839439c834518828c2),(77,p 0x631854a52439ce1c318818c2)] ?_
  decide +kernel

theorem step19044 : Forces 16 158 14 [1,3,0,12,0,8,13,9,11,0,6,0,10,5,2] [] Required := by
  refine priced 9996 [(72,p 0x7cf62cf9aa48b5205a8e2d4626414834618830c2),(145,p 0x7cf62cd98a48b5205a8e294626394834618830c2),(290,p 0x3e7b1664b5245a9029472239482c518828c2),(797,p 0x1f358b2e5a922d481e314824418820c2)] ?_
  decide +kernel

theorem step19045 : Forces 16 158 14 [1,3,0,12,0,8,0,9,11,13,6,0,10,5,2] [] Required := by
  refine priced 10005 [(230,p 0x7cf62c7b14358918c4172ce626414834618830c2),(345,p 0x3e7b163d8a18c49728e626394834618830c2),(345,p 0xf9ac59320e61a314824418820c2),(344,p 0x739c294a1c318818c2)] ?_
  decide +kernel

theorem step19046 : Forces 16 158 14 [1,3,0,12,0,8,0,9,11,0,6,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15263 : Forces 16 158 13 [1,3,0,12,0,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step19041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19042⟩, True.intro⟩, step19043⟩, True.intro⟩, step19044⟩, True.intro⟩, True.intro⟩, step19045⟩, True.intro⟩, step19046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15264 : Forces 16 158 13 [1,3,0,0,12,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step15265 : Forces 16 158 13 [1,3,0,0,0,8,12,9,11,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step15266 : Forces 16 158 13 [1,3,0,0,0,8,0,9,11,12,6,0,10,5,2] [] Required := by
  refine priced 10004 [(333,p 0xf9ec58f6286b1231882e59cc4cf34618830c2),(334,p 0x7cf62c7b1431892e51cc4cf34618830c2),(166,p 0x318c2239cc2c91c318818c2),(500,p 0xc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step15267 : Forces 16 158 13 [1,3,0,0,0,8,0,9,11,0,6,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62922d482e51cc4cf34618830c2),(4,p 0x3662922d482a49cc44f34518828c2),(4,p 0x2e5a9229482641cc3cb24418820c2),(2,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step9503 : Forces 16 158 12 [1,3,0,0,0,8,0,9,11,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step15261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15262⟩, step15263⟩, step15264⟩, True.intro⟩, step15265⟩, True.intro⟩, True.intro⟩, step15266⟩, True.intro⟩, step15267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9504 : Forces 16 158 12 [1,3,0,0,0,8,0,9,0,11,6,0,10,5,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step9505 : Forces 16 158 12 [1,3,0,0,0,8,0,9,0,0,6,11,10,5,2] [] Required := by
  refine collision 10 12 12 15 17 ?_
  decide +kernel

theorem step4397 : Forces 16 158 11 [1,3,0,0,0,8,0,9,0,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step9498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9499⟩, step9500⟩, step9501⟩, True.intro⟩, step9502⟩, True.intro⟩, step9503⟩, step9504⟩, True.intro⟩, step9505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1684 : Forces 16 158 10 [1,3,0,0,0,8,0,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step4389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4390⟩, step4391⟩, step4392⟩, True.intro⟩, step4393⟩, True.intro⟩, step4394⟩, step4395⟩, True.intro⟩, step4396⟩, step4397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4398 : Forces 16 158 11 [1,3,0,0,0,8,0,0,9,0,6,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524bae51cc4cf34618830c2),(4,p 0xfbe7b166cc524baa49cc44f34518828c2),(4,p 0xfbe63165cb524aa641cc3cb24418820c2),(2,p 0x3e6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step9506 : Forces 16 158 12 [1,3,10,0,0,8,0,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e62678c41862083102),(4,p 0x7df3d8b3662925d524e62278c41852082902),(4,p 0x7df318b2e5a9255320e61e58841842082102),(2,p 0x1f318c14a5111ce7162108)] ?_
  decide +kernel

theorem step9507 : Forces 16 158 12 [1,3,10,11,0,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(789,p 0x3ef9ec59b31492ea9273111ca40c51852882942),(264,p 0x7db318b2e5a924d320e61a3148),(263,p 0x1f64c62cb96a4933c7398294a),(263,p 0x35ad2239ce)] ?_
  decide +kernel

theorem step9508 : Forces 16 158 12 [1,3,10,0,11,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9998 [(472,p 0x3ef9ec59f31492eb94730939478c41862083102),(158,p 0x3ef9ec59d31492ea92730939478c41862083102),(157,p 0x3ef9ec59931492e992730839468c41852082902),(158,p 0x7d9318b16a5113c73982108),(79,p 0x7cc630529444739c2108),(472,p 0x35ad2239ce)] ?_
  decide +kernel

theorem step15268 : Forces 16 158 13 [1,3,10,0,0,8,11,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step15269 : Forces 16 158 13 [1,3,10,12,0,8,11,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x1f7cf62cd98a49729071283111ca40c51862883142),(371,p 0x1f7cf62cd98a497290712830f1ca40c51852882942),(370,p 0x3ed98c5972d49264a0e21061a2948),(370,p 0x7d9318b2e52924c841c294a)] ?_
  decide +kernel

theorem step15270 : Forces 16 158 13 [1,3,10,0,12,8,11,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1f7cf62cd98a497290712830941478c41862082902),(1,p 0x1f64c62cb94a4894202108)] ?_
  decide +kernel

theorem step15271 : Forces 16 158 13 [1,3,10,0,0,8,11,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(392,p 0x1f7cf62cd98a48b5205a8e29462678c41862083102),(392,p 0xfbe7b1664c5245a9029472268a41852082902),(196,p 0x3ed98c59729491a48841842082102),(589,p 0xfb263162d4a162108)] ?_
  decide +kernel

theorem step15272 : Forces 16 158 13 [1,3,10,0,0,8,11,0,9,12,6,0,0,5,2] [] Required := by
  refine priced 10004 [(172,p 0x1f7cf62c7b143589325a0e2d062678c41862083102),(345,p 0x1f7cf62c7b1431892e5a0e29062678c41862083102),(173,p 0x1f7cf62c7b1431892e5a0e29062278c41862083102),(172,p 0x3ec98c59321071648841842082102),(345,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step15273 : Forces 16 158 13 [1,3,10,0,0,8,11,0,9,0,6,12,0,5,2] [] Required := by
  refine priced 10002 [(123,p 0x1f3dac1ed59f3149325a0e29062678c41862083102),(677,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(62,p 0x1f3dac1ed59931492e4a0e25062258841842082102),(61,p 0x1f3dac1ed59931492e4a0e25061e58841842082102),(62,p 0x1f3dac1ed5992d492a4a0e25061e58841842082102),(30,p 0xf6b452942108162108)] ?_
  decide +kernel

theorem step15274 : Forces 16 158 13 [1,3,10,0,0,8,11,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step9509 : Forces 16 158 12 [1,3,10,0,0,8,11,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step15268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15269⟩, step15270⟩, True.intro⟩, True.intro⟩, step15271⟩, True.intro⟩, step15272⟩, True.intro⟩, step15273⟩, step15274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9510 : Forces 16 158 12 [1,3,10,0,0,8,0,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3ef9ec599314916a41524e62268c41852082902),(278,p 0x1f64c62cb94a4911ce61a48841842082102),(556,p 0x1f64c62cb94a4911ce61a2108)] ?_
  decide +kernel

theorem step9511 : Forces 16 158 12 [1,3,10,0,0,8,0,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 10006 [(125,p 0x3ef9ec58f62873126572ce62678c41862083102),(438,p 0x3ef9ec58f62863125d728e62678c41862083102),(125,p 0x3ef9ec58f62863125d728e62278c41862083102),(187,p 0xfb263164d11ce61648841842082102),(312,p 0xf98c6111ce7162108)] ?_
  decide +kernel

theorem step9512 : Forces 16 158 12 [1,3,10,0,0,8,0,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 9996 [(90,p 0x3e7b583dab3e6a9265728e62678c41862083102),(634,p 0x3e7b583dab3662925d524e62278c41852082902),(45,p 0x3e7b583dab3662925d324e62268a41842082102),(181,p 0x3e7b583dab3262925d324e62268a41842082102),(45,p 0x3e7b583dab3262925d324e61e58841842082102)] ?_
  decide +kernel

theorem step9513 : Forces 16 158 12 [1,3,10,0,0,8,0,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5111ce7162108)] ?_
  decide +kernel

theorem step4399 : Forces 16 158 11 [1,3,10,0,0,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step9506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9507⟩, step9508⟩, True.intro⟩, step9509⟩, step9510⟩, True.intro⟩, step9511⟩, True.intro⟩, step9512⟩, step9513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9514 : Forces 16 158 12 [1,3,0,10,0,8,0,0,9,0,6,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925d728e626394834618830c2),(4,p 0x7df3d8b3662925d524e622394834518828c2),(4,p 0x7df318b2e5a9255320e61e294824418820c2),(2,p 0x7cc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step9515 : Forces 16 158 12 [1,3,11,10,0,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(789,p 0x3ef9ec59b31492ea9273111ca40c51852882942),(264,p 0x7db318b2e5a924d320e61a3148),(263,p 0x1f64c62cb96a4933c7398294a),(263,p 0x35ad2239ce)] ?_
  decide +kernel

theorem step9516 : Forces 16 158 12 [1,3,0,10,11,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(329,p 0x3ef9ec59f31492eb94730939439c834618830c2),(83,p 0x3ef9ec59b31492ea92730839439c834618830c2),(411,p 0x3ef9ec59b31492ea92730839439c834518828c2),(82,p 0x3ed98c5972d492a992730839439c834518828c2),(42,p 0x3e6318294a2239ce1c318818c2)] ?_
  decide +kernel

theorem step15275 : Forces 16 158 13 [1,3,0,10,0,8,11,0,9,0,6,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e290626394834618830c2),(4,p 0x3ef9ec59b31492e520e250622394834518828c2),(4,p 0x3ef98c5972d492a4a0e21061e294824418820c2),(2,p 0x1f318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15276 : Forces 16 158 13 [1,3,12,10,0,8,11,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x1f7cf62cd98a49729071283111ca40c51862883142),(371,p 0x1f7cf62cd98a497290712830f1ca40c51852882942),(370,p 0x3ed98c5972d49264a0e21061a2948),(370,p 0x7d9318b2e52924c841c294a)] ?_
  decide +kernel

theorem step15277 : Forces 16 158 13 [1,3,0,10,12,8,11,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(272,p 0xfbe7b167cc524b96838a4184a0a34618830c2),(125,p 0xfbe7b166cc524b968389418420a34518828c2),(239,p 0xfbe7b166cc524b948389418420a34518828c2),(14,p 0xfbe7b1664c524b948389418420a34518828c2),(110,p 0xfbe7b1664b524b948389418420a2c518828c2),(15,p 0x7df3d8b325a925c941c4a0c2c418820c2),(90,p 0x7df398b2e5a924c941c4a0c24418820c2),(49,p 0x7d9318b2e5a924c841c420c24418820c2),(11,p 0x3ec98c5972d4926420e24418820c2),(136,p 0x3ec98c5972d4926420e24318818c2),(37,p 0xfb263162d4a22420e24318818c2),(12,p 0x3ec98c58b528421024318818c2),(73,p 0xf98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step15278 : Forces 16 158 13 [1,3,0,10,0,8,11,12,9,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(231,p 0x1f7cf62cf9aa48c5205a8e2d462641483c618830c2),(448,p 0xfbe7b1664b5245a9029472239482c518828c2),(170,p 0x7df3d8b325a922d481e314824418820c2),(324,p 0x3ed98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step15279 : Forces 16 158 13 [1,3,0,10,0,8,11,0,9,12,6,0,0,5,2] [] Required := by
  refine priced 10003 [(476,p 0x1f7cf62c7b143d89325a0e2d062641483c718838c2),(87,p 0x1f7cf62c7b143589325a0e2d0622394834618830c2),(303,p 0xfb263164c841c294a24418820c2)] ?_
  decide +kernel

theorem step15280 : Forces 16 158 13 [1,3,0,10,0,8,11,0,9,0,6,12,0,5,2] [] Required := by
  refine priced 10004 [(58,p 0x1f3dac1ed59f3d49325a0e2d0622394834618830c2),(809,p 0x1f3dac1ed59b31492e520e250622394834518828c2),(116,p 0x1f3dac1ed59931492a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step15281 : Forces 16 158 13 [1,3,0,10,0,8,11,0,9,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step9517 : Forces 16 158 12 [1,3,0,10,0,8,11,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step15275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15276⟩, True.intro⟩, step15277⟩, True.intro⟩, True.intro⟩, step15278⟩, True.intro⟩, step15279⟩, True.intro⟩, step15280⟩, step15281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9518 : Forces 16 158 12 [1,3,0,10,0,8,0,11,9,0,6,0,0,5,2] [] Required := by
  refine priced 10003 [(21,p 0x3ef9ec59f354918a4172ce626414834618830c2),(533,p 0x3ef9ec59b314916a41728e622394834618830c2),(391,p 0x3ef9ec5992d4916a41324e61e31482c418820c2),(102,p 0x3ed98c5972d4914a41320e61a314824418820c2),(41,p 0xd6b439ce)] ?_
  decide +kernel

theorem step9519 : Forces 16 158 12 [1,3,0,10,0,8,0,0,9,11,6,0,0,5,2] [] Required := by
  refine priced 10002 [(98,p 0x3ef9ec58f62873126572ce626394834618830c2),(20,p 0x3ef9ec58f6286b125d728e626394834618830c2),(470,p 0x3ef9ec58f62863125d728e626394834618830c2),(98,p 0x3ef9ec58f62863125d728e622394834618830c2),(20,p 0x3ef9ec58f62863125d728e61e394834618830c2),(255,p 0x3ec98c593447398294a24418820c2)] ?_
  decide +kernel

theorem step9520 : Forces 16 158 12 [1,3,0,10,0,8,0,0,9,0,6,11,0,5,2] [] Required := by
  refine priced 10006 [(61,p 0x3e7b583dab3e7a9265728e622394834618830c2),(757,p 0x3e7b583dab3662925d524e622394834518828c2),(61,p 0x3e7b583dab3662925d524e61e394834518828c2),(91,p 0x3e7b583dab36629255320e61a294824418820c2)] ?_
  decide +kernel

theorem step15282 : Forces 16 158 13 [1,3,0,10,0,8,0,0,9,0,6,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925d728e626394834618830c2),(4,p 0x1f3d8b3662925d524e622394834518828c2),(4,p 0x1f318b2e5a9255320e61e294824418820c2),(2,p 0xc630529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step15283 : Forces 16 158 13 [1,3,12,10,0,8,0,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step15284 : Forces 16 158 13 [1,3,0,10,12,8,0,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 68 [(3,p 0xf9ec59f31492eb94730939439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834618830c2),(1,p 0xf9ec59b31492ea92730839439c834518828c2),(1,p 0xf9cc5972d492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step19047 : Forces 16 158 14 [1,3,0,10,0,8,12,0,9,0,6,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step19048 : Forces 16 158 14 [1,3,13,10,0,8,12,0,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step19049 : Forces 16 158 14 [1,3,0,10,13,8,12,0,9,0,6,0,11,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9ea4992d0716830a4144a083c718838c2),(357,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(137,p 0x3e7b166cc524b9483894184a0a34518828c2),(164,p 0x3e7b166cc524b948389418420a34518828c2),(137,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step21105 : Forces 16 158 15 [1,3,0,10,0,8,12,13,9,0,6,0,11,5,2] [14] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a48b5205a8e294626394834618830c2),(4,p 0x3e7b166cc5245a90294722394834518828c2),(4,p 0x1f318b2e5a9229481e294824418820c2),(2,p 0x18c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step21106 : Forces 16 158 15 [1,3,14,10,0,8,12,13,9,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 12 15 18 ?_
  decide +kernel

theorem step21107 : Forces 16 158 15 [1,3,0,10,14,8,12,13,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step21108 : Forces 16 158 15 [1,3,0,10,0,8,12,13,9,14,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step21109 : Forces 16 158 15 [1,3,0,10,0,8,12,13,9,0,6,14,11,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step19050 : Forces 16 158 14 [1,3,0,10,0,8,12,13,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step21105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21106⟩, True.intro⟩, step21107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21108⟩, True.intro⟩, step21109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19051 : Forces 16 158 14 [1,3,0,10,0,8,12,0,9,13,6,0,11,5,2] [] Required := by
  refine priced 10001 [(250,p 0x7cf62c7b143d89325a0e2d062641483c718838c2),(250,p 0x7cf62c7b143d89325a0e2d062641483c618830c2),(167,p 0x1b318b2a4a0e21061a294824418820c2),(333,p 0xd98c59321071a294824418820c2)] ?_
  decide +kernel

theorem step19052 : Forces 16 158 14 [1,3,0,10,0,8,12,0,9,0,6,13,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step15285 : Forces 16 158 13 [1,3,0,10,0,8,12,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step19047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19048⟩, True.intro⟩, step19049⟩, True.intro⟩, True.intro⟩, step19050⟩, True.intro⟩, step19051⟩, True.intro⟩, step19052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19053 : Forces 16 158 14 [1,3,0,10,0,8,0,12,9,0,6,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f314916a41728e626394834618830c2),(4,p 0xf9ec59b314916a41524e622394834518828c2),(4,p 0xf98c5972d4914a41320e61e294824418820c2),(2,p 0x318c14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step19054 : Forces 16 158 14 [1,3,13,10,0,8,0,12,9,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step19055 : Forces 16 158 14 [1,3,0,10,13,8,0,12,9,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19056 : Forces 16 158 14 [1,3,0,10,0,8,13,12,9,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step19057 : Forces 16 158 14 [1,3,0,10,0,8,0,12,9,13,6,0,11,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3e7b163d8a18c49728e622394834618830c2),(111,p 0xf9ac59320e61a314824418820c2),(222,p 0xd98c59320e61a314824418820c2)] ?_
  decide +kernel

theorem step19058 : Forces 16 158 14 [1,3,0,10,0,8,0,12,9,0,6,13,11,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f314916a41728e626394834618830c2),(4,p 0x1b314916a41524e622394834518828c2),(4,p 0x172d4914a41320e61e294824418820c2),(2,p 0x14a50739c294a1c318818c2)] ?_
  decide +kernel

theorem step15286 : Forces 16 158 13 [1,3,0,10,0,8,0,12,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step19053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19054⟩, True.intro⟩, step19055⟩, True.intro⟩, step19056⟩, True.intro⟩, True.intro⟩, step19057⟩, True.intro⟩, step19058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15287 : Forces 16 158 13 [1,3,0,10,0,8,0,0,9,12,6,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step15288 : Forces 16 158 13 [1,3,0,10,0,8,0,0,9,0,6,12,11,5,2] [] Required := by
  refine collision 10 12 12 15 18 ?_
  decide +kernel

theorem step9521 : Forces 16 158 12 [1,3,0,10,0,8,0,0,9,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step15282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15283⟩, True.intro⟩, step15284⟩, True.intro⟩, step15285⟩, step15286⟩, True.intro⟩, step15287⟩, True.intro⟩, step15288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4400 : Forces 16 158 11 [1,3,0,10,0,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step9514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9515⟩, True.intro⟩, step9516⟩, True.intro⟩, step9517⟩, step9518⟩, True.intro⟩, step9519⟩, True.intro⟩, step9520⟩, step9521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4401 : Forces 16 158 11 [1,3,0,0,10,8,0,0,9,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(542,p 0x7df3d8b3e62925d728e612728f34618830c2),(148,p 0x7df3d8b3662925d524e612728f34618830c2),(98,p 0x7df3d8b325a9255324e610728d2c418820c2),(99,p 0xfb26316294a2688e73091c318818c2),(246,p 0xf98c60a52888e73891c318818c2)] ?_
  decide +kernel

end Pure16L158
