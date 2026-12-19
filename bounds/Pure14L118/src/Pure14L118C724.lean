import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4455 : Forces 14 118 8 [1,0,0,0,0,0,0,5,0,3,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0aa689e6962882),(2,p 0x366ad454a4a09a279a4922082),(2,p 0x6ad64c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19483 : Forces 14 118 10 [1,7,0,0,0,0,0,5,0,3,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step36871 : Forces 14 118 11 [1,7,9,0,0,0,0,5,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step36872 : Forces 14 118 11 [1,7,9,10,0,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946)] ?_
  decide +kernel

theorem step69931 : Forces 14 118 12 [1,7,9,0,10,0,0,5,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step69932 : Forces 14 118 12 [1,7,9,11,10,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step116366 : Forces 14 118 13 [1,7,9,0,10,11,0,5,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116367 : Forces 14 118 13 [1,7,9,12,10,11,0,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step116368 : Forces 14 118 13 [1,7,9,0,10,11,12,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step116369 : Forces 14 118 13 [1,7,9,0,10,11,0,5,12,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step116370 : Forces 14 118 13 [1,7,9,0,10,11,0,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69933 : Forces 14 118 12 [1,7,9,0,10,11,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116367⟩, True.intro⟩, True.intro⟩, step116368⟩, True.intro⟩, step116369⟩, True.intro⟩, step116370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69934 : Forces 14 118 12 [1,7,9,0,10,0,11,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step69935 : Forces 14 118 12 [1,7,9,0,10,0,0,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step69936 : Forces 14 118 12 [1,7,9,0,10,0,0,5,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36873 : Forces 14 118 11 [1,7,9,0,10,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69932⟩, True.intro⟩, step69933⟩, step69934⟩, True.intro⟩, step69935⟩, True.intro⟩, step69936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69937 : Forces 14 118 12 [1,7,9,0,0,10,0,5,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69938 : Forces 14 118 12 [1,7,9,11,0,10,0,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step116371 : Forces 14 118 13 [1,7,9,0,11,10,0,5,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116372 : Forces 14 118 13 [1,7,9,12,11,10,0,5,0,3,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step116373 : Forces 14 118 13 [1,7,9,0,11,10,12,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step116374 : Forces 14 118 13 [1,7,9,0,11,10,0,5,12,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step116375 : Forces 14 118 13 [1,7,9,0,11,10,0,5,0,3,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69939 : Forces 14 118 12 [1,7,9,0,11,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116372⟩, True.intro⟩, True.intro⟩, step116373⟩, True.intro⟩, step116374⟩, True.intro⟩, step116375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69940 : Forces 14 118 12 [1,7,9,0,0,10,11,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step69941 : Forces 14 118 12 [1,7,9,0,0,10,0,5,11,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step69942 : Forces 14 118 12 [1,7,9,0,0,10,0,5,0,3,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36874 : Forces 14 118 11 [1,7,9,0,0,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69938⟩, step69939⟩, True.intro⟩, step69940⟩, True.intro⟩, step69941⟩, True.intro⟩, step69942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36875 : Forces 14 118 11 [1,7,9,0,0,0,10,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step36876 : Forces 14 118 11 [1,7,9,0,0,0,0,5,10,3,0,4,2] [] Required := by
  refine priced 10000 [(182,p 0x6cd5a86ad235682eaa278c41852082902),(545,p 0x6cd5a86ad22d682a9a278c41852082902),(182,p 0x6cd5a86ad22d682a9a268a41852082902),(364,p 0x2d6b226962108)] ?_
  decide +kernel

theorem step36877 : Forces 14 118 11 [1,7,9,0,0,0,0,5,0,3,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19484 : Forces 14 118 10 [1,7,9,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36872⟩, step36873⟩, step36874⟩, step36875⟩, True.intro⟩, step36876⟩, True.intro⟩, step36877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19485 : Forces 14 118 10 [1,7,0,9,0,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 10001 [(32,p 0xd9ab51b35282aaa2414834618830c2),(63,p 0xd9ab51b35282aaa2414834518828c2),(286,p 0xd9ab51b31282aaa2414834518828c2),(32,p 0xd9ab51b31282a9a2414834518828c2),(63,p 0xd9ab51b31282a99e31482c518828c2),(667,p 0xd9ab51529282689e31482c418820c2),(95,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step36878 : Forces 14 118 11 [1,7,0,0,9,0,0,5,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step69943 : Forces 14 118 12 [1,7,10,0,9,0,0,5,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step69944 : Forces 14 118 12 [1,7,10,11,9,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step116376 : Forces 14 118 13 [1,7,10,0,9,11,0,5,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116377 : Forces 14 118 13 [1,7,10,12,9,11,0,5,0,3,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step116378 : Forces 14 118 13 [1,7,10,0,9,11,12,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step116379 : Forces 14 118 13 [1,7,10,0,9,11,0,5,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 10 20 ?_
  decide +kernel

theorem step116380 : Forces 14 118 13 [1,7,10,0,9,11,0,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69945 : Forces 14 118 12 [1,7,10,0,9,11,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116377⟩, True.intro⟩, True.intro⟩, step116378⟩, True.intro⟩, step116379⟩, True.intro⟩, step116380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69946 : Forces 14 118 12 [1,7,10,0,9,0,11,5,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e44831468a41842082102)] ?_
  decide +kernel

theorem step69947 : Forces 14 118 12 [1,7,10,0,9,0,0,5,11,3,0,4,2] [] Required := by
  refine priced 10000 [(233,p 0x366ad435691ab41754a31478c41852082902),(465,p 0x366ad4356916b4154c831478c41852082902),(232,p 0x366ad4356916b4154c831468c41852082902)] ?_
  decide +kernel

theorem step69948 : Forces 14 118 12 [1,7,10,0,9,0,0,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36879 : Forces 14 118 11 [1,7,10,0,9,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69944⟩, True.intro⟩, step69945⟩, step69946⟩, True.intro⟩, step69947⟩, True.intro⟩, step69948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36880 : Forces 14 118 11 [1,7,0,10,9,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 9999 [(79,p 0x6cd5a8d9a9415548314418834518828c2),(80,p 0x6cd5a8d989415548314418834518828c2),(79,p 0x6cd5a8d9894154c8314418834518828c2),(238,p 0x6cd5a8d9694154c8314398834518828c2),(80,p 0x6cd5a8d969415448314398834518828c2),(317,p 0x6cd5a8b94941544831431882c418820c2),(317,p 0x6cd5a8a94941144731431882c418820c2)] ?_
  decide +kernel

theorem step69949 : Forces 14 118 12 [1,7,0,0,9,10,0,5,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step69950 : Forces 14 118 12 [1,7,11,0,9,10,0,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step69951 : Forces 14 118 12 [1,7,0,11,9,10,0,5,0,3,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step69952 : Forces 14 118 12 [1,7,0,0,9,10,11,5,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814938d2c418820c2)] ?_
  decide +kernel

theorem step69953 : Forces 14 118 12 [1,7,0,0,9,10,0,5,11,3,0,4,2] [] Required := by
  refine collision 4 6 7 10 19 ?_
  decide +kernel

theorem step69954 : Forces 14 118 12 [1,7,0,0,9,10,0,5,0,3,11,4,2] [] Required := by
  refine priced 80 [(4,p 0xd96941524e610728f34518828c2),(1,p 0xd96941520e610728d34518828c2),(2,p 0xb94941120e610728d2c418820c2),(4,p 0xa94941120e60e728b24318818c2)] ?_
  decide +kernel

theorem step36881 : Forces 14 118 11 [1,7,0,0,9,10,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69950⟩, step69951⟩, True.intro⟩, True.intro⟩, step69952⟩, True.intro⟩, step69953⟩, True.intro⟩, step69954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36882 : Forces 14 118 11 [1,7,0,0,9,0,10,5,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step36883 : Forces 14 118 11 [1,7,0,0,9,0,0,5,10,3,0,4,2] [] Required := by
  refine priced 9999 [(227,p 0x6cd5a86ad235682ea94628f34518828c2),(682,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step36884 : Forces 14 118 11 [1,7,0,0,9,0,0,5,0,3,10,4,2] [] Required := by
  refine priced 10001 [(513,p 0x1b35282a990629134518828c2),(256,p 0x15292826890628d2c418820c2),(513,p 0x1325282278c628b1c318818c2),(513,p 0x1325282268c628b1c318818c2)] ?_
  decide +kernel

theorem step19486 : Forces 14 118 10 [1,7,0,0,9,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36879⟩, step36880⟩, True.intro⟩, step36881⟩, step36882⟩, True.intro⟩, step36883⟩, True.intro⟩, step36884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36885 : Forces 14 118 11 [1,7,0,0,0,9,0,5,0,3,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step69955 : Forces 14 118 12 [1,7,10,0,0,9,0,5,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step69956 : Forces 14 118 12 [1,7,10,11,0,9,0,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(238,p 0x366ad46cd4a0a9273111ca40c51862883142),(952,p 0xd9ab51529282a41cc3c62902946),(239,p 0xd9ab51529282241cc3462902946)] ?_
  decide +kernel

theorem step116381 : Forces 14 118 13 [1,7,10,0,11,9,0,5,0,3,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step116382 : Forces 14 118 13 [1,7,10,12,11,9,0,5,0,3,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad46cd4a0a94730839441c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step116383 : Forces 14 118 13 [1,7,10,0,11,9,12,5,0,3,0,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step116384 : Forces 14 118 13 [1,7,10,0,11,9,0,5,12,3,0,4,2] [] Required := by
  refine collision 4 6 7 10 20 ?_
  decide +kernel

theorem step116385 : Forces 14 118 13 [1,7,10,0,11,9,0,5,0,3,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69957 : Forces 14 118 12 [1,7,10,0,11,9,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step116381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116382⟩, True.intro⟩, True.intro⟩, step116383⟩, True.intro⟩, step116384⟩, True.intro⟩, step116385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69958 : Forces 14 118 12 [1,7,10,0,0,9,11,5,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272268a41842082102)] ?_
  decide +kernel

theorem step69959 : Forces 14 118 12 [1,7,10,0,0,9,0,5,11,3,0,4,2] [] Required := by
  refine priced 10001 [(333,p 0x366ad4356916b41528e62278c41852082902),(334,p 0x366ad4356916b41524e62278c41852082902),(333,p 0x366ad4356916b41524e62268c41842082102)] ?_
  decide +kernel

theorem step69960 : Forces 14 118 12 [1,7,10,0,0,9,0,5,0,3,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36886 : Forces 14 118 11 [1,7,10,0,0,9,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69956⟩, step69957⟩, True.intro⟩, step69958⟩, True.intro⟩, step69959⟩, True.intro⟩, step69960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36887 : Forces 14 118 11 [1,7,0,10,0,9,0,5,0,3,0,4,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step69961 : Forces 14 118 12 [1,7,0,0,10,9,0,5,0,3,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step69962 : Forces 14 118 12 [1,7,11,0,10,9,0,5,0,3,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step69963 : Forces 14 118 12 [1,7,0,11,10,9,0,5,0,3,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step69964 : Forces 14 118 12 [1,7,0,0,10,9,11,5,0,3,0,4,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814938d2c418820c2)] ?_
  decide +kernel

theorem step69965 : Forces 14 118 12 [1,7,0,0,10,9,0,5,11,3,0,4,2] [] Required := by
  refine collision 4 6 7 10 19 ?_
  decide +kernel

theorem step69966 : Forces 14 118 12 [1,7,0,0,10,9,0,5,0,3,11,4,2] [] Required := by
  refine priced 80 [(4,p 0xd96941524e610728f34518828c2),(1,p 0xd96941520e610728d34518828c2),(2,p 0xb94941120e610728d2c418820c2),(4,p 0xa94941120e60e728b24318818c2)] ?_
  decide +kernel

theorem step36888 : Forces 14 118 11 [1,7,0,0,10,9,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step69961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69962⟩, step69963⟩, True.intro⟩, True.intro⟩, step69964⟩, True.intro⟩, step69965⟩, True.intro⟩, step69966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36889 : Forces 14 118 11 [1,7,0,0,0,9,10,5,0,3,0,4,2] [] Required := by
  refine priced 10001 [(323,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(645,p 0x366ad454a4a0524e44d2c418820c2),(322,p 0x366ad454a4a0524e3cd24418820c2),(323,p 0x366ad454a4a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step36890 : Forces 14 118 11 [1,7,0,0,0,9,0,5,10,3,0,4,2] [] Required := by
  refine priced 10001 [(88,p 0x6cd5a86ad235682a51cc4cf34618830c2),(87,p 0x6cd5a86ad231682a51cc4cf34618830c2),(88,p 0x6cd5a86ad231682a51cc4cf34518828c2),(483,p 0x6cd5a86ad22d682a51cc44f34518828c2),(87,p 0x6cd5a86ad22d682a51cc44d2c518828c2),(132,p 0x6cd5a86ad22d682641cc34b24418820c2)] ?_
  decide +kernel

theorem step36891 : Forces 14 118 11 [1,7,0,0,0,9,0,5,0,3,10,4,2] [] Required := by
  refine priced 9999 [(172,p 0x1b29282241cc3cd2c418820c2),(1035,p 0x1729282241cc3cd24318818c2),(172,p 0x1729282241cc34d24318818c2),(345,p 0x1525282239cc34d24318818c2),(517,p 0x1325282239cc3491c318818c2),(345,p 0x1325281e39cc3491c318818c2)] ?_
  decide +kernel

theorem step19487 : Forces 14 118 10 [1,7,0,0,0,9,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step36885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36886⟩, step36887⟩, step36888⟩, True.intro⟩, step36889⟩, True.intro⟩, step36890⟩, True.intro⟩, step36891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19488 : Forces 14 118 10 [1,7,0,0,0,0,9,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(204,p 0xd9ab51b35281693954d134518828c2),(612,p 0xd9ab515292814939144d2c418820c2),(613,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step19489 : Forces 14 118 10 [1,7,0,0,0,0,0,5,9,3,0,4,2] [] Required := by
  refine priced 9999 [(131,p 0xd9ab50d5a46ad05d54cf34518828c2),(196,p 0xd9ab50d5a462d055544f34518828c2),(392,p 0xd9ab50d5a45ad055344f34518828c2),(196,p 0xd9ab50d5a45ad055344d2c518828c2),(65,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step19490 : Forces 14 118 10 [1,7,0,0,0,0,0,5,0,3,9,4,2] [] Required := by
  refine priced 7 [(1,p 0x2e5a504d144d2c418820c2)] ?_
  decide +kernel

theorem step10339 : Forces 14 118 9 [1,7,0,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step19483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19484⟩, step19485⟩, step19486⟩, step19487⟩, step19488⟩, True.intro⟩, step19489⟩, True.intro⟩, step19490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4456 : Forces 14 118 8 [1,7,0,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step10339
  decide +kernel

theorem step4457 : Forces 14 118 8 [1,0,7,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0x1b356a365a5055544d1883162882),(294,p 0x1b356a2e525055144d1483122082),(294,p 0x1b356a2a52504d13cb1483122082),(295,p 0x1b356a2a52504513cb1483122082),(588,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step4458 : Forces 14 118 8 [1,0,0,7,0,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a365a505534472906962882),(1,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step4459 : Forces 14 118 8 [1,0,0,0,7,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1b356a366a5055520c51e6962882),(1,p 0x1b356a2e525055120c51a5922082),(1,p 0x1b356a2a525045120c51a5922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step4460 : Forces 14 118 8 [1,0,0,0,0,7,0,5,0,3,0,4,2] [] Required := by
  refine priced 10004 [(388,p 0x1b356a366a5054a3989a269a3082),(38,p 0x1b356a2a52504c839889a4922082),(543,p 0x1b356a2a52504c839879a4922082),(39,p 0x1b356a2a52504c839879a48e1882),(116,p 0x1b356a2a525044839879a48e1882),(155,p 0x1b356a2a525044839869648e1882),(620,p 0x38a1082)] ?_
  decide +kernel

theorem step4461 : Forces 14 118 8 [1,0,0,0,0,0,7,5,0,3,0,4,2] [] Required := by
  refine priced 10000 [(46,p 0x1b356a366a5035272aaa289a3082),(139,p 0x1b356a366a5035272a9a27962882),(602,p 0x1b356a2a525029272289a5922082),(602,p 0x1b356a2a52502527227964922082),(602,p 0xa1082)] ?_
  decide +kernel

theorem step4462 : Forces 14 118 8 [1,0,0,0,0,0,0,5,7,3,0,4,2] [] Required := by
  refine priced 10002 [(31,p 0x1b356a1ab48b5a0aaa89e6962882),(550,p 0x1b356a1ab48b5a0aa689e6962882),(31,p 0xd9ab50d5a4aa689a5922082),(137,p 0xd9ab50c5a49a279a5922082),(31,p 0xd9ab50c5a49a279a4922082),(321,p 0x6cd5a89a279a4922082),(107,p 0x6cd5a88a279648e1882),(31,p 0xf3c529438e1882),(351,p 0xf34529438a1082),(31,p 0x631838a1082),(459,p 0xa1082)] ?_
  decide +kernel

theorem step4463 : Forces 14 118 8 [1,0,0,0,0,0,0,5,0,3,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cb4a0aa689e6962882),(2,p 0x54a4a09a279a4922082),(2,p 0x4c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2019 : Forces 14 118 7 [1,0,0,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step4455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4456⟩, step4457⟩, step4458⟩, step4459⟩, step4460⟩, step4461⟩, True.intro⟩, step4462⟩, True.intro⟩, step4463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1129 : Forces 14 118 6 [1,0,0,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine advance 11 13 ?_ step2019
  decide +kernel

theorem step1130 : Forces 14 118 6 [1,0,0,0,0,0,0,0,5,3,0,4,2] [] Required := by
  refine priced 10000 [(120,p 0x366ad435692eaaa89e6962882),(723,p 0x366ad435692eaa689e6962882),(121,p 0x366ad435692eaa67964922082),(120,p 0x356b2689e69238e1882),(61,p 0x3c731838a1082),(843,p 0xa1082)] ?_
  decide +kernel

theorem step1131 : Forces 14 118 6 [1,0,0,0,0,0,0,0,0,3,5,4,2] [] Required := by
  refine priced 58 [(4,p 0xdaeaa689e6962882),(2,p 0xaaa9a279a4922082),(2,p 0x9a689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step413 : Forces 14 118 5 [1,0,0,0,0,0,0,0,0,0,3,0,2] [4] Required := by
  refine priced 58 [(4,p 0x1b358b36daeaa689e6962882),(2,p 0x1b358b36aaa9a279a4922082),(2,p 0x1b358b2a9a689e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step2020 : Forces 14 118 7 [1,4,0,0,0,0,0,0,0,0,3,0,2] [6] Required := by
  refine priced 58 [(4,p 0xd9ac59b6d755344f34518828c2),(2,p 0xd9ac59b5554d13cd24418820c2),(2,p 0xd9ac5954d344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2021 : Forces 14 118 7 [1,4,6,0,0,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(374,p 0x6cd62cdb6baa9a278c41852082902),(442,p 0x6cd62cdaeaa689e68a41852082902),(170,p 0x6cd62cbae9a689a58841842082102),(136,p 0x1b358b2eba689e6922106),(783,p 0x6cd62cba69a279a2108)] ?_
  decide +kernel

theorem step4464 : Forces 14 118 8 [1,4,0,6,0,0,0,0,0,0,3,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6baa9a2394834518828c2),(2,p 0x6cd62cdaaaa689e314824418820c2),(2,p 0x1b358b2a9a689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4465 : Forces 14 118 8 [1,4,7,6,0,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0x366b166db5d54d11ca40c51852882942),(62,p 0x366b166d75534511ca40a51852882942),(27,p 0x366b166d755344f18a40a51852882942),(418,p 0x6cd62cdaeaa689e3148),(27,p 0x6cd62cdae9a679e3148),(10,p 0x6cd62cca69a279a3148),(99,p 0x6cd62cba69a279a2948),(275,p 0x1b358b2a9a689e314a),(89,p 0x1b358b2a9a689a314a),(10,p 0x1b358b2a9a289a294a),(179,p 0x6cd62c9a279a294a)] ?_
  decide +kernel

theorem step4466 : Forces 14 118 8 [1,4,0,6,7,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10001 [(51,p 0x366b166db5d54c8314418834618830c2),(707,p 0x366b166db5d54c8314398834518828c2),(50,p 0x366b166d95d34c8314398834518828c2),(202,p 0x366b166d74d344831439882c518828c2),(152,p 0x1b358b268a2318c)] ?_
  decide +kernel

theorem step10340 : Forces 14 118 9 [1,4,0,6,0,7,0,0,0,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5d524e622394834518828c2),(2,p 0x366b166d555320e61e314824418820c2),(2,p 0xd9ac5954d3447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10341 : Forces 14 118 9 [1,4,8,6,0,7,0,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36daea9273111ca40c51852882942),(62,p 0x1b358b36baa99073111ca40a51852882942),(27,p 0x1b358b36baa990730f18a40a51852882942),(418,p 0x366b166d755320e61e3148),(27,p 0x366b166d74d31ce61e3148),(10,p 0x366b166534d11ce61a3148),(99,p 0x366b165d34d11ce61a2948),(275,p 0xd9ac5954d3447398314a),(89,p 0x366b165534c839c314a),(10,p 0x366b1655344839c294a),(179,p 0xd9ac59344739c294a)] ?_
  decide +kernel

theorem step10342 : Forces 14 118 9 [1,4,0,6,8,7,0,0,0,0,3,0,2] [] Required := by
  refine priced 10004 [(417,p 0x1b358b36daea92730839441c834618830c2),(83,p 0x1b358b36daea92730839439c834518828c2),(417,p 0x1b358b36cae992730839439c834518828c2),(750,p 0x366b16294a2239ce),(83,p 0xc6304210)] ?_
  decide +kernel

theorem step10343 : Forces 14 118 9 [1,4,0,6,0,7,8,0,0,0,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x1b358b36ba64a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step19491 : Forces 14 118 10 [1,4,0,6,0,7,0,8,0,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19492 : Forces 14 118 10 [1,4,9,6,0,7,0,8,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(62,p 0xd9ac59b5ca4a099073111ca40a51852882942),(27,p 0xd9ac59b5ca4a0990730f18a40a51852882942),(418,p 0x1b358b36b94941320e61e3148),(27,p 0x1b358b36b9294131ce61e3148),(10,p 0x1b358b3299294111ce61a3148),(99,p 0x1b358b2e99294111ce61a2948),(275,p 0x6cd62caa64a50447398314a),(89,p 0x1b358b2a992940839c314a),(10,p 0x6cd62ca92948839c294a),(179,p 0x1b358b12948739c294a)] ?_
  decide +kernel

theorem step19493 : Forces 14 118 10 [1,4,0,6,9,7,0,8,0,0,3,0,2] [] Required := by
  refine priced 10004 [(192,p 0xd9ac59b6cb4a0a92730839441c834618830c2),(577,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(193,p 0xd9ac59b5cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step19494 : Forces 14 118 10 [1,4,0,6,0,7,9,8,0,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(1,p 0xd9ac59b5c94a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step19495 : Forces 14 118 10 [1,4,0,6,0,7,0,8,9,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35491aa41724e626414834618830c2),(151,p 0xd9ac59b2d4914a41324e61e314824418820c2),(379,p 0x6cd62cc96a49320e61a314824418820c2),(227,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step19496 : Forces 14 118 10 [1,4,0,6,0,7,0,8,0,9,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step36892 : Forces 14 118 11 [1,4,0,6,0,7,0,8,0,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step36893 : Forces 14 118 11 [1,4,10,6,0,7,0,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step36894 : Forces 14 118 11 [1,4,0,6,10,7,0,8,0,0,3,9,2] [] Required := by
  refine priced 10004 [(90,p 0x1b6cd4a0a94730939441c834618830c2),(451,p 0x1b6cd4a0a92730939441c834618830c2),(270,p 0xdaa525044839839ca24418820c2),(180,p 0x5d325282241cc1c318818c2),(450,p 0x5d325282239cc1c318818c2)] ?_
  decide +kernel

theorem step36895 : Forces 14 118 11 [1,4,0,6,0,7,10,8,0,0,3,9,2] [] Required := by
  refine priced 10002 [(556,p 0x1b5c94a04a4e252622394824418820c2),(555,p 0x1b5c94a04a4e25261e314824418820c2),(556,p 0xdae4a5025271e314824418820c2),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step151801 : Forces 14 118 14 [1,4,0,6,0,7,0,8,10,0,3,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151802 : Forces 14 118 14 [1,4,13,6,0,7,0,8,10,0,3,9,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step151803 : Forces 14 118 14 [1,4,0,6,13,7,0,8,10,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b520992730839439c834518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step178062 : Forces 14 118 16 [1,4,0,6,0,7,13,8,10,0,3,9,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178063 : Forces 14 118 16 [1,4,15,6,0,7,13,8,10,0,3,9,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step178064 : Forces 14 118 16 [1,4,0,6,15,7,13,8,10,0,3,9,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step178065 : Forces 14 118 16 [1,4,0,6,0,7,13,8,10,15,3,9,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step169057 : Forces 14 118 15 [1,4,0,6,0,7,13,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step178062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178063⟩, True.intro⟩, step178064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151804 : Forces 14 118 14 [1,4,0,6,0,7,13,8,10,0,3,9,2] [] Required := by
  refine advance 10 13 ?_ step169057
  decide +kernel

theorem step151805 : Forces 14 118 14 [1,4,0,6,0,7,0,8,10,13,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step116386 : Forces 14 118 13 [1,4,0,6,0,7,0,8,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step151801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151802⟩, True.intro⟩, step151803⟩, True.intro⟩, step151804⟩, True.intro⟩, True.intro⟩, step151805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69967 : Forces 14 118 12 [1,4,0,6,0,7,0,8,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step116386
  decide +kernel

theorem step36896 : Forces 14 118 11 [1,4,0,6,0,7,0,8,10,0,3,9,2] [] Required := by
  refine advance 11 13 ?_ step69967
  decide +kernel

theorem step36897 : Forces 14 118 11 [1,4,0,6,0,7,0,8,0,10,3,9,2] [] Required := by
  refine priced 9999 [(593,p 0xd96941324e62239482c518828c2),(85,p 0xb96941324e61e31482c418820c2),(169,p 0xb94941324e61e314824418820c2),(170,p 0xb92941320e61e314824418820c2),(169,p 0x99294111ce61a294824318818c2),(424,p 0x99294111ce61a29481c318818c2),(85,p 0x1325280e738529418c6)] ?_
  decide +kernel

theorem step19497 : Forces 14 118 10 [1,4,0,6,0,7,0,8,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step36892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36893⟩, True.intro⟩, step36894⟩, True.intro⟩, step36895⟩, True.intro⟩, step36896⟩, step36897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10344 : Forces 14 118 9 [1,4,0,6,0,7,0,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step19491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19492⟩, True.intro⟩, step19493⟩, True.intro⟩, step19494⟩, True.intro⟩, step19495⟩, step19496⟩, True.intro⟩, step19497⟩, True.intro⟩
  decide +kernel

theorem step10345 : Forces 14 118 9 [1,4,0,6,0,7,0,0,8,0,3,0,2] [] Required := by
  refine priced 10000 [(625,p 0x1b358b366a925d324e622394834518828c2),(417,p 0x1b358b365a924d324e61e314824418820c2),(208,p 0x1b358b365a924d320e61e314824418820c2),(208,p 0x1b318b2239ce),(625,p 0xc6304210)] ?_
  decide +kernel

theorem step10346 : Forces 14 118 9 [1,4,0,6,0,7,0,0,0,8,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b5d524e622394834518828c2),(1,p 0x1b358b1ac51555320e61e314824418820c2)] ?_
  decide +kernel

theorem step10347 : Forces 14 118 9 [1,4,0,6,0,7,0,0,0,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d74d320e61e314824418820c2),(1666,p 0x4c8420294a)] ?_
  decide +kernel

theorem step4467 : Forces 14 118 8 [1,4,0,6,0,7,0,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step10340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10341⟩, True.intro⟩, step10342⟩, True.intro⟩, step10343⟩, step10344⟩, step10345⟩, step10346⟩, True.intro⟩, step10347⟩, True.intro⟩
  decide +kernel

end Pure14L118
