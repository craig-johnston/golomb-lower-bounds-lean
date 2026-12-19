import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8071 : Forces 14 118 9 [1,3,0,0,0,0,0,6,0,5,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step8072 : Forces 14 118 9 [1,3,8,0,0,0,0,6,0,5,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0xd9ab51729282689e68a41852082902),(1053,p 0xd9ab51529282689a58841842082102),(1579,p 0x94a479a294a),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step30525 : Forces 14 118 11 [1,3,0,8,0,0,0,6,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step30526 : Forces 14 118 11 [1,3,10,8,0,0,0,6,0,5,0,7,2] [] Required := by
  refine priced 10000 [(405,p 0x6cd5a8b96941544f18a40a51852882942),(541,p 0x6cd5a8a94941544f18a40a51852882942),(135,p 0xd9ab51529282689e3148),(405,p 0xd9ab51529282689a2948),(271,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step30527 : Forces 14 118 11 [1,3,0,8,10,0,0,6,0,5,0,7,2] [] Required := by
  refine priced 80 [(1,p 0x6cd5a8d9a9415548314418834618830c2),(2,p 0x6cd5a8d9694154c8314418834518828c2),(4,p 0x6cd5a8c96941544831439882c518828c2),(2,p 0x6cd5a8a949411447314318824418820c2)] ?_
  decide +kernel

theorem step30528 : Forces 14 118 11 [1,3,0,8,0,10,0,6,0,5,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step56478 : Forces 14 118 12 [1,3,0,8,0,0,10,6,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step56479 : Forces 14 118 12 [1,3,11,8,0,0,10,6,0,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x366ad45ca4a0524e44f18a40a51852882942),(1,p 0x366ad45ca4a0524e44d14a40a51852882942),(1,p 0x366ad454a4a0524e44d14a40a51852882942)] ?_
  decide +kernel

theorem step56480 : Forces 14 118 12 [1,3,0,8,11,0,10,6,0,5,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45cb4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step96965 : Forces 14 118 13 [1,3,0,8,0,11,10,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step96966 : Forces 14 118 13 [1,3,12,8,0,11,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step96967 : Forces 14 118 13 [1,3,0,8,12,11,10,6,0,5,0,7,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c4a4c2c518828c2),(256,p 0x366ad45ca4a0524e2c518828c2),(513,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step96968 : Forces 14 118 13 [1,3,0,8,0,11,10,6,12,5,0,7,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x366ad42d691e314824418820c2),(1,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step96969 : Forces 14 118 13 [1,3,0,8,0,11,10,6,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step56481 : Forces 14 118 12 [1,3,0,8,0,11,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96966⟩, True.intro⟩, step96967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96968⟩, True.intro⟩, step96969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56482 : Forces 14 118 12 [1,3,0,8,0,0,10,6,11,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56483 : Forces 14 118 12 [1,3,0,8,0,0,10,6,0,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30529 : Forces 14 118 11 [1,3,0,8,0,0,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56479⟩, True.intro⟩, step56480⟩, step56481⟩, True.intro⟩, True.intro⟩, step56482⟩, True.intro⟩, step56483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30530 : Forces 14 118 11 [1,3,0,8,0,0,0,6,10,5,0,7,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step30531 : Forces 14 118 11 [1,3,0,8,0,0,0,6,0,5,10,7,2] [] Required := by
  refine priced 9997 [(270,p 0x1b35282a9a2414834518828c2),(811,p 0x1729282689e31482c418820c2),(270,p 0x1729282689e314824418820c2),(541,p 0x79a294a)] ?_
  decide +kernel

theorem step16566 : Forces 14 118 10 [1,3,0,8,0,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30526⟩, True.intro⟩, step30527⟩, step30528⟩, step30529⟩, True.intro⟩, step30530⟩, True.intro⟩, step30531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8073 : Forces 14 118 9 [1,3,0,8,0,0,0,6,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16566
  decide +kernel

theorem step30532 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step56484 : Forces 14 118 12 [1,3,10,0,8,0,0,6,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step56485 : Forces 14 118 12 [1,3,10,11,8,0,0,6,0,5,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step96970 : Forces 14 118 13 [1,3,10,0,8,11,0,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96971 : Forces 14 118 13 [1,3,10,12,8,11,0,6,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175094 : Forces 14 118 16 [1,3,10,0,8,11,12,6,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175095 : Forces 14 118 16 [1,3,10,15,8,11,12,6,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step181682 : Forces 14 118 17 [1,3,10,0,8,11,12,6,15,5,0,7,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181683 : Forces 14 118 17 [1,3,10,16,8,11,12,6,15,5,0,7,2] [] Required := by
  refine collision 2 4 7 10 26 ?_
  decide +kernel

theorem step181684 : Forces 14 118 17 [1,3,10,0,8,11,12,6,15,5,16,7,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step175096 : Forces 14 118 16 [1,3,10,0,8,11,12,6,15,5,0,7,2] [] Required := by
  refine splitGap ?_ step181682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175097 : Forces 14 118 16 [1,3,10,0,8,11,12,6,0,5,15,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step164396 : Forces 14 118 15 [1,3,10,0,8,11,12,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175096⟩, True.intro⟩, step175097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138445 : Forces 14 118 14 [1,3,10,0,8,11,12,6,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164396
  decide +kernel

theorem step96972 : Forces 14 118 13 [1,3,10,0,8,11,12,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138445
  decide +kernel

theorem step96973 : Forces 14 118 13 [1,3,10,0,8,11,0,6,12,5,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step96974 : Forces 14 118 13 [1,3,10,0,8,11,0,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step56486 : Forces 14 118 12 [1,3,10,0,8,11,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96971⟩, True.intro⟩, True.intro⟩, step96972⟩, True.intro⟩, step96973⟩, True.intro⟩, step96974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96975 : Forces 14 118 13 [1,3,10,0,8,0,11,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96976 : Forces 14 118 13 [1,3,10,12,8,0,11,6,0,5,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step175098 : Forces 14 118 16 [1,3,10,0,8,12,11,6,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175099 : Forces 14 118 16 [1,3,10,15,8,12,11,6,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step175100 : Forces 14 118 16 [1,3,10,0,8,12,11,6,15,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step175101 : Forces 14 118 16 [1,3,10,0,8,12,11,6,0,5,15,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step164397 : Forces 14 118 15 [1,3,10,0,8,12,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175100⟩, True.intro⟩, step175101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138446 : Forces 14 118 14 [1,3,10,0,8,12,11,6,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164397
  decide +kernel

theorem step96977 : Forces 14 118 13 [1,3,10,0,8,12,11,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138446
  decide +kernel

theorem step96978 : Forces 14 118 13 [1,3,10,0,8,0,11,6,12,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96979 : Forces 14 118 13 [1,3,10,0,8,0,11,6,0,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56487 : Forces 14 118 12 [1,3,10,0,8,0,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96976⟩, True.intro⟩, step96977⟩, True.intro⟩, True.intro⟩, step96978⟩, True.intro⟩, step96979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56488 : Forces 14 118 12 [1,3,10,0,8,0,0,6,11,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468a41852082902),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step56489 : Forces 14 118 12 [1,3,10,0,8,0,0,6,0,5,11,7,2] [] Required := by
  refine priced 8 [(1,p 0xa94941144731458841842082102),(1,p 0x2a525044f18c5162106)] ?_
  decide +kernel

theorem step30533 : Forces 14 118 11 [1,3,10,0,8,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56485⟩, True.intro⟩, step56486⟩, step56487⟩, True.intro⟩, step56488⟩, True.intro⟩, step56489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30534 : Forces 14 118 11 [1,3,0,10,8,0,0,6,0,5,0,7,2] [] Required := by
  refine priced 80 [(1,p 0x6cd5a8d9a9415548314418834618830c2),(2,p 0x6cd5a8d9694154c8314418834518828c2),(4,p 0x6cd5a8c96941544831439882c518828c2),(2,p 0x6cd5a8a949411447314318824418820c2)] ?_
  decide +kernel

theorem step56490 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step96980 : Forces 14 118 13 [1,3,11,0,8,10,0,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step96981 : Forces 14 118 13 [1,3,11,12,8,10,0,6,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step96982 : Forces 14 118 13 [1,3,11,0,8,10,12,6,0,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step96983 : Forces 14 118 13 [1,3,11,0,8,10,0,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step96984 : Forces 14 118 13 [1,3,11,0,8,10,0,6,0,5,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56491 : Forces 14 118 12 [1,3,11,0,8,10,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96981⟩, True.intro⟩, True.intro⟩, step96982⟩, True.intro⟩, step96983⟩, True.intro⟩, step96984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96985 : Forces 14 118 13 [1,3,0,11,8,10,0,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step96986 : Forces 14 118 13 [1,3,12,11,8,10,0,6,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step96987 : Forces 14 118 13 [1,3,0,11,8,10,12,6,0,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step96988 : Forces 14 118 13 [1,3,0,11,8,10,0,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step96989 : Forces 14 118 13 [1,3,0,11,8,10,0,6,0,5,12,7,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step56492 : Forces 14 118 12 [1,3,0,11,8,10,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96987⟩, True.intro⟩, step96988⟩, True.intro⟩, step96989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96990 : Forces 14 118 13 [1,3,0,0,8,10,11,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138447 : Forces 14 118 14 [1,3,12,0,8,10,11,6,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138448 : Forces 14 118 14 [1,3,12,13,8,10,11,6,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step138449 : Forces 14 118 14 [1,3,12,0,8,10,11,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138450 : Forces 14 118 14 [1,3,12,0,8,10,11,6,0,5,13,7,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step96991 : Forces 14 118 13 [1,3,12,0,8,10,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138449⟩, True.intro⟩, step138450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138451 : Forces 14 118 14 [1,3,0,12,8,10,11,6,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138452 : Forces 14 118 14 [1,3,13,12,8,10,11,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138453 : Forces 14 118 14 [1,3,0,12,8,10,11,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138454 : Forces 14 118 14 [1,3,0,12,8,10,11,6,0,5,13,7,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step96992 : Forces 14 118 13 [1,3,0,12,8,10,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138453⟩, True.intro⟩, step138454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96993 : Forces 14 118 13 [1,3,0,0,8,10,11,6,12,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step96994 : Forces 14 118 13 [1,3,0,0,8,10,11,6,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step56493 : Forces 14 118 12 [1,3,0,0,8,10,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96991⟩, step96992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96993⟩, True.intro⟩, step96994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56494 : Forces 14 118 12 [1,3,0,0,8,10,0,6,11,5,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56495 : Forces 14 118 12 [1,3,0,0,8,10,0,6,0,5,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step30535 : Forces 14 118 11 [1,3,0,0,8,10,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56491⟩, step56492⟩, True.intro⟩, True.intro⟩, step56493⟩, True.intro⟩, step56494⟩, True.intro⟩, step56495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56496 : Forces 14 118 12 [1,3,0,0,8,0,10,6,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step96995 : Forces 14 118 13 [1,3,11,0,8,0,10,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step96996 : Forces 14 118 13 [1,3,11,12,8,0,10,6,0,5,0,7,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step138455 : Forces 14 118 14 [1,3,11,0,8,12,10,6,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138456 : Forces 14 118 14 [1,3,11,13,8,12,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step138457 : Forces 14 118 14 [1,3,11,0,8,12,10,6,13,5,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435691ab40b59c78c41862083102)] ?_
  decide +kernel

theorem step138458 : Forces 14 118 14 [1,3,11,0,8,12,10,6,0,5,13,7,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step96997 : Forces 14 118 13 [1,3,11,0,8,12,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138457⟩, True.intro⟩, step138458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96998 : Forces 14 118 13 [1,3,11,0,8,0,10,6,12,5,0,7,2] [] Required := by
  refine priced 10002 [(213,p 0xd9ab50d5a45ad054931478c41852082902),(638,p 0xd9ab50d5a45ad054831468a41852082902),(213,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step96999 : Forces 14 118 13 [1,3,11,0,8,0,10,6,0,5,12,7,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step56497 : Forces 14 118 12 [1,3,11,0,8,0,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step96995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96996⟩, True.intro⟩, step96997⟩, True.intro⟩, True.intro⟩, step96998⟩, True.intro⟩, step96999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56498 : Forces 14 118 12 [1,3,0,11,8,0,10,6,0,5,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad45cb4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c418820c2)] ?_
  decide +kernel

theorem step97000 : Forces 14 118 13 [1,3,0,0,8,11,10,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97001 : Forces 14 118 13 [1,3,12,0,8,11,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138459 : Forces 14 118 14 [1,3,0,12,8,11,10,6,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138460 : Forces 14 118 14 [1,3,13,12,8,11,10,6,0,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step138461 : Forces 14 118 14 [1,3,0,12,8,11,10,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step138462 : Forces 14 118 14 [1,3,0,12,8,11,10,6,0,5,13,7,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step97002 : Forces 14 118 13 [1,3,0,12,8,11,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138461⟩, True.intro⟩, step138462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97003 : Forces 14 118 13 [1,3,0,0,8,11,10,6,12,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step97004 : Forces 14 118 13 [1,3,0,0,8,11,10,6,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step56499 : Forces 14 118 12 [1,3,0,0,8,11,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step97000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97001⟩, step97002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97003⟩, True.intro⟩, step97004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56500 : Forces 14 118 12 [1,3,0,0,8,0,10,6,11,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56501 : Forces 14 118 12 [1,3,0,0,8,0,10,6,0,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step30536 : Forces 14 118 11 [1,3,0,0,8,0,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56497⟩, step56498⟩, True.intro⟩, step56499⟩, True.intro⟩, True.intro⟩, step56500⟩, True.intro⟩, step56501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30537 : Forces 14 118 11 [1,3,0,0,8,0,0,6,10,5,0,7,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step30538 : Forces 14 118 11 [1,3,0,0,8,0,0,6,0,5,10,7,2] [] Required := by
  refine priced 10002 [(526,p 0x1b2d282a890628f2c518828c2),(176,p 0x1b2d282a890628d2c518828c2),(351,p 0x1529282288e628d24418820c2),(526,p 0x1525282288c628b1c318818c2)] ?_
  decide +kernel

theorem step16567 : Forces 14 118 10 [1,3,0,0,8,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30533⟩, step30534⟩, True.intro⟩, step30535⟩, step30536⟩, True.intro⟩, step30537⟩, True.intro⟩, step30538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8074 : Forces 14 118 9 [1,3,0,0,8,0,0,6,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16567
  decide +kernel

theorem step30539 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,5,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step56502 : Forces 14 118 12 [1,3,10,0,0,8,0,6,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step56503 : Forces 14 118 12 [1,3,10,11,0,8,0,6,0,5,0,7,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step97005 : Forces 14 118 13 [1,3,10,0,11,8,0,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97006 : Forces 14 118 13 [1,3,10,12,11,8,0,6,0,5,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175102 : Forces 14 118 16 [1,3,10,0,11,8,12,6,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175103 : Forces 14 118 16 [1,3,10,15,11,8,12,6,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step175104 : Forces 14 118 16 [1,3,10,0,11,8,12,6,15,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step175105 : Forces 14 118 16 [1,3,10,0,11,8,12,6,0,5,15,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step164398 : Forces 14 118 15 [1,3,10,0,11,8,12,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175104⟩, True.intro⟩, step175105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138463 : Forces 14 118 14 [1,3,10,0,11,8,12,6,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164398
  decide +kernel

theorem step97007 : Forces 14 118 13 [1,3,10,0,11,8,12,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138463
  decide +kernel

theorem step97008 : Forces 14 118 13 [1,3,10,0,11,8,0,6,12,5,0,7,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(277,p 0x1b356a1ab48d5a0a94730839468c41852082902),(556,p 0x39ce)] ?_
  decide +kernel

theorem step97009 : Forces 14 118 13 [1,3,10,0,11,8,0,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step56504 : Forces 14 118 12 [1,3,10,0,11,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step97005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97006⟩, True.intro⟩, True.intro⟩, step97007⟩, True.intro⟩, step97008⟩, True.intro⟩, step97009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97010 : Forces 14 118 13 [1,3,10,0,0,8,11,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97011 : Forces 14 118 13 [1,3,10,12,0,8,11,6,0,5,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step175106 : Forces 14 118 16 [1,3,10,0,12,8,11,6,0,5,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175107 : Forces 14 118 16 [1,3,10,15,12,8,11,6,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step175108 : Forces 14 118 16 [1,3,10,0,12,8,11,6,15,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step175109 : Forces 14 118 16 [1,3,10,0,12,8,11,6,0,5,15,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step164399 : Forces 14 118 15 [1,3,10,0,12,8,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step175106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175108⟩, True.intro⟩, step175109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138464 : Forces 14 118 14 [1,3,10,0,12,8,11,6,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step164399
  decide +kernel

theorem step97012 : Forces 14 118 13 [1,3,10,0,12,8,11,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step138464
  decide +kernel

theorem step97013 : Forces 14 118 13 [1,3,10,0,0,8,11,6,12,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97014 : Forces 14 118 13 [1,3,10,0,0,8,11,6,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step56505 : Forces 14 118 12 [1,3,10,0,0,8,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step97010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97011⟩, step97012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97013⟩, True.intro⟩, step97014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56506 : Forces 14 118 12 [1,3,10,0,0,8,0,6,11,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41528e62268c41852082902)] ?_
  decide +kernel

theorem step56507 : Forces 14 118 12 [1,3,10,0,0,8,0,6,0,5,11,7,2] [] Required := by
  refine priced 10000 [(690,p 0xb96941320e61e68841842082102),(344,p 0xa94941320e61e68841842082102),(690,p 0xa94941120e61a58841842082102),(345,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step30540 : Forces 14 118 11 [1,3,10,0,0,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56503⟩, step56504⟩, True.intro⟩, step56505⟩, True.intro⟩, step56506⟩, True.intro⟩, step56507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30541 : Forces 14 118 11 [1,3,0,10,0,8,0,6,0,5,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step56508 : Forces 14 118 12 [1,3,0,0,10,8,0,6,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step97015 : Forces 14 118 13 [1,3,11,0,10,8,0,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97016 : Forces 14 118 13 [1,3,11,12,10,8,0,6,0,5,0,7,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0b94730a39439c8),(53,p 0x366ad46cc4a0b94730a39439c8),(9,p 0x366ad46cc4a0a94730839439c8),(22,p 0x366ad46cb4a0a94730839439c8),(468,p 0x366ad46cb4a0a92730839439c8),(22,p 0x366ad46ca4a0a92730839439c8),(9,p 0x1b356a36525054939841ca),(70,p 0x1b356a2e525054839841ca),(237,p 0x1b356a2a52504c839839ca),(343,p 0x1b356a2a525044839839ca),(57,p 0x29291e39cc)] ?_
  decide +kernel

theorem step97017 : Forces 14 118 13 [1,3,11,0,10,8,12,6,0,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step97018 : Forces 14 118 13 [1,3,11,0,10,8,0,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step97019 : Forces 14 118 13 [1,3,11,0,10,8,0,6,0,5,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56509 : Forces 14 118 12 [1,3,11,0,10,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step97015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97016⟩, True.intro⟩, True.intro⟩, step97017⟩, True.intro⟩, step97018⟩, True.intro⟩, step97019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56510 : Forces 14 118 12 [1,3,0,11,10,8,0,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x1b356a2a52504c839841ca24418820c2),(334,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step97020 : Forces 14 118 13 [1,3,0,0,10,8,11,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138465 : Forces 14 118 14 [1,3,12,0,10,8,11,6,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138466 : Forces 14 118 14 [1,3,12,13,10,8,11,6,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step138467 : Forces 14 118 14 [1,3,12,0,10,8,11,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138468 : Forces 14 118 14 [1,3,12,0,10,8,11,6,0,5,13,7,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step97021 : Forces 14 118 13 [1,3,12,0,10,8,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138467⟩, True.intro⟩, step138468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97022 : Forces 14 118 13 [1,3,0,12,10,8,11,6,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step97023 : Forces 14 118 13 [1,3,0,0,10,8,11,6,12,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97024 : Forces 14 118 13 [1,3,0,0,10,8,11,6,0,5,12,7,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step56511 : Forces 14 118 12 [1,3,0,0,10,8,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step97020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97021⟩, step97022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97023⟩, True.intro⟩, step97024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56512 : Forces 14 118 12 [1,3,0,0,10,8,0,6,11,5,0,7,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56513 : Forces 14 118 12 [1,3,0,0,10,8,0,6,0,5,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step30542 : Forces 14 118 11 [1,3,0,0,10,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56509⟩, step56510⟩, True.intro⟩, True.intro⟩, step56511⟩, True.intro⟩, step56512⟩, True.intro⟩, step56513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56514 : Forces 14 118 12 [1,3,0,0,0,8,10,6,0,5,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step97025 : Forces 14 118 13 [1,3,11,0,0,8,10,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97026 : Forces 14 118 13 [1,3,11,12,0,8,10,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(357,p 0x1b356a365a5029271493111ca40c51862883142),(179,p 0x366ad454a4a0524e25261e3148),(893,p 0x1b356a2a525025271e3148)] ?_
  decide +kernel

theorem step138469 : Forces 14 118 14 [1,3,11,0,12,8,10,6,0,5,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138470 : Forces 14 118 14 [1,3,11,13,12,8,10,6,0,5,0,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step138471 : Forces 14 118 14 [1,3,11,0,12,8,10,6,13,5,0,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138472 : Forces 14 118 14 [1,3,11,0,12,8,10,6,0,5,13,7,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step97027 : Forces 14 118 13 [1,3,11,0,12,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step138469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138471⟩, True.intro⟩, step138472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97028 : Forces 14 118 13 [1,3,11,0,0,8,10,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step97029 : Forces 14 118 13 [1,3,11,0,0,8,10,6,0,5,12,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step56515 : Forces 14 118 12 [1,3,11,0,0,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step97025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97026⟩, step97027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97028⟩, True.intro⟩, step97029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97030 : Forces 14 118 13 [1,3,0,11,0,8,10,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97031 : Forces 14 118 13 [1,3,12,11,0,8,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step97032 : Forces 14 118 13 [1,3,0,11,12,8,10,6,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step97033 : Forces 14 118 13 [1,3,0,11,0,8,10,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step97034 : Forces 14 118 13 [1,3,0,11,0,8,10,6,0,5,12,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step56516 : Forces 14 118 12 [1,3,0,11,0,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step97030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97031⟩, True.intro⟩, step97032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97033⟩, True.intro⟩, step97034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97035 : Forces 14 118 13 [1,3,0,0,11,8,10,6,0,5,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97036 : Forces 14 118 13 [1,3,12,0,11,8,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step97037 : Forces 14 118 13 [1,3,0,12,11,8,10,6,0,5,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0xd9ab51b352816938a4984a4a34618830c2),(166,p 0xd9ab51b312814938a4984a4a34618830c2),(1000,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step97038 : Forces 14 118 13 [1,3,0,0,11,8,10,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step97039 : Forces 14 118 13 [1,3,0,0,11,8,10,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step56517 : Forces 14 118 12 [1,3,0,0,11,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step97035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97036⟩, step97037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97038⟩, True.intro⟩, step97039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56518 : Forces 14 118 12 [1,3,0,0,0,8,10,6,11,5,0,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step56519 : Forces 14 118 12 [1,3,0,0,0,8,10,6,0,5,11,7,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step30543 : Forces 14 118 11 [1,3,0,0,0,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step56514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56515⟩, step56516⟩, step56517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56518⟩, True.intro⟩, step56519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30544 : Forces 14 118 11 [1,3,0,0,0,8,0,6,10,5,0,7,2] [] Required := by
  refine priced 10003 [(430,p 0x6cd5a86ad235682e51cc4cf34618830c2),(323,p 0x6cd5a86ad231682a51cc44d34518828c2),(215,p 0x1b2d6a2641cc34b24418820c2),(107,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step30545 : Forces 14 118 11 [1,3,0,0,0,8,0,6,0,5,10,7,2] [] Required := by
  refine priced 9998 [(161,p 0x1b35282e51cc4d134618830c2),(968,p 0x1729282241cc3cd24418820c2),(323,p 0x1529282241cc3cd24318818c2),(322,p 0x1529282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step16568 : Forces 14 118 10 [1,3,0,0,0,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step30539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30540⟩, step30541⟩, step30542⟩, True.intro⟩, step30543⟩, True.intro⟩, step30544⟩, True.intro⟩, step30545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8075 : Forces 14 118 9 [1,3,0,0,0,8,0,6,0,5,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16568
  decide +kernel

theorem step8076 : Forces 14 118 9 [1,3,0,0,0,0,8,6,0,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step8077 : Forces 14 118 9 [1,3,0,0,0,0,0,6,8,5,0,7,2] [] Required := by
  refine priced 10000 [(444,p 0xd9ab50d5a46ad05d54d134618830c2),(167,p 0xd9ab50d5a46ad055544d2c518828c2),(56,p 0xd9ab50c5a45ad055544d2c518828c2),(166,p 0xd9ab50c5a45ad055334d2c518828c2),(56,p 0x365ad455334b24418820c2)] ?_
  decide +kernel

theorem step8078 : Forces 14 118 9 [1,3,0,0,0,0,0,6,0,5,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step3398 : Forces 14 118 8 [1,3,0,0,0,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step8071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8072⟩, step8073⟩, step8074⟩, step8075⟩, step8076⟩, True.intro⟩, step8077⟩, True.intro⟩, step8078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1517 : Forces 14 118 7 [1,3,0,0,0,0,0,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(27,p 0x6db356a1ab49b5d554f34618830c2),(438,p 0x6db356a1ab49755544f34518828c2),(411,p 0x6db356a1ab4975533cd34518828c2),(109,p 0x6db356a1ab4955533cb24418820c2),(178,p 0xd96b5913cd2c91c318818c2),(465,p 0xd63079a294a)] ?_
  decide +kernel

theorem step1518 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,5,6,0,2] [] Required := by
  refine priced 10002 [(536,p 0x6cd62c6b146d755344f34518828c2),(238,p 0x6cd62c6b145d74d144d2c418820c2),(238,p 0x6cd62c6b145d54513cb24418820c2),(59,p 0x6cd62c6b145534513cb24318818c2),(60,p 0x6cd62c6b1455345134b24318818c2),(179,p 0x6cd62c6b1455345134b1c318818c2),(178,p 0x6cd62c6b1455144f34b1c318818c2)] ?_
  decide +kernel

theorem step3399 : Forces 14 118 8 [1,3,0,0,0,0,0,0,0,5,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

theorem step3400 : Forces 14 118 8 [1,3,7,0,0,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 10001 [(244,p 0x1b356a2eaa689e68a41852082902),(488,p 0x1b356a2eaa689e68841842082102),(488,p 0x1b356a2aaa279a58841842082102),(487,p 0x1b2d6a2a8a279a58841842082102),(2683,p 0x9a279a294a)] ?_
  decide +kernel

end Pure14L118
