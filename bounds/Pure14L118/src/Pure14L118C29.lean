import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5797 : Forces 14 118 9 [1,2,0,0,7,0,0,0,0,6,0,5,4] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step5798 : Forces 14 118 9 [1,2,8,0,7,0,0,0,0,6,0,5,4] [] Required := by
  refine priced 10003 [(67,p 0xd9ab51b6554c831478c41852082902),(576,p 0xd9ab51b5d54c831478c41852082902),(67,p 0xd9ab51b5d544731468a41852082902),(199,p 0xd9ab51b55144731468a41852082902),(67,p 0xd9ab51b55144731458a41852082902),(110,p 0x6cb5a8aa679a318a),(1420,p 0x89e318c)] ?_
  decide +kernel

theorem step5799 : Forces 14 118 9 [1,2,0,8,7,0,0,0,0,6,0,5,4] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d54c8314398834518828c2),(1,p 0xd9ab515553447314318824418820c2)] ?_
  decide +kernel

theorem step23269 : Forces 14 118 11 [1,2,0,0,7,8,0,0,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step23270 : Forces 14 118 11 [1,2,10,0,7,8,0,0,0,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8baa990730839468a41852082902),(2,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step23271 : Forces 14 118 11 [1,2,0,10,7,8,0,0,0,6,0,5,4] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a8db6a94730939441c834618830c2),(161,p 0x6cd5a8daea94730839441c834618830c2),(161,p 0x6cd5a8daea92730839439c834618830c2),(645,p 0x366ad45d54c839839ca24418820c2),(162,p 0x366ad45554c839839ca24418820c2)] ?_
  decide +kernel

theorem step43866 : Forces 14 118 12 [1,2,0,0,7,8,10,0,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43867 : Forces 14 118 12 [1,2,11,0,7,8,10,0,0,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step43868 : Forces 14 118 12 [1,2,0,11,7,8,10,0,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step82844 : Forces 14 118 13 [1,2,0,0,7,8,10,11,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step82845 : Forces 14 118 13 [1,2,12,0,7,8,10,11,0,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step82846 : Forces 14 118 13 [1,2,0,12,7,8,10,11,0,6,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a8d94940a49c4a4c2c518828c2),(417,p 0x1b356a2a525024418820c2)] ?_
  decide +kernel

theorem step82847 : Forces 14 118 13 [1,2,0,0,7,8,10,11,12,6,0,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step82848 : Forces 14 118 13 [1,2,0,0,7,8,10,11,0,6,12,5,4] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step43869 : Forces 14 118 12 [1,2,0,0,7,8,10,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82845⟩, step82846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82847⟩, True.intro⟩, step82848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43870 : Forces 14 118 12 [1,2,0,0,7,8,10,0,11,6,0,5,4] [] Required := by
  refine priced 9999 [(417,p 0x366ad4356932520e290612828f34618830c2),(416,p 0x366ad435692e520e250610828f2c518828c2),(417,p 0x192d6a1084091c318818c2)] ?_
  decide +kernel

theorem step43871 : Forces 14 118 12 [1,2,0,0,7,8,10,0,0,6,11,5,4] [] Required := by
  refine priced 3 [(1,p 0x2a990838b1c318818c2)] ?_
  decide +kernel

theorem step23272 : Forces 14 118 11 [1,2,0,0,7,8,10,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43867⟩, step43868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43869⟩, step43870⟩, True.intro⟩, step43871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43872 : Forces 14 118 12 [1,2,0,0,7,8,0,10,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step43873 : Forces 14 118 12 [1,2,11,0,7,8,0,10,0,6,0,5,4] [] Required := by
  refine priced 10004 [(323,p 0x366ad46cc4a0a92730939478c41862083102),(645,p 0x366ad45ca4a0990730839468a41852082902),(1935,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step43874 : Forces 14 118 12 [1,2,0,11,7,8,0,10,0,6,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step82849 : Forces 14 118 13 [1,2,0,0,7,8,11,10,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step82850 : Forces 14 118 13 [1,2,12,0,7,8,11,10,0,6,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step82851 : Forces 14 118 13 [1,2,0,12,7,8,11,10,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step82852 : Forces 14 118 13 [1,2,0,0,7,8,11,10,12,6,0,5,4] [] Required := by
  refine priced 9996 [(690,p 0x366ad4356916b40f2c518828c2),(344,p 0x1b356a1ab48d2c518828c2),(345,p 0xe18c4)] ?_
  decide +kernel

theorem step82853 : Forces 14 118 13 [1,2,0,0,7,8,11,10,0,6,12,5,4] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step43875 : Forces 14 118 12 [1,2,0,0,7,8,11,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82850⟩, step82851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82852⟩, True.intro⟩, step82853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43876 : Forces 14 118 12 [1,2,0,0,7,8,0,10,11,6,0,5,4] [] Required := by
  refine priced 10003 [(556,p 0x366ad435691ab41528e612728f34618830c2),(555,p 0xd9ab51320e60e728b24418820c2)] ?_
  decide +kernel

theorem step43877 : Forces 14 118 12 [1,2,0,0,7,8,0,10,0,6,11,5,4] [] Required := by
  refine priced 9999 [(360,p 0xd9a941528e612729134618830c2),(541,p 0xa94941120e60e728d24418820c2),(90,p 0xa92941120e60e728d1c318818c2),(721,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23273 : Forces 14 118 11 [1,2,0,0,7,8,0,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43873⟩, step43874⟩, True.intro⟩, True.intro⟩, step43875⟩, True.intro⟩, step43876⟩, True.intro⟩, step43877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23274 : Forces 14 118 11 [1,2,0,0,7,8,0,0,10,6,0,5,4] [] Required := by
  refine priced 10003 [(741,p 0x6cd5a86ad265528e612728f34618830c2),(370,p 0x1b316a2278e73091c318818c2)] ?_
  decide +kernel

theorem step23275 : Forces 14 118 11 [1,2,0,0,7,8,0,0,0,6,10,5,4] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step12474 : Forces 14 118 10 [1,2,0,0,7,8,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23270⟩, step23271⟩, True.intro⟩, True.intro⟩, step23272⟩, step23273⟩, step23274⟩, True.intro⟩, step23275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5800 : Forces 14 118 9 [1,2,0,0,7,8,0,0,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12474
  decide +kernel

theorem step23276 : Forces 14 118 11 [1,2,0,0,7,0,8,0,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step23277 : Forces 14 118 11 [1,2,10,0,7,0,8,0,0,6,0,5,4] [] Required := by
  refine priced 40 [(1,p 0x6cd5a8daa520e4c831478a41852082902),(1,p 0x6cd5a8daa520e44831478a41852082902),(1,p 0x6cd5a8caa520e44831478a41852082902),(1,p 0x6cd5a8baa520e44831468a41852082902),(1,p 0xc5ac9a2420e3c63142108),(5,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step23278 : Forces 14 118 11 [1,2,0,10,7,0,8,0,0,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step43878 : Forces 14 118 12 [1,2,0,0,7,10,8,0,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step43879 : Forces 14 118 12 [1,2,11,0,7,10,8,0,0,6,0,5,4] [] Required := by
  refine priced 10003 [(1053,p 0x366ad4655290710830841468a41852082902),(526,p 0xc96b51544841c2108),(526,p 0x264210)] ?_
  decide +kernel

theorem step43880 : Forces 14 118 12 [1,2,0,11,7,10,8,0,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step82854 : Forces 14 118 13 [1,2,0,0,7,10,8,11,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130924 : Forces 14 118 14 [1,2,12,0,7,10,8,11,0,6,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130925 : Forces 14 118 14 [1,2,12,13,7,10,8,11,0,6,0,5,4] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step130926 : Forces 14 118 14 [1,2,12,0,7,10,8,11,13,6,0,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step130927 : Forces 14 118 14 [1,2,12,0,7,10,8,11,0,6,13,5,4] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step82855 : Forces 14 118 13 [1,2,12,0,7,10,8,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step130924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130926⟩, True.intro⟩, step130927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82856 : Forces 14 118 13 [1,2,0,12,7,10,8,11,0,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step82857 : Forces 14 118 13 [1,2,0,0,7,10,8,11,12,6,0,5,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step82858 : Forces 14 118 13 [1,2,0,0,7,10,8,11,0,6,12,5,4] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step43881 : Forces 14 118 12 [1,2,0,0,7,10,8,11,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82855⟩, step82856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82857⟩, True.intro⟩, step82858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43882 : Forces 14 118 12 [1,2,0,0,7,10,8,0,11,6,0,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step43883 : Forces 14 118 12 [1,2,0,0,7,10,8,0,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step23279 : Forces 14 118 11 [1,2,0,0,7,10,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43879⟩, step43880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43881⟩, step43882⟩, True.intro⟩, step43883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43884 : Forces 14 118 12 [1,2,0,0,7,0,8,10,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43885 : Forces 14 118 12 [1,2,11,0,7,0,8,10,0,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step43886 : Forces 14 118 12 [1,2,0,11,7,0,8,10,0,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step43887 : Forces 14 118 12 [1,2,0,0,7,11,8,10,0,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step43888 : Forces 14 118 12 [1,2,0,0,7,0,8,10,11,6,0,5,4] [] Required := by
  refine priced 42 [(1,p 0x1b356a1ab48d5a0a92628f34618830c2),(1,p 0x1b356a1ab48b5a0992628f34518828c2),(1,p 0x1b356a1ab48b5a0992628d2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step43889 : Forces 14 118 12 [1,2,0,0,7,0,8,10,0,6,11,5,4] [] Required := by
  refine priced 10000 [(270,p 0xd96940a49c990628f2c518828c2),(406,p 0xc94940a49c890628f2c518828c2),(135,p 0xc94940a49c890628d2c518828c2),(675,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step23280 : Forces 14 118 11 [1,2,0,0,7,0,8,10,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43885⟩, step43886⟩, True.intro⟩, step43887⟩, True.intro⟩, True.intro⟩, step43888⟩, True.intro⟩, step43889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23281 : Forces 14 118 11 [1,2,0,0,7,0,8,0,10,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step23282 : Forces 14 118 11 [1,2,0,0,7,0,8,0,0,6,10,5,4] [] Required := by
  refine priced 10000 [(500,p 0x1b5ca41c990628f34518828c2),(167,p 0x1b54941c890628f2c518828c2),(166,p 0x1954941c88e628d2c518828c2),(667,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12475 : Forces 14 118 10 [1,2,0,0,7,0,8,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23277⟩, step23278⟩, True.intro⟩, step23279⟩, True.intro⟩, step23280⟩, step23281⟩, True.intro⟩, step23282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5801 : Forces 14 118 9 [1,2,0,0,7,0,8,0,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12475
  decide +kernel

theorem step23283 : Forces 14 118 11 [1,2,0,0,7,0,0,8,0,6,0,5,4] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23284 : Forces 14 118 11 [1,2,10,0,7,0,0,8,0,6,0,5,4] [] Required := by
  refine priced 10001 [(106,p 0x6cd5a8d9a941554931478c41862083102),(320,p 0x6cd5a8c96941544831468a41852082902),(319,p 0x6cd5a8b94941544831468a41852082902),(319,p 0x6cd5a8b94941344831468a41852082902),(1383,p 0x5ad625291e318c)] ?_
  decide +kernel

theorem step23285 : Forces 14 118 11 [1,2,0,10,7,0,0,8,0,6,0,5,4] [] Required := by
  refine priced 10003 [(179,p 0x6cd5a8d9a9415548314418834618830c2),(357,p 0x6cd5a8d9694154c831439882c518828c2),(178,p 0x6cd5a8a94941344731431882c518820c2),(536,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step43890 : Forces 14 118 12 [1,2,0,0,7,10,0,8,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step82859 : Forces 14 118 13 [1,2,11,0,7,10,0,8,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step82860 : Forces 14 118 13 [1,2,11,12,7,10,0,8,0,6,0,5,4] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step173299 : Forces 14 118 16 [1,2,11,0,7,10,12,8,0,6,0,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step173300 : Forces 14 118 16 [1,2,11,15,7,10,12,8,0,6,0,5,4] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step173301 : Forces 14 118 16 [1,2,11,0,7,10,12,8,15,6,0,5,4] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step173302 : Forces 14 118 16 [1,2,11,0,7,10,12,8,0,6,15,5,4] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step159721 : Forces 14 118 15 [1,2,11,0,7,10,12,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step173299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173301⟩, True.intro⟩, step173302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130928 : Forces 14 118 14 [1,2,11,0,7,10,12,8,0,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step159721
  decide +kernel

theorem step82861 : Forces 14 118 13 [1,2,11,0,7,10,12,8,0,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step130928
  decide +kernel

theorem step82862 : Forces 14 118 13 [1,2,11,0,7,10,0,8,12,6,0,5,4] [] Required := by
  refine priced 80 [(2,p 0x1b356a1ab48d5a0a94730939478c41862083102),(3,p 0x1b356a1ab48c5a0a94730939478c41862083102),(1,p 0x1b356a1ab48c5a0a92730939478c41862082902),(3,p 0x365ad44473982108)] ?_
  decide +kernel

theorem step82863 : Forces 14 118 13 [1,2,11,0,7,10,0,8,0,6,12,5,4] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step43891 : Forces 14 118 12 [1,2,11,0,7,10,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82860⟩, True.intro⟩, True.intro⟩, step82861⟩, True.intro⟩, step82862⟩, True.intro⟩, step82863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43892 : Forces 14 118 12 [1,2,0,11,7,10,0,8,0,6,0,5,4] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step82864 : Forces 14 118 13 [1,2,0,0,7,10,11,8,0,6,0,5,4] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step130929 : Forces 14 118 14 [1,2,12,0,7,10,11,8,0,6,0,5,4] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step130930 : Forces 14 118 14 [1,2,12,13,7,10,11,8,0,6,0,5,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step130931 : Forces 14 118 14 [1,2,12,0,7,10,11,8,13,6,0,5,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step130932 : Forces 14 118 14 [1,2,12,0,7,10,11,8,0,6,13,5,4] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step82865 : Forces 14 118 13 [1,2,12,0,7,10,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step130929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130931⟩, True.intro⟩, step130932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82866 : Forces 14 118 13 [1,2,0,12,7,10,11,8,0,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step82867 : Forces 14 118 13 [1,2,0,0,7,10,11,8,12,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab48d2c518828c2)] ?_
  decide +kernel

theorem step82868 : Forces 14 118 13 [1,2,0,0,7,10,11,8,0,6,12,5,4] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step43893 : Forces 14 118 12 [1,2,0,0,7,10,11,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step82864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82865⟩, step82866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82867⟩, True.intro⟩, step82868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43894 : Forces 14 118 12 [1,2,0,0,7,10,0,8,11,6,0,5,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step43895 : Forces 14 118 12 [1,2,0,0,7,10,0,8,0,6,11,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step23286 : Forces 14 118 11 [1,2,0,0,7,10,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43891⟩, step43892⟩, True.intro⟩, True.intro⟩, step43893⟩, True.intro⟩, step43894⟩, True.intro⟩, step43895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43896 : Forces 14 118 12 [1,2,0,0,7,0,10,8,0,6,0,5,4] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step43897 : Forces 14 118 12 [1,2,11,0,7,0,10,8,0,6,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x366ad464a4a0524e44831468a41852082902),(1,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step43898 : Forces 14 118 12 [1,2,0,11,7,0,10,8,0,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step43899 : Forces 14 118 12 [1,2,0,0,7,11,10,8,0,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step43900 : Forces 14 118 12 [1,2,0,0,7,0,10,8,11,6,0,5,4] [] Required := by
  refine priced 10000 [(167,p 0x1b356a1ab48b5a0a92628f2c518828c2),(833,p 0x1b356a1ab48b5a0a90628d2c518828c2),(333,p 0xe63091c318818c2)] ?_
  decide +kernel

theorem step43901 : Forces 14 118 12 [1,2,0,0,7,0,10,8,0,6,11,5,4] [] Required := by
  refine priced 10003 [(290,p 0xd96940a49c990628f2c518828c2),(435,p 0xc94940a49c890628f2c518828c2),(145,p 0xc94940a49c890628d2c518828c2),(724,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step23287 : Forces 14 118 11 [1,2,0,0,7,0,10,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step43896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43897⟩, step43898⟩, True.intro⟩, step43899⟩, True.intro⟩, True.intro⟩, step43900⟩, True.intro⟩, step43901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23288 : Forces 14 118 11 [1,2,0,0,7,0,0,8,10,6,0,5,4] [] Required := by
  refine priced 10001 [(455,p 0x6cd5a86ad235682aa92628f34618828c2),(454,p 0x6cd5a86ad22d682aa90628d2c518828c2)] ?_
  decide +kernel

theorem step23289 : Forces 14 118 11 [1,2,0,0,7,0,0,8,0,6,10,5,4] [] Required := by
  refine priced 10003 [(667,p 0x1b2d282a890628f2c518828c2),(222,p 0x17292826890628d2c518828c2),(222,p 0x1525282288e628b1c318818c2),(445,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12476 : Forces 14 118 10 [1,2,0,0,7,0,0,8,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step23283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23284⟩, step23285⟩, True.intro⟩, step23286⟩, step23287⟩, True.intro⟩, step23288⟩, True.intro⟩, step23289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5802 : Forces 14 118 9 [1,2,0,0,7,0,0,8,0,6,0,5,4] [] Required := by
  refine advance 11 13 ?_ step12476
  decide +kernel

theorem step5803 : Forces 14 118 9 [1,2,0,0,7,0,0,0,8,6,0,5,4] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a4baa990628f34518828c2),(217,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step5804 : Forces 14 118 9 [1,2,0,0,7,0,0,0,0,6,8,5,4] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f34518828c2),(2,p 0x2aaa688e628d24418820c2),(2,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step2443 : Forces 14 118 8 [1,2,0,0,7,0,0,0,0,6,0,5,4] [] Required := by
  refine splitGap ?_ step5797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5798⟩, step5799⟩, True.intro⟩, step5800⟩, step5801⟩, step5802⟩, step5803⟩, True.intro⟩, step5804⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
