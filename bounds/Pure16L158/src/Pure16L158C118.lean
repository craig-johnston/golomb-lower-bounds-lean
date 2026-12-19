import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8445 : Forces 16 158 12 [1,3,0,0,0,0,8,0,6,0,9,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step8446 : Forces 16 158 12 [1,3,11,0,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step8447 : Forces 16 158 12 [1,3,0,11,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 9993 [(169,p 0x1f3d8b3e7a9264b41cba649483c718838c2),(113,p 0x1f3d8b3262925cb41c99e39482c518828c2),(226,p 0x1f3d8b3262925ca41c99e39482c518828c2),(339,p 0x1f3d8b325a925ca41c99e39482c518828c2),(226,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step14073 : Forces 16 158 13 [1,3,0,0,11,0,8,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step14074 : Forces 16 158 13 [1,3,12,0,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step14075 : Forces 16 158 13 [1,3,0,12,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18441 : Forces 16 158 14 [1,3,0,0,11,12,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18442 : Forces 16 158 14 [1,3,13,0,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18443 : Forces 16 158 14 [1,3,0,13,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18444 : Forces 16 158 14 [1,3,0,0,11,12,8,13,6,0,9,0,10,5,2] [] Required := by
  refine priced 99 [(1,p 0x3e7b167cf5245a902d4714a30f3c618830c2),(8,p 0x1f3d8b3262922d4814a38f2c518828c2),(3,p 0xc630a94a4891c318818c2),(2,p 0x1529491218c6),(3,p 0x18c6)] ?_
  decide +kernel

theorem step18445 : Forces 16 158 14 [1,3,0,0,11,12,8,0,6,13,9,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x318c1084091c318818c2)] ?_
  decide +kernel

theorem step18446 : Forces 16 158 14 [1,3,0,0,11,12,8,0,6,0,9,13,10,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step14076 : Forces 16 158 13 [1,3,0,0,11,12,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18442⟩, step18443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18444⟩, True.intro⟩, step18445⟩, True.intro⟩, step18446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14077 : Forces 16 158 13 [1,3,0,0,11,0,8,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 41 [(2,p 0xf9ec59b314916a40b51c992628f34518828c2),(2,p 0xf9ec5992d4916a40b51c992628d2c518828c2),(1,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step14078 : Forces 16 158 13 [1,3,0,0,11,0,8,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 10000 [(481,p 0xf9ec58f6286b125cb41ca92628f34618830c2),(161,p 0xf9ec58c62863125cb41c990628f2c518828c2),(160,p 0xf9ec58c62863125ca41c98e628f2c518828c2),(54,p 0x63184c841c78c628b24318818c2),(374,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step14079 : Forces 16 158 13 [1,3,0,0,11,0,8,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step8448 : Forces 16 158 12 [1,3,0,0,11,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step14073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14074⟩, step14075⟩, True.intro⟩, step14076⟩, True.intro⟩, step14077⟩, True.intro⟩, step14078⟩, True.intro⟩, step14079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14080 : Forces 16 158 13 [1,3,0,0,0,11,8,0,6,0,9,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step14081 : Forces 16 158 13 [1,3,12,0,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step18447 : Forces 16 158 14 [1,3,0,12,0,11,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18448 : Forces 16 158 14 [1,3,13,12,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18449 : Forces 16 158 14 [1,3,0,12,13,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18450 : Forces 16 158 14 [1,3,0,12,0,11,8,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18451 : Forces 16 158 14 [1,3,0,12,0,11,8,0,6,13,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18452 : Forces 16 158 14 [1,3,0,12,0,11,8,0,6,0,9,13,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step14082 : Forces 16 158 13 [1,3,0,12,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18448⟩, True.intro⟩, step18449⟩, True.intro⟩, True.intro⟩, step18450⟩, True.intro⟩, step18451⟩, True.intro⟩, step18452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18453 : Forces 16 158 14 [1,3,0,0,12,11,8,0,6,0,9,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step18454 : Forces 16 158 14 [1,3,13,0,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step18455 : Forces 16 158 14 [1,3,0,13,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18456 : Forces 16 158 14 [1,3,0,0,12,11,8,13,6,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step18457 : Forces 16 158 14 [1,3,0,0,12,11,8,0,6,13,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18458 : Forces 16 158 14 [1,3,0,0,12,11,8,0,6,0,9,13,10,5,2] [] Required := by
  refine collision 4 6 11 13 23 ?_
  decide +kernel

theorem step14083 : Forces 16 158 13 [1,3,0,0,12,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18454⟩, step18455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18456⟩, True.intro⟩, step18457⟩, True.intro⟩, step18458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14084 : Forces 16 158 13 [1,3,0,0,0,11,8,12,6,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(49,p 0xf9ec59f354916a40b51c528c4cf2c518828c2),(50,p 0x7cf62cd98a48b5205a8e4cf2c518828c2),(518,p 0x7cf62cc96a48b5205a8e4cf2c518828c2),(50,p 0x7cf62cc96a48b5205a8e4cf24418820c2),(49,p 0x7cf62cc96a48b520528e44b24418820c2),(642,p 0x3e63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step14085 : Forces 16 158 13 [1,3,0,0,0,11,8,0,6,12,9,0,10,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step14086 : Forces 16 158 13 [1,3,0,0,0,11,8,0,6,0,9,12,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step8449 : Forces 16 158 12 [1,3,0,0,0,11,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step14080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14081⟩, step14082⟩, step14083⟩, True.intro⟩, True.intro⟩, step14084⟩, True.intro⟩, step14085⟩, True.intro⟩, step14086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8450 : Forces 16 158 12 [1,3,0,0,0,0,8,11,6,0,9,0,10,5,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step8451 : Forces 16 158 12 [1,3,0,0,0,0,8,0,6,11,9,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step8452 : Forces 16 158 12 [1,3,0,0,0,0,8,0,6,0,9,11,10,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3875 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step8445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8446⟩, step8447⟩, step8448⟩, step8449⟩, True.intro⟩, step8450⟩, True.intro⟩, step8451⟩, True.intro⟩, step8452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3876 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,0,0,9,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xf9ed61f7cc524b9683954cf34618830c2),(4,p 0xf9ed61f6cc524b94839344f34518828c2),(4,p 0xf9ed6195cb524a9283913cb24418820c2),(2,p 0x1ed697294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3877 : Forces 16 158 11 [1,3,10,0,0,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10003 [(19,p 0x7cf6b0fbe7a9264c41cbaa88e41872083902),(59,p 0x7cf6b0fbe7a9264b41caa678e41872083902),(643,p 0x7cf6b0fb2629254a41c9a268a41852082902),(176,p 0x7cf6b0eb2629254a41c99e68a41852082902),(273,p 0x7cf6b0cb25a9254941c89e58841842082102),(350,p 0x294a1a294a)] ?_
  decide +kernel

theorem step3878 : Forces 16 158 11 [1,3,0,10,0,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x7cf6b0fb662925ca41c9a2394834518828c2),(385,p 0x7cf6b0cae5a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step3879 : Forces 16 158 11 [1,3,0,0,10,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 9999 [(48,p 0x7cf6b0fbe7a9264c41ca9462913c718838c2),(118,p 0x7cf6b0fbe7a9264b41ca94628f3c718838c2),(333,p 0x7cf6b0fb2629254a41c990628f2c518828c2),(285,p 0x7cf6b0fb2629254a41c990628d2c518828c2),(261,p 0x7cf6b0cb25a9254941c88e628b24418820c2),(95,p 0x7cd6b0baa52924c841c78c62891c318818c2),(95,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step8453 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,0,9,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0fbe62925cb41c520c4cf34618830c2),(4,p 0x7cf6b0fb662925ca41c4a0c44f34518828c2),(4,p 0x7cf6b0cae5a9254941c420c3cb24418820c2),(2,p 0x7b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step14087 : Forces 16 158 13 [1,3,11,0,0,10,8,0,6,0,0,9,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587df31492e5a0e29062678c41862083102),(4,p 0x3e7b587db31492e520e25062278c41852082902),(4,p 0x3e7b586572d492a4a0e21061e58841842082102),(2,p 0x3dad2e52942108162108)] ?_
  decide +kernel

theorem step14088 : Forces 16 158 13 [1,3,11,12,0,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x1f3dac3ec98a497290712830f1ca40c51862882942),(527,p 0x3e7b586592d492a4a0e25061e3148),(526,p 0x1f35ac32b94a49321071a2948),(526,p 0x2e5294)] ?_
  decide +kernel

theorem step18459 : Forces 16 158 14 [1,3,11,0,12,10,8,0,6,0,0,9,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3ef98a4972d0714830941478c41862083102),(4,p 0x1f3dac3ed98a497290712830841478c41852082902),(4,p 0xf9ed6195cb524a92838841858841842082102),(2,p 0xf6b4b94a5084202108)] ?_
  decide +kernel

theorem step18460 : Forces 16 158 14 [1,3,11,13,12,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f7cc524b96838a4184a0a),(4,p 0xf9ed61f6cc524b948389418420a),(4,p 0x7cf6b0cae5a9254941c420c),(2,p 0x7b5a5ca5284210)] ?_
  decide +kernel

theorem step18461 : Forces 16 158 14 [1,3,11,0,12,10,8,13,6,0,0,9,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b0fbe62922d4816a38a51878c41862083102),(4,p 0x3e7b587db314916a40a51c78c41852082902),(4,p 0x1f3dac32b96a48a52058841842082102),(2,p 0x7b5a5ca5282108)] ?_
  decide +kernel

theorem step24575 : Forces 16 158 17 [1,3,11,0,12,10,8,0,6,13,0,9,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d0714830941478c41862083102),(4,p 0xf9ed61f356a18b497290712830841478c41852082902),(4,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(2,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step24576 : Forces 16 158 17 [1,3,11,16,12,10,8,0,6,13,0,9,0,5,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step24577 : Forces 16 158 17 [1,3,11,0,12,10,8,16,6,13,0,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step24578 : Forces 16 158 17 [1,3,11,0,12,10,8,0,6,13,16,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf6b07b563daa1ed4992d0716830941478e41872083902),(1,p 0xd6b44210)] ?_
  decide +kernel

theorem step24579 : Forces 16 158 17 [1,3,11,0,12,10,8,0,6,13,0,9,16,5,2] [] Required := by
  refine collision 4 7 11 14 30 ?_
  decide +kernel

theorem step22771 : Forces 16 158 16 [1,3,11,0,12,10,8,0,6,13,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step24575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24577⟩, True.intro⟩, True.intro⟩, step24578⟩, True.intro⟩, step24579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20647 : Forces 16 158 15 [1,3,11,0,12,10,8,0,6,13,0,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step22771
  decide +kernel

theorem step18462 : Forces 16 158 14 [1,3,11,0,12,10,8,0,6,13,0,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20647
  decide +kernel

theorem step18463 : Forces 16 158 14 [1,3,11,0,12,10,8,0,6,0,13,9,0,5,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step18464 : Forces 16 158 14 [1,3,11,0,12,10,8,0,6,0,0,9,13,5,2] [] Required := by
  refine collision 5 7 12 14 18 ?_
  decide +kernel

theorem step14089 : Forces 16 158 13 [1,3,11,0,12,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step18459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18461⟩, True.intro⟩, step18462⟩, step18463⟩, True.intro⟩, step18464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14090 : Forces 16 158 13 [1,3,11,0,0,10,8,12,6,0,0,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step14091 : Forces 16 158 13 [1,3,11,0,0,10,8,0,6,12,0,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step14092 : Forces 16 158 13 [1,3,11,0,0,10,8,0,6,0,12,9,0,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1f3dac1ed59f3d49325a0e2d062678e41872083902),(166,p 0x1f3dac1ed59931492e520e25062678a41852082902),(334,p 0x1f3dac1ed59931492e520e25062278a41852082902),(333,p 0x1f3dac1ed59931492a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step14093 : Forces 16 158 13 [1,3,11,0,0,10,8,0,6,0,0,9,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step8454 : Forces 16 158 12 [1,3,11,0,0,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step14087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14088⟩, step14089⟩, True.intro⟩, True.intro⟩, step14090⟩, True.intro⟩, step14091⟩, step14092⟩, True.intro⟩, step14093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8455 : Forces 16 158 12 [1,3,0,11,0,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0x3e7b587df3d4932620e2d062641483c718838c2),(303,p 0x3e7b587d931492a520e25062239482c518828c2),(151,p 0x3e7b586d931492a4a0e25061e31482c418820c2),(303,p 0x3e7b586d92d492a4a0e21061e31482c418820c2),(152,p 0x3e7b586592d492a4a0e21061e314824418820c2),(151,p 0x3e7b586572d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8456 : Forces 16 158 12 [1,3,0,0,11,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine priced 10005 [(299,p 0x3e7b587df3d49325a0e29061482913c718838c2),(447,p 0x3e7b587d931492a520e250612828f2c518828c2),(150,p 0xf9ed6195ca524990838b1c318818c2),(149,p 0x3e6b585d529491284091c318818c2)] ?_
  decide +kernel

theorem step8457 : Forces 16 158 12 [1,3,0,0,0,10,8,11,6,0,0,9,0,5,2] [] Required := by
  refine priced 9995 [(93,p 0x3e7b587df3d4918a40c51c628c55344718838c2),(281,p 0x3e7b587d9314916a40a51c528c4cf34518828c2),(467,p 0xf9ed61b64b524529044d24418820c2),(467,p 0xf9ed6195cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step8458 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,11,0,9,0,5,2] [] Required := by
  refine priced 10006 [(208,p 0x3e7b587cf5a87ad264b41c520c5513c718838c2),(209,p 0x3e7b587cf5a87ad264b41c520c4cf3c718838c2),(625,p 0x3e7b5864b5a85ad254941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step8459 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,11,9,0,5,2] [] Required := by
  refine priced 9995 [(76,p 0x3e7b583dab3e7a9264c41c5a0c5533c718838c2),(77,p 0x3e7b583dab3662925ca41c4a0c4cf34518828c2),(534,p 0x3e7b583dab3662925ca41c4a0c44f34518828c2),(76,p 0x3e7b583dab3262925ca41c4a0c44d2c418820c2),(229,p 0x3e7b583dab32629254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step8460 : Forces 16 158 12 [1,3,0,0,0,10,8,0,6,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step3880 : Forces 16 158 11 [1,3,0,0,0,10,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step8453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8454⟩, step8455⟩, step8456⟩, True.intro⟩, True.intro⟩, step8457⟩, True.intro⟩, step8458⟩, step8459⟩, True.intro⟩, step8460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3881 : Forces 16 158 11 [1,3,0,0,0,0,8,10,6,0,0,9,0,5,2] [] Required := by
  refine priced 10007 [(84,p 0x7cf6b0fbe7a92314818a3975533c718838c2),(111,p 0x7cf6b0fb662922d4814a3934cf34518828c2),(362,p 0x7cf6b0fb662922d4814a39344f34518828c2),(112,p 0x7cf6b0fb262922d4814a39344d2c418820c2),(501,p 0x3e7b586572d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step3882 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,10,0,9,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x7cf6b0f9eb50f5a4c9683955513c718838c2),(1,p 0x7cf6b0f98b50c5a4a94839344f2c518828c2),(2,p 0x7cf6b0c98b50b5a4a9283913cb24418820c2),(1,p 0x7cf6b0c98b50b5a4a92838f3cb24418820c2)] ?_
  decide +kernel

theorem step3883 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,0,10,9,0,5,2] [] Required := by
  refine priced 10001 [(90,p 0x7cf6b07b567cf524c9883974d13c718838c2),(72,p 0x7cf6b07b566cc524b9683954cf34518828c2),(542,p 0x7cf6b07b566cc524b94839344f34518828c2),(72,p 0x7cf6b07b566cc524b94839344f2c518828c2),(199,p 0x7cf6b07b5664b524a9283933cb24418820c2),(162,p 0x631818c6)] ?_
  decide +kernel

theorem step3884 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,0,0,9,10,5,2] [] Required := by
  refine priced 9999 [(212,p 0x1f7cd524a94839344f34518828c2),(42,p 0x1f6cc524a94839344f34518828c2),(85,p 0x1f6cc524a9483933cf34518828c2),(212,p 0x1f6cc524a9483933cf2c518828c2),(42,p 0x1f64b524a9483933cf24418820c2),(466,p 0x195cb524a9283913cb24418820c2),(551,p 0x195ca524992838f3cb1c318818c2),(127,p 0xa5286962108)] ?_
  decide +kernel

theorem step1537 : Forces 16 158 10 [1,3,0,0,0,0,8,0,6,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step3876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3877⟩, step3878⟩, step3879⟩, step3880⟩, True.intro⟩, step3881⟩, True.intro⟩, step3882⟩, step3883⟩, True.intro⟩, step3884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3885 : Forces 16 158 11 [1,3,0,0,0,0,8,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df7cc524b9683954cf34618830c2),(4,p 0x7df6cc524b94839344f34518828c2),(4,p 0x7d95cb524a9283913cb24418820c2),(2,p 0x657294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3886 : Forces 16 158 11 [1,3,10,0,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 14 14 ?_
  decide +kernel

theorem step8461 : Forces 16 158 12 [1,3,0,10,0,0,8,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41caa6394834618830c2),(4,p 0x3efb662925ca41c9a2394834518828c2),(4,p 0x3ecae5a9254941c89e294824418820c2),(2,p 0xcae529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step8462 : Forces 16 158 12 [1,3,11,10,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 12 14 14 ?_
  decide +kernel

theorem step8463 : Forces 16 158 12 [1,3,0,10,11,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(60,p 0x1f7df3d49325a0e54a31449883c718838c2),(479,p 0x1f7db31492e520e4c8314398834518828c2),(180,p 0x1f7d92d492e520e4c831439882c518828c2),(299,p 0x1f6d92d492a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step8464 : Forces 16 158 12 [1,3,0,10,0,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7df3d492e5a0e2d062641483c718838c2),(2,p 0x1f6d72d492a4a0e21061e314824418820c2),(1,p 0x1f6572d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step8465 : Forces 16 158 12 [1,3,0,10,0,0,8,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 9999 [(256,p 0x1f7d9314916a40b51caa639482c518828c2),(513,p 0x1f7d92d4916a40b51c9a239482c518828c2),(513,p 0xfb2b96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step14094 : Forces 16 158 13 [1,3,0,10,0,0,8,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step14095 : Forces 16 158 13 [1,3,12,10,0,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14096 : Forces 16 158 13 [1,3,0,10,12,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10004 [(167,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(166,p 0xfbe6ad431692e5a0e4c831439882c518828c2),(167,p 0xfbe6ad431692e520e4c831439882c518828c2),(500,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step14097 : Forces 16 158 13 [1,3,0,10,0,12,8,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 51 [(1,p 0xfbe7ad43d692e5a0e2d062641483c718838c2),(2,p 0xfbe62d431692e520e25061e39482c518828c2),(3,p 0xfb25ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step14098 : Forces 16 158 13 [1,3,0,10,0,0,8,12,6,11,0,0,9,5,2] [] Required := by
  refine priced 9996 [(370,p 0xfbe72d4316916b40b59caa641482c518828c2),(1111,p 0x3ec96b50b5a489e294824418820c2),(741,p 0xb5ac294a)] ?_
  decide +kernel

theorem step18465 : Forces 16 158 14 [1,3,0,10,0,0,8,0,6,11,12,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step18466 : Forces 16 158 14 [1,3,13,10,0,0,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18467 : Forces 16 158 14 [1,3,0,10,13,0,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step22772 : Forces 16 158 16 [1,3,0,10,0,13,8,0,6,11,12,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22773 : Forces 16 158 16 [1,3,15,10,0,13,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step22774 : Forces 16 158 16 [1,3,0,10,15,13,8,0,6,11,12,0,9,5,2] [] Required := by
  refine priced 10005 [(111,p 0x3e7b163d8a1ec4972d0716830a4144a083c718838c2),(222,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(111,p 0x3e7b163d8a1ac4972d0716830941442083c718838c2),(223,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step22775 : Forces 16 158 16 [1,3,0,10,0,13,8,15,6,11,12,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step22776 : Forces 16 158 16 [1,3,0,10,0,13,8,0,6,11,12,15,9,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step20648 : Forces 16 158 15 [1,3,0,10,0,13,8,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step22772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22773⟩, True.intro⟩, step22774⟩, True.intro⟩, True.intro⟩, step22775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18468 : Forces 16 158 14 [1,3,0,10,0,13,8,0,6,11,12,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20648
  decide +kernel

theorem step18469 : Forces 16 158 14 [1,3,0,10,0,0,8,13,6,11,12,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0xf9ec58c6289a239482c518828c2),(1,p 0x7cc62c89e294824418820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step18470 : Forces 16 158 14 [1,3,0,10,0,0,8,0,6,11,12,13,9,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step14099 : Forces 16 158 13 [1,3,0,10,0,0,8,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step18465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18466⟩, True.intro⟩, step18467⟩, step18468⟩, True.intro⟩, step18469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14100 : Forces 16 158 13 [1,3,0,10,0,0,8,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x7cd5a862d254a41c99e39482c518828c2),(476,p 0x6cc5a85ad254a41c99e394824418820c2),(477,p 0x6cb5a85ad254941c79e314824418820c2)] ?_
  decide +kernel

theorem step8466 : Forces 16 158 12 [1,3,0,10,0,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step14094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14095⟩, True.intro⟩, step14096⟩, step14097⟩, True.intro⟩, step14098⟩, True.intro⟩, True.intro⟩, step14099⟩, step14100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14101 : Forces 16 158 13 [1,3,0,10,0,0,8,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step14102 : Forces 16 158 13 [1,3,12,10,0,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step14103 : Forces 16 158 13 [1,3,0,10,12,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 10004 [(49,p 0xf9ec59f3d49325a0e5ca31449883c718838c2),(146,p 0xf9ec59f35492e5a0e54931441883c718838c2),(49,p 0xf9ec59b31492e520e4c8314398834518828c2),(732,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step18471 : Forces 16 158 14 [1,3,0,10,0,12,8,0,6,0,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18472 : Forces 16 158 14 [1,3,13,10,0,12,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18473 : Forces 16 158 14 [1,3,0,10,13,12,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x7cf62cf9aa4972d0714830941442083c718838c2),(1,p 0x3e7b166cc524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step18474 : Forces 16 158 14 [1,3,0,10,0,12,8,13,6,0,11,0,9,5,2] [] Required := by
  refine priced 9999 [(339,p 0x7cf62cf9aa48b5205a8e2d462641483c618830c2),(56,p 0x3e7b1664b5245a9029472239482c518828c2),(735,p 0x1f358b2e5a9229481e314824418820c2),(113,p 0xd98c5972d491a294824418820c2)] ?_
  decide +kernel

theorem step22777 : Forces 16 158 16 [1,3,0,10,0,12,8,0,6,13,11,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22778 : Forces 16 158 16 [1,3,15,10,0,12,8,0,6,13,11,0,9,5,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step22779 : Forces 16 158 16 [1,3,0,10,15,12,8,0,6,13,11,0,9,5,2] [] Required := by
  refine priced 10005 [(111,p 0x3e7b163d8a1ec4972d0716830a4144a083c718838c2),(222,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(111,p 0x3e7b163d8a1ac4972d0716830941442083c718838c2),(223,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step22780 : Forces 16 158 16 [1,3,0,10,0,12,8,15,6,13,11,0,9,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3e7b16358a2239482c518828c2),(477,p 0xc630294a1c318818c2)] ?_
  decide +kernel

theorem step22781 : Forces 16 158 16 [1,3,0,10,0,12,8,0,6,13,11,15,9,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step20649 : Forces 16 158 15 [1,3,0,10,0,12,8,0,6,13,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22778⟩, True.intro⟩, step22779⟩, True.intro⟩, True.intro⟩, step22780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18475 : Forces 16 158 14 [1,3,0,10,0,12,8,0,6,13,11,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20649
  decide +kernel

theorem step18476 : Forces 16 158 14 [1,3,0,10,0,12,8,0,6,0,11,13,9,5,2] [] Required := by
  refine priced 10001 [(130,p 0x1f3d49325a0e2d062649483c718838c2),(65,p 0x1f3d49325a0e2d062641483c718838c2),(454,p 0x1931492e520e25061e394834518828c2),(325,p 0x172d492a4a0e25061e314824418820c2),(195,p 0xb94a489420294a1c318818c2)] ?_
  decide +kernel

theorem step14104 : Forces 16 158 13 [1,3,0,10,0,12,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18472⟩, True.intro⟩, step18473⟩, True.intro⟩, True.intro⟩, step18474⟩, True.intro⟩, step18475⟩, True.intro⟩, step18476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14105 : Forces 16 158 13 [1,3,0,10,0,0,8,12,6,0,11,0,9,5,2] [] Required := by
  refine priced 9999 [(256,p 0xf9ec599314916a40b51caa639482c518828c2),(513,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(513,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step18477 : Forces 16 158 14 [1,3,0,10,0,0,8,0,6,12,11,0,9,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step18478 : Forces 16 158 14 [1,3,13,10,0,0,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step18479 : Forces 16 158 14 [1,3,0,10,13,0,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step22782 : Forces 16 158 16 [1,3,0,10,0,13,8,0,6,12,11,0,9,5,2] [15] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step22783 : Forces 16 158 16 [1,3,15,10,0,13,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step22784 : Forces 16 158 16 [1,3,0,10,15,13,8,0,6,12,11,0,9,5,2] [] Required := by
  refine priced 10005 [(111,p 0x3e7b163d8a1ec4972d0716830a4144a083c718838c2),(222,p 0x3e7b163d8a1ec4972d0716830941442083c718838c2),(111,p 0x3e7b163d8a1ac4972d0716830941442083c718838c2),(223,p 0x3e7b163d8a1ac4972d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step22785 : Forces 16 158 16 [1,3,0,10,0,13,8,15,6,12,11,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step22786 : Forces 16 158 16 [1,3,0,10,0,13,8,0,6,12,11,15,9,5,2] [] Required := by
  refine collision 8 11 11 14 29 ?_
  decide +kernel

theorem step20650 : Forces 16 158 15 [1,3,0,10,0,13,8,0,6,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step22782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22783⟩, True.intro⟩, step22784⟩, True.intro⟩, True.intro⟩, step22785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18480 : Forces 16 158 14 [1,3,0,10,0,13,8,0,6,12,11,0,9,5,2] [] Required := by
  refine advance 12 14 ?_ step20650
  decide +kernel

theorem step18481 : Forces 16 158 14 [1,3,0,10,0,0,8,13,6,12,11,0,9,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0xf9ec58c6289a239482c518828c2),(1,p 0x7cc62c89e294824418820c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step18482 : Forces 16 158 14 [1,3,0,10,0,0,8,0,6,12,11,13,9,5,2] [] Required := by
  refine collision 8 11 11 15 29 ?_
  decide +kernel

theorem step14106 : Forces 16 158 13 [1,3,0,10,0,0,8,0,6,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step18477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18478⟩, True.intro⟩, step18479⟩, step18480⟩, True.intro⟩, step18481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14107 : Forces 16 158 13 [1,3,0,10,0,0,8,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step8467 : Forces 16 158 12 [1,3,0,10,0,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step14101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14102⟩, True.intro⟩, step14103⟩, step14104⟩, True.intro⟩, step14105⟩, True.intro⟩, step14106⟩, True.intro⟩, step14107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8468 : Forces 16 158 12 [1,3,0,10,0,0,8,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 10000 [(769,p 0xfb662925ca41c9a2394834518828c2),(385,p 0xcae5a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step3887 : Forces 16 158 11 [1,3,0,10,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step8461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8462⟩, True.intro⟩, step8463⟩, step8464⟩, True.intro⟩, step8465⟩, True.intro⟩, step8466⟩, step8467⟩, step8468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
