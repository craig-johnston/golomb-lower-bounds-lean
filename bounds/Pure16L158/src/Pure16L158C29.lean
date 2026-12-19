import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2607 : Forces 16 158 11 [1,3,0,0,0,0,9,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b9683954cf34618830c2),(4,p 0xfbe7b166cc524b94839344f34518828c2),(4,p 0xfbe63165cb524a9283913cb24418820c2),(2,p 0x3e6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step6083 : Forces 16 158 12 [1,3,10,0,0,0,9,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step6084 : Forces 16 158 12 [1,3,10,11,0,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10003 [(65,p 0x3ef9ec59b31492e5a0e5d320a40e51872883942),(717,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(163,p 0x7df318b2e5a9254941c89e2948),(293,p 0x1f64c62cb96a49321071e294a)] ?_
  decide +kernel

theorem step6085 : Forces 16 158 12 [1,3,10,0,11,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x3ef9ec59931492e520e4c831478a41852082902),(1,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step11411 : Forces 16 158 13 [1,3,10,0,0,11,9,0,7,0,5,0,0,6,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step11412 : Forces 16 158 13 [1,3,10,12,0,11,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62cf9ea4992d0716831320a40e51872883942),(2,p 0x1f7cf62cc98a49729071283111ca40c51852882942),(1,p 0x7df3d8b325a925c941c4a0c3c62902946),(2,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step11413 : Forces 16 158 13 [1,3,10,0,12,11,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(286,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(285,p 0x1f7cf62cd98a4972d0712830941478c41852082902),(286,p 0x1f7cf62cd98a497290712830841478c41852082902)] ?_
  decide +kernel

theorem step11414 : Forces 16 158 13 [1,3,10,0,0,11,9,12,7,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(153,p 0x1f7cf62cf9aa48c5205a8e2d462688e41872083902),(230,p 0x1f7cf62cd98a48b5205a8e29462678c41862083102),(422,p 0x7df3d8b325a922d482268a41842082102),(306,p 0x3ed98c5972d491a48841842082102),(230,p 0xfb263162d4a1a2108)] ?_
  decide +kernel

theorem step11415 : Forces 16 158 13 [1,3,10,0,0,11,9,0,7,12,5,0,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x1f7cf62c7b143d8932620e2d062678e41872083902),(417,p 0x1f7cf62c7b1431892e5a0e29062678c41862083102),(208,p 0x3ec98c59321071648841842082102),(417,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step11416 : Forces 16 158 13 [1,3,10,0,0,11,9,0,7,0,5,12,0,6,2] [] Required := by
  refine priced 400 [(2,p 0x1f3dac1ed59f3d49325a0e2d062678c41862083102),(2,p 0x1f3dac1ed59b3149325a0e29062678c41862083102),(3,p 0x1f3dac1ed59b31492e520e25062678c41852082902),(23,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(3,p 0x1f3dac1ed59931492e520e25062268a41852082902),(7,p 0x1f3dac1ed59931492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step11417 : Forces 16 158 13 [1,3,10,0,0,11,9,0,7,0,5,0,12,6,2] [] Required := by
  refine collision 5 7 12 15 20 ?_
  decide +kernel

theorem step6086 : Forces 16 158 12 [1,3,10,0,0,11,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step11411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11412⟩, step11413⟩, True.intro⟩, True.intro⟩, step11414⟩, True.intro⟩, step11415⟩, True.intro⟩, step11416⟩, step11417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6087 : Forces 16 158 12 [1,3,10,0,0,0,9,11,7,0,5,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x3ef9ec5992d4916a40b51c9a268a41852082902)] ?_
  decide +kernel

theorem step6088 : Forces 16 158 12 [1,3,10,0,0,0,9,0,7,11,5,0,0,6,2] [] Required := by
  refine priced 10001 [(351,p 0x3ef9ec58f6287b1264c41cba678e41872083902),(175,p 0x3ef9ec58d62863125ca41c99e68a41852082902),(527,p 0xfb6631654941c79e58841842082102),(175,p 0xf98c6084207962108),(351,p 0xd6b4294a)] ?_
  decide +kernel

theorem step6089 : Forces 16 158 12 [1,3,10,0,0,0,9,0,7,0,5,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b583dab3262925ca41c99e68a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step6090 : Forces 16 158 12 [1,3,10,0,0,0,9,0,7,0,5,0,11,6,2] [] Required := by
  refine priced 11 [(1,p 0x1f3d8b325a925c941c99e68a41852082902),(1,p 0x64c62cb96a49321071e6922106),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step2608 : Forces 16 158 11 [1,3,10,0,0,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step6083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6084⟩, step6085⟩, step6086⟩, True.intro⟩, step6087⟩, True.intro⟩, step6088⟩, True.intro⟩, step6089⟩, step6090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2609 : Forces 16 158 11 [1,3,0,10,0,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(63,p 0x7df3d8b3e6a925cb41cba641483c718838c2),(437,p 0x7df3d8b3662925cb41c9a2394834518828c2),(21,p 0x7df3d8b3662925cb41c99e394834518828c2),(229,p 0x7df3d8b3662925ca41c99e394834518828c2),(104,p 0x7df3d8b325a925ca41c99e39482c518828c2),(208,p 0x7db318b2e5a924c941c89a294824418820c2),(521,p 0xd6b4318c)] ?_
  decide +kernel

theorem step2610 : Forces 16 158 11 [1,3,0,0,10,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(286,p 0x7df3d8b3e6a925cb41ca92628f3c618830c2),(285,p 0x7df3d8b3662925cb41c992628f34518828c2),(286,p 0x7df3d8b3262925ca41c990628f2c518828c2),(857,p 0xd6b418c6)] ?_
  decide +kernel

theorem step6091 : Forces 16 158 12 [1,3,0,0,0,10,9,0,7,0,5,0,0,6,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x7df3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x7df318b2e5a9254941c420c3cb24418820c2),(2,p 0xf98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11418 : Forces 16 158 13 [1,3,11,0,0,10,9,0,7,0,5,0,0,6,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step11419 : Forces 16 158 13 [1,3,11,12,0,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 50 [(1,p 0x1f7cf62cf9ea4992d0716831320a40e51872883942),(2,p 0x1f7cf62cc98a49729071283111ca40c51852882942),(1,p 0x7df3d8b325a925c941c4a0c3c62902946),(2,p 0x7d9318b2e52924c841c314a)] ?_
  decide +kernel

theorem step11420 : Forces 16 158 13 [1,3,11,0,12,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(286,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(285,p 0x1f7cf62cd98a4972d0712830941478c41852082902),(286,p 0x1f7cf62cd98a497290712830841478c41852082902)] ?_
  decide +kernel

theorem step11421 : Forces 16 158 13 [1,3,11,0,0,10,9,12,7,0,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step11422 : Forces 16 158 13 [1,3,11,0,0,10,9,0,7,12,5,0,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step11423 : Forces 16 158 13 [1,3,11,0,0,10,9,0,7,0,5,12,0,6,2] [] Required := by
  refine priced 400 [(2,p 0x1f3dac1ed59f3d49325a0e2d062678c41862083102),(2,p 0x1f3dac1ed59b3149325a0e29062678c41862083102),(3,p 0x1f3dac1ed59b31492e520e25062678c41852082902),(23,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(3,p 0x1f3dac1ed59931492e520e25062268a41852082902),(7,p 0x1f3dac1ed59931492a4a0e25061e58841842082102)] ?_
  decide +kernel

theorem step16956 : Forces 16 158 14 [1,3,11,0,0,10,9,0,7,0,5,0,12,6,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e29062678c41862083102),(4,p 0xf9ec59b31492e520e25062278c41852082902),(4,p 0xf98c5972d492a4a0e21061e58841842082102),(2,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step16957 : Forces 16 158 14 [1,3,11,13,0,10,9,0,7,0,5,0,12,6,2] [] Required := by
  refine priced 13 [(1,p 0x7cf62cc98a497290712830f1ca40c51852882942),(1,p 0x6cc62cb96a49325071a2948)] ?_
  decide +kernel

theorem step16958 : Forces 16 158 14 [1,3,11,0,13,10,9,0,7,0,5,0,12,6,2] [] Required := by
  refine priced 9999 [(205,p 0x7cf62cf9ea4992d0716830941488e41872083902),(69,p 0x7cf62cd98a4972d0712830941478c41862083102),(548,p 0x7cf62cc98a497290712830841478a41852082902),(137,p 0x19318b2e52924c841c2108)] ?_
  decide +kernel

theorem step16959 : Forces 16 158 14 [1,3,11,0,0,10,9,13,7,0,5,0,12,6,2] [] Required := by
  refine collision 7 9 12 15 20 ?_
  decide +kernel

theorem step16960 : Forces 16 158 14 [1,3,11,0,0,10,9,0,7,13,5,0,12,6,2] [] Required := by
  refine collision 8 10 12 15 20 ?_
  decide +kernel

theorem step16961 : Forces 16 158 14 [1,3,11,0,0,10,9,0,7,0,5,13,12,6,2] [] Required := by
  refine collision 10 12 12 14 18 ?_
  decide +kernel

theorem step11424 : Forces 16 158 13 [1,3,11,0,0,10,9,0,7,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step16956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16957⟩, step16958⟩, True.intro⟩, True.intro⟩, step16959⟩, True.intro⟩, step16960⟩, True.intro⟩, step16961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6092 : Forces 16 158 12 [1,3,11,0,0,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step11418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11419⟩, step11420⟩, True.intro⟩, True.intro⟩, step11421⟩, True.intro⟩, step11422⟩, True.intro⟩, step11423⟩, step11424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6093 : Forces 16 158 12 [1,3,0,11,0,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10004 [(159,p 0x3ef9ec59f3d49325a0e2d062649483c718838c2),(635,p 0x3ef9ec59931492e520e25061e39482c518828c2),(317,p 0x3ed98c5972d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step6094 : Forces 16 158 12 [1,3,0,0,11,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(176,p 0x3ef9ec59f3d4932620e2d061482913c718838c2),(59,p 0x3ef9ec59b31492e5a0e290612828f34618830c2),(205,p 0x3ef9ec59b31492e520e250612828f34518828c2),(117,p 0x3ef9ec59b31492e520e250610828f34518828c2),(59,p 0x3ef9ec59931492e520e250610828f34518828c2),(205,p 0x3ef9ec59931492e520e250610828f2c518828c2),(997,p 0xd6b418c6)] ?_
  decide +kernel

theorem step6095 : Forces 16 158 12 [1,3,0,0,0,10,9,11,7,0,5,0,0,6,2] [] Required := by
  refine priced 10007 [(313,p 0x3ef9ec59f354918a40b51c5a8c4d13c718838c2),(312,p 0xfbe7b1664b5245a9044d2c418820c2),(313,p 0xfbe6b165cb52452903cd24418820c2),(312,p 0x7d9318b2e529234924318818c2)] ?_
  decide +kernel

theorem step6096 : Forces 16 158 12 [1,3,0,0,0,10,9,0,7,11,5,0,0,6,2] [] Required := by
  refine priced 294 [(1,p 0x3ef9ec58f6287b1264c41c5a0c4cf3c718838c2),(15,p 0x3ef9ec58f62863125cb41c520c4cf34618830c2),(6,p 0x3ef9ec58d62863125cb41c520c3cf2c518828c2),(2,p 0x7d9318b26420e2c924418820c2),(11,p 0x7cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step6097 : Forces 16 158 12 [1,3,0,0,0,10,9,0,7,0,5,11,0,6,2] [] Required := by
  refine priced 10005 [(22,p 0x3e7b583dab3e7a9264c41c5a0c5533c718838c2),(86,p 0x3e7b583dab3662925ca41c4a0c4cf34518828c2),(673,p 0x3e7b583dab3662925ca41c4a0c44f34518828c2),(87,p 0x3e7b583dab3662925ca41c4a0c44d2c418820c2),(43,p 0x3e7b583dab36629254a41c4a0c3cb24418820c2),(87,p 0x3e7b583dab32629254a41c4a0c3cb24418820c2)] ?_
  decide +kernel

theorem step6098 : Forces 16 158 12 [1,3,0,0,0,10,9,0,7,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 12 15 19 ?_
  decide +kernel

theorem step2611 : Forces 16 158 11 [1,3,0,0,0,10,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step6091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6092⟩, step6093⟩, step6094⟩, True.intro⟩, True.intro⟩, step6095⟩, True.intro⟩, step6096⟩, True.intro⟩, step6097⟩, step6098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2612 : Forces 16 158 11 [1,3,0,0,0,0,9,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 10003 [(127,p 0x7df3d8b366292314816a3954cf2c518828c2),(63,p 0x7df3d8b3262922d4816a3934cf2c518828c2),(350,p 0x7df3d8b325a922d4816a3934cf2c518828c2),(127,p 0x7df3d8b325a922d4816a3934cd2c518828c2),(63,p 0x7df398b325a922d4816a39344b2c518828c2),(32,p 0x3ef98c5972d4914a4133cb24418820c2),(508,p 0x3ef98c5972d4914a4113cb24418820c2),(32,p 0x3ed98c5972d4914a4113cb24418820c2)] ?_
  decide +kernel

theorem step2613 : Forces 16 158 11 [1,3,0,0,0,0,9,0,7,10,5,0,0,6,2] [] Required := by
  refine priced 909 [(34,p 0x7df3d8b1ec50e624c9683974d13c718838c2),(28,p 0x7df3d8b1ac50c624b9683933cd2c518828c2),(10,p 0x1f64c62c992838f34b24418820c2),(8,p 0x1f64c62c990838f2c91c318818c2),(21,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2614 : Forces 16 158 11 [1,3,0,0,0,0,9,0,7,0,5,10,0,6,2] [] Required := by
  refine priced 10001 [(54,p 0x7cf6b07b567cf524d9883975513c718838c2),(70,p 0x7cf6b07b566cc524b9483934cf34518828c2),(643,p 0x7cf6b07b566cc524b94839344f34518828c2),(70,p 0x7cf6b07b566cc524a94839344b24418820c2),(7,p 0x7cf6b07b566cc524a9283933cb24418820c2),(70,p 0x7cf6b07b5664c524a9283933cb24418820c2),(101,p 0x3e7b585cb524a9283913cb24418820c2)] ?_
  decide +kernel

theorem step6099 : Forces 16 158 12 [1,3,0,0,0,0,9,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step11425 : Forces 16 158 13 [1,3,11,0,0,0,9,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa678c41862083102),(4,p 0x1f3d8b3662925ca41c9a278c41852082902),(4,p 0x1f318b2e5a9254941c89e58841842082102),(2,p 0x318c14a5084206962108)] ?_
  decide +kernel

theorem step11426 : Forces 16 158 13 [1,3,11,12,0,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 16 [(1,p 0xf9ec59931492e520e4cf18a40a51852882942),(1,p 0x1f318b2e5a924c941c79e2948),(1,p 0x318c2a529225081e294a),(1,p 0x529421081a294a),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step16962 : Forces 16 158 14 [1,3,11,0,12,0,9,0,7,0,5,0,10,6,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step16963 : Forces 16 158 14 [1,3,11,13,12,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10000 [(556,p 0xf9ec59931492e520e4c73143988),(555,p 0xf9ec5972d492e520e4c73143988),(1111,p 0xa528318c)] ?_
  decide +kernel

theorem step25397 : Forces 16 158 18 [1,3,11,0,12,13,9,0,7,0,5,0,10,6,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step25398 : Forces 16 158 18 [1,3,11,17,12,13,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10000 [(714,p 0x3e7b166cc524b948389418420a),(715,p 0xd98c5972d49264a0e)] ?_
  decide +kernel

theorem step25399 : Forces 16 158 18 [1,3,11,0,12,13,9,17,7,0,5,0,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62cc96a48b52068a41852082902),(2,p 0x5294)] ?_
  decide +kernel

theorem step25400 : Forces 16 158 18 [1,3,11,0,12,13,9,0,7,17,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step25401 : Forces 16 158 18 [1,3,11,0,12,13,9,0,7,0,5,17,10,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step23570 : Forces 16 158 17 [1,3,11,0,12,13,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step25397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25399⟩, True.intro⟩, step25400⟩, True.intro⟩, step25401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21697 : Forces 16 158 16 [1,3,11,0,12,13,9,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 12 14 ?_ step23570
  decide +kernel

theorem step19779 : Forces 16 158 15 [1,3,11,0,12,13,9,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 0 3 ?_ step21697
  decide +kernel

theorem step16964 : Forces 16 158 14 [1,3,11,0,12,13,9,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 1 3 ?_ step19779
  decide +kernel

theorem step16965 : Forces 16 158 14 [1,3,11,0,12,0,9,13,7,0,5,0,10,6,2] [] Required := by
  refine priced 99 [(1,p 0x7cf62cf9ea48b5205a8e54931478e41862083102),(8,p 0x7cf62cc98a48b520528e4c831478a41852082902),(3,p 0xc630a94a4873182108),(2,p 0xa94a4863182108),(3,p 0x318c)] ?_
  decide +kernel

theorem step16966 : Forces 16 158 14 [1,3,11,0,12,0,9,0,7,13,5,0,10,6,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step16967 : Forces 16 158 14 [1,3,11,0,12,0,9,0,7,0,5,13,10,6,2] [] Required := by
  refine collision 10 12 12 15 18 ?_
  decide +kernel

theorem step11427 : Forces 16 158 13 [1,3,11,0,12,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step16962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16963⟩, True.intro⟩, step16964⟩, True.intro⟩, step16965⟩, True.intro⟩, step16966⟩, True.intro⟩, step16967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16968 : Forces 16 158 14 [1,3,11,0,0,12,9,0,7,0,5,0,10,6,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e29062678c41862083102),(4,p 0xf9ec59b31492e520e25062278c41852082902),(4,p 0xf98c5972d492a4a0e21061e58841842082102),(2,p 0xc63052942108162108)] ?_
  decide +kernel

theorem step16969 : Forces 16 158 14 [1,3,11,13,0,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 13 [(1,p 0x7cf62cc98a497290712830f1ca40c51852882942),(1,p 0x6cc62cb96a49325071a2948)] ?_
  decide +kernel

theorem step25402 : Forces 16 158 18 [1,3,11,0,13,12,9,0,7,0,5,0,10,6,2] [17] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step25403 : Forces 16 158 18 [1,3,11,17,13,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10000 [(714,p 0x3e7b166cc524b948389418420a),(715,p 0xd98c5972d49264a0e)] ?_
  decide +kernel

theorem step25404 : Forces 16 158 18 [1,3,11,0,13,12,9,17,7,0,5,0,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x7cf62cc96a48b52068a41852082902),(1,p 0x3263165ca5242108),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step25405 : Forces 16 158 18 [1,3,11,0,13,12,9,0,7,17,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x18c6084202108)] ?_
  decide +kernel

theorem step25406 : Forces 16 158 18 [1,3,11,0,13,12,9,0,7,0,5,17,10,6,2] [] Required := by
  refine priced 118 [(4,p 0xf98a4972d0714830941478c41862083102),(4,p 0xd98a497290712830841478c41852082902),(4,p 0x5cb524a92838841858841842082102),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step23571 : Forces 16 158 17 [1,3,11,0,13,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step25402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25404⟩, True.intro⟩, step25405⟩, True.intro⟩, step25406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21698 : Forces 16 158 16 [1,3,11,0,13,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 12 14 ?_ step23571
  decide +kernel

theorem step19780 : Forces 16 158 15 [1,3,11,0,13,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 0 3 ?_ step21698
  decide +kernel

theorem step16970 : Forces 16 158 14 [1,3,11,0,13,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine advance 1 3 ?_ step19780
  decide +kernel

theorem step16971 : Forces 16 158 14 [1,3,11,0,0,12,9,13,7,0,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x6318294a162108)] ?_
  decide +kernel

theorem step16972 : Forces 16 158 14 [1,3,11,0,0,12,9,0,7,13,5,0,10,6,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step16973 : Forces 16 158 14 [1,3,11,0,0,12,9,0,7,0,5,13,10,6,2] [] Required := by
  refine collision 10 12 12 15 18 ?_
  decide +kernel

theorem step11428 : Forces 16 158 13 [1,3,11,0,0,12,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step16968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16969⟩, step16970⟩, True.intro⟩, True.intro⟩, step16971⟩, True.intro⟩, step16972⟩, True.intro⟩, step16973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11429 : Forces 16 158 13 [1,3,11,0,0,0,9,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 16 [(1,p 0xf9ec599314916a40a51c99e68a41852082902),(1,p 0x3e63165cb52479e58841842082102),(1,p 0x631854a5247962108),(1,p 0xa5286962108),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step11430 : Forces 16 158 13 [1,3,11,0,0,0,9,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 16 [(1,p 0xf9ec58c62863125ca41c99e68a41852082902),(1,p 0x3e63164c941c79e58841842082102),(1,p 0x18c6094207962108),(1,p 0x84206962108),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step11431 : Forces 16 158 13 [1,3,11,0,0,0,9,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa678c41862083102),(4,p 0x3662925ca41c9a278c41852082902),(4,p 0x2e5a9254941c89e58841842082102),(2,p 0x14a5084206962108)] ?_
  decide +kernel

theorem step6100 : Forces 16 158 12 [1,3,11,0,0,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step11425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step11426⟩, step11427⟩, step11428⟩, True.intro⟩, step11429⟩, True.intro⟩, step11430⟩, True.intro⟩, step11431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6101 : Forces 16 158 12 [1,3,0,11,0,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 9998 [(107,p 0x1f3d8b3e7a925cb41cba641483c718838c2),(197,p 0x1f3d8b3662925cb41c9a2394834518828c2),(53,p 0x1f3d8b3662925cb41c9a239482c518828c2),(197,p 0x1f3d8b3662925ca41c9a239482c518828c2),(35,p 0x1f3d8b325a925ca41c9a239482c518828c2),(250,p 0x1f3d8b325a925ca41c99e39482c518828c2),(268,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step6102 : Forces 16 158 12 [1,3,0,0,11,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 34 [(1,p 0x1f3d8b3a6a925cb41c992628f34618830c2),(2,p 0x1f3d8b3262925ca41c990628f2c518828c2),(1,p 0xc630b94a48942078c62891c318818c2)] ?_
  decide +kernel

theorem step11432 : Forces 16 158 13 [1,3,0,0,0,11,9,0,7,0,5,0,10,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11433 : Forces 16 158 13 [1,3,12,0,0,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step11434 : Forces 16 158 13 [1,3,0,12,0,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10002 [(188,p 0xf9ec59f3d49325a0e2d062649483c718838c2),(328,p 0xf9ec59931492e520e25061e39482c518828c2),(282,p 0xf9ec5992d492e520e25061e39482c518828c2),(47,p 0xf9ac5972d492e4a0e25061e314824418820c2),(235,p 0x6cc62cb96a49325071a294824418820c2)] ?_
  decide +kernel

theorem step11435 : Forces 16 158 13 [1,3,0,0,12,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 23 [(1,p 0xf9ec59d35492e5a0e290612828f34618830c2),(1,p 0xf9ec59931492e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step11436 : Forces 16 158 13 [1,3,0,0,0,11,9,12,7,0,5,0,10,6,2] [] Required := by
  refine priced 9998 [(119,p 0xf9ec59f354916a40b51c5a8c4d13c618830c2),(357,p 0xf9ec59b314916a40b51c528c4cf34618830c2),(417,p 0x3e7b1664b5245a903cd2c418820c2),(59,p 0x3e6b165cb52452903cd24418820c2),(298,p 0xc6305a942c91c318818c2)] ?_
  decide +kernel

theorem step11437 : Forces 16 158 13 [1,3,0,0,0,11,9,0,7,12,5,0,10,6,2] [] Required := by
  refine priced 1000000 [(12579,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(47169,p 0xf9ec58d62863125cb41c4a0c44f34518828c2),(9434,p 0x7cf62c63145ca41c4a0c44f2c518828c2),(18868,p 0x7cf62c631454941c4a0c3cd2c418820c2),(6290,p 0x19318b26420e3491c318818c2),(34591,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step11438 : Forces 16 158 13 [1,3,0,0,0,11,9,0,7,0,5,12,10,6,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step6103 : Forces 16 158 12 [1,3,0,0,0,11,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step11432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11433⟩, step11434⟩, step11435⟩, True.intro⟩, True.intro⟩, step11436⟩, True.intro⟩, step11437⟩, True.intro⟩, step11438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6104 : Forces 16 158 12 [1,3,0,0,0,0,9,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step6105 : Forces 16 158 12 [1,3,0,0,0,0,9,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step6106 : Forces 16 158 12 [1,3,0,0,0,0,9,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 10 12 12 14 16 ?_
  decide +kernel

theorem step2615 : Forces 16 158 11 [1,3,0,0,0,0,9,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step6099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6100⟩, step6101⟩, step6102⟩, step6103⟩, True.intro⟩, step6104⟩, True.intro⟩, step6105⟩, True.intro⟩, step6106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1170 : Forces 16 158 10 [1,3,0,0,0,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step2607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2608⟩, step2609⟩, step2610⟩, step2611⟩, True.intro⟩, step2612⟩, True.intro⟩, step2613⟩, True.intro⟩, step2614⟩, step2615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1171 : Forces 16 158 10 [1,3,0,0,0,0,0,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 10006 [(125,p 0xfbe7b167cd52462905d74cf34618830c2),(63,p 0xfbe7b167cc5245a905d74cf34618830c2),(62,p 0xfbe7b167cc5245a905d54cf34618830c2),(63,p 0xfbe7b166cc5245a905d54cf34618830c2),(125,p 0xfbe7b1664b5245a905d34cf2c518828c2),(500,p 0xfbe7b1664b5245a905533cd2c518828c2),(187,p 0x7cc63052943cd2c91c318818c2),(62,p 0x1ad68f34529418c6)] ?_
  decide +kernel

theorem step1172 : Forces 16 158 10 [1,3,0,0,0,0,0,0,7,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0xfbe7b163d8a18c4975d544f34618830c2),(185,p 0xf98c61544d2c91c318818c2),(185,p 0xf98c6113cd2c91c318818c2)] ?_
  decide +kernel

theorem step1173 : Forces 16 158 10 [1,3,0,0,0,0,0,0,7,0,5,9,0,6,2] [] Required := by
  refine priced 10000 [(76,p 0xf9ed60f6acf98a4975534cf34518828c2),(764,p 0xf9ed60f6acd98a49755344f34518828c2),(76,p 0xf9ed60f6acd98a49755344b24418820c2),(76,p 0xf9ed60f6acc98a4974d33cb24418820c2),(77,p 0x294a1e318c1c318818c2)] ?_
  decide +kernel

theorem step2616 : Forces 16 158 11 [1,3,0,0,0,0,0,0,7,0,5,0,9,6,2] [10] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4975d54cf34618830c2),(4,p 0x7cf62cd98a49755344f34518828c2),(4,p 0x7cc62cb96a4954d13cb24418820c2),(2,p 0x318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step2617 : Forces 16 158 11 [1,3,10,0,0,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 9999 [(233,p 0x3e7b167cc524bae9a678c41862083102),(116,p 0x3e7b166cc524bae9a278c41852082902),(232,p 0x3e7b166cc524baa9a278c41852082902),(349,p 0x3e7b1664b524ba699e68a41842082102),(233,p 0xb52889e7962108),(465,p 0xa52889e6962108),(116,p 0x2279a294a)] ?_
  decide +kernel

theorem step2618 : Forces 16 158 11 [1,3,0,10,0,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10002 [(182,p 0x3e7b167cf524caeba641483c618830c2),(727,p 0x3e7b1664b524baa99e39482c518828c2),(182,p 0x6b185cb5249a279a294824418820c2)] ?_
  decide +kernel

theorem step2619 : Forces 16 158 11 [1,3,0,0,10,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10001 [(360,p 0x3e7b167cd524baea92628f34618830c2),(36,p 0x3e7b166cc524bae992628f34618830c2),(108,p 0x3e7b166cc524bae992628f34518828c2),(72,p 0x3e7b166cc524baa990628f34518828c2),(287,p 0x3e7b1664b524ba6990628d2c518828c2),(288,p 0x294a2278c63091c318818c2)] ?_
  decide +kernel

theorem step6107 : Forces 16 158 12 [1,3,0,0,0,10,0,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524bae51cc4cf34618830c2),(4,p 0x3e7b166cc524baa49cc44f34518828c2),(4,p 0x3e63165cb524aa641cc3cb24418820c2),(2,p 0x6318294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step6108 : Forces 16 158 12 [1,3,11,0,0,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6109 : Forces 16 158 12 [1,3,0,11,0,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(26,p 0x1f3d8b3e7a926572ce62649483c718838c2),(88,p 0x1f3d8b3e6a925d728e626394834618830c2),(175,p 0x1f3d8b3662925d728e626394834618830c2),(577,p 0x1f3d8b3262925d524e61e39482c518828c2),(53,p 0x1b318b2e5a9255320e61a294824418820c2),(157,p 0x1b318b2e5a924d31ce61a294824418820c2)] ?_
  decide +kernel

theorem step6110 : Forces 16 158 12 [1,3,0,0,11,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 98 [(2,p 0x1f3d8b3e6a925d728e612728f34618830c2),(1,p 0x1f3d8b3662925d524e612728f34618830c2),(3,p 0x1f3d8b3662925d524e612728f34518828c2),(2,p 0x1f3d8b3662925d524e610728f34518828c2),(4,p 0x18c61529492678e73091c318818c2)] ?_
  decide +kernel

theorem step11439 : Forces 16 158 13 [1,3,0,0,0,10,11,0,7,0,5,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11440 : Forces 16 158 13 [1,3,12,0,0,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11441 : Forces 16 158 13 [1,3,0,12,0,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10002 [(108,p 0xf9ec59f3d49325a0e2d062641483c718838c2),(322,p 0xf9ec59b31492e5a0e250622394834518828c2),(54,p 0xf9ec59b31492e520e25061e39482c518828c2),(376,p 0xf9ec5992d492e520e25061e39482c518828c2),(215,p 0x6cc62cb96a49325071a294824418820c2)] ?_
  decide +kernel

theorem step11442 : Forces 16 158 13 [1,3,0,0,12,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10001 [(116,p 0xf9ec59f35492e5a0e290612828f34618830c2),(233,p 0xf9ec59b31492e5a0e250612828f34618830c2),(465,p 0xf9ec59b31492e520e250610828f34518828c2),(349,p 0x3263165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step11443 : Forces 16 158 13 [1,3,0,0,0,10,11,12,7,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(119,p 0xf9ec59f354916a40b51c5a8c4d13c618830c2),(357,p 0xf9ec59b314916a40b51c528c4cf34618830c2),(417,p 0x3e7b1664b5245a903cd2c418820c2),(59,p 0x3e6b165cb52452903cd24418820c2),(298,p 0xc6305a942c91c318818c2)] ?_
  decide +kernel

theorem step11444 : Forces 16 158 13 [1,3,0,0,0,10,11,0,7,12,5,0,9,6,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step11445 : Forces 16 158 13 [1,3,0,0,0,10,11,0,7,0,5,12,9,6,2] [] Required := by
  refine collision 10 12 12 15 17 ?_
  decide +kernel

theorem step6111 : Forces 16 158 12 [1,3,0,0,0,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step11439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11440⟩, step11441⟩, step11442⟩, True.intro⟩, True.intro⟩, step11443⟩, True.intro⟩, step11444⟩, True.intro⟩, step11445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6112 : Forces 16 158 12 [1,3,0,0,0,10,0,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 10002 [(77,p 0x1f3d8b3e6a9231482e59cc4cf34618830c2),(179,p 0x1f3d8b3662922d482e51cc4cf34618830c2),(511,p 0x1f3d8b3262922d482a49cc44d2c518828c2),(77,p 0x1f3d8b325a922d482a49cc3cd2c518828c2),(179,p 0x1f358b2e5a922d482649cc3cd2c418820c2),(128,p 0x54a52439ce2c91c318818c2)] ?_
  decide +kernel

theorem step6113 : Forces 16 158 12 [1,3,0,0,0,10,0,0,7,11,5,0,9,6,2] [] Required := by
  refine priced 10000 [(678,p 0x1f3d8b1ec50c624bae51cc4cf34618830c2),(339,p 0x6cc62c9a239cc2c924318818c2),(169,p 0x318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step6114 : Forces 16 158 12 [1,3,0,0,0,10,0,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524bae51cc4cf34618830c2),(4,p 0x6cc524baa49cc44f34518828c2),(4,p 0x5cb524aa641cc3cb24418820c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step2620 : Forces 16 158 11 [1,3,0,0,0,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step6107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6108⟩, step6109⟩, step6110⟩, True.intro⟩, step6111⟩, step6112⟩, True.intro⟩, step6113⟩, True.intro⟩, step6114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6115 : Forces 16 158 12 [1,3,0,0,0,0,10,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step6116 : Forces 16 158 12 [1,3,11,0,0,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step6117 : Forces 16 158 12 [1,3,0,11,0,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(107,p 0x1f3d8b3e7a925cb41cba641483c718838c2),(197,p 0x1f3d8b3662925cb41c9a2394834518828c2),(53,p 0x1f3d8b3662925cb41c9a239482c518828c2),(197,p 0x1f3d8b3662925ca41c9a239482c518828c2),(35,p 0x1f3d8b325a925ca41c9a239482c518828c2),(250,p 0x1f3d8b325a925ca41c99e39482c518828c2),(268,p 0x1b318b2e5a924c941c79a294824418820c2)] ?_
  decide +kernel

theorem step6118 : Forces 16 158 12 [1,3,0,0,11,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 9999 [(567,p 0x1f3d8b3a6a925cb41c992628f34618830c2),(284,p 0x1f3d8b325a925ca41c990628d2c518828c2),(71,p 0x318c2e52924c841c78c62891c318818c2),(142,p 0x14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step11446 : Forces 16 158 13 [1,3,0,0,0,11,10,0,7,0,5,0,9,6,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step11447 : Forces 16 158 13 [1,3,12,0,0,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step11448 : Forces 16 158 13 [1,3,0,12,0,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10002 [(108,p 0xf9ec59f3d49325a0e2d062641483c718838c2),(322,p 0xf9ec59b31492e5a0e250622394834518828c2),(54,p 0xf9ec59b31492e520e25061e39482c518828c2),(376,p 0xf9ec5992d492e520e25061e39482c518828c2),(215,p 0x6cc62cb96a49325071a294824418820c2)] ?_
  decide +kernel

theorem step16974 : Forces 16 158 14 [1,3,0,0,12,11,10,0,7,0,5,0,9,6,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step16975 : Forces 16 158 14 [1,3,13,0,12,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step16976 : Forces 16 158 14 [1,3,0,13,12,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10003 [(115,p 0x7cf62cf98a4972d0714830941442083c718838c2),(115,p 0x3e7b167cc524b96838a4184a0a34618830c2),(115,p 0x3e7b166cc524b96838a4184a0a34618830c2),(517,p 0x3e7b166cc524b948389418420a34518828c2),(58,p 0x18c6172d49264a0e24418820c2)] ?_
  decide +kernel

theorem step16977 : Forces 16 158 14 [1,3,0,0,12,11,10,13,7,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step16978 : Forces 16 158 14 [1,3,0,0,12,11,10,0,7,13,5,0,9,6,2] [] Required := by
  refine priced 10004 [(345,p 0x7cf62c7b1431892e5a0e290612828f34618830c2),(115,p 0x7cf62c7b1431892e5a0e250612828f34518828c2),(345,p 0x7cf62c6b1431892e520e250610828f34518828c2),(229,p 0xc630990838b1c318818c2)] ?_
  decide +kernel

theorem step16979 : Forces 16 158 14 [1,3,0,0,12,11,10,0,7,0,5,13,9,6,2] [] Required := by
  refine collision 4 7 10 14 33 ?_
  decide +kernel

theorem step11449 : Forces 16 158 13 [1,3,0,0,12,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step16974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16975⟩, step16976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step16977⟩, True.intro⟩, step16978⟩, True.intro⟩, step16979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11450 : Forces 16 158 13 [1,3,0,0,0,11,10,12,7,0,5,0,9,6,2] [] Required := by
  refine priced 9998 [(119,p 0xf9ec59f354916a40b51c5a8c4d13c618830c2),(357,p 0xf9ec59b314916a40b51c528c4cf34618830c2),(417,p 0x3e7b1664b5245a903cd2c418820c2),(59,p 0x3e6b165cb52452903cd24418820c2),(298,p 0xc6305a942c91c318818c2)] ?_
  decide +kernel

theorem step11451 : Forces 16 158 13 [1,3,0,0,0,11,10,0,7,12,5,0,9,6,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step11452 : Forces 16 158 13 [1,3,0,0,0,11,10,0,7,0,5,12,9,6,2] [] Required := by
  refine collision 10 12 12 15 17 ?_
  decide +kernel

theorem step6119 : Forces 16 158 12 [1,3,0,0,0,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step11446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11447⟩, step11448⟩, step11449⟩, True.intro⟩, True.intro⟩, step11450⟩, True.intro⟩, step11451⟩, True.intro⟩, step11452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6120 : Forces 16 158 12 [1,3,0,0,0,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 10002 [(156,p 0x1f3d8b3662922d4816a39344f2c518828c2),(729,p 0x1f3d8b325a922d4816a39344f2c518828c2),(157,p 0x1f3d8b325a922d4814a39344b24418820c2),(52,p 0xc630b94a48d2c91c318818c2),(260,p 0x318c14a50d2c91c318818c2),(52,p 0x14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step6121 : Forces 16 158 12 [1,3,0,0,0,0,10,0,7,11,5,0,9,6,2] [] Required := by
  refine priced 9998 [(142,p 0x1f3d8b1ec50f624b9683974d13c718838c2),(425,p 0x1f3d8b1ec50d624b96839544f34518828c2),(71,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(993,p 0xc630890838f2c91c318818c2),(1064,p 0x162108)] ?_
  decide +kernel

theorem step6122 : Forces 16 158 12 [1,3,0,0,0,0,10,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step2621 : Forces 16 158 11 [1,3,0,0,0,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step6115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6116⟩, step6117⟩, step6118⟩, step6119⟩, True.intro⟩, step6120⟩, True.intro⟩, step6121⟩, True.intro⟩, step6122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2622 : Forces 16 158 11 [1,3,0,0,0,0,0,10,7,0,5,0,9,6,2] [] Required := by
  refine collision 7 9 12 15 17 ?_
  decide +kernel

theorem step2623 : Forces 16 158 11 [1,3,0,0,0,0,0,0,7,10,5,0,9,6,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step2624 : Forces 16 158 11 [1,3,0,0,0,0,0,0,7,0,5,10,9,6,2] [] Required := by
  refine collision 10 12 12 14 15 ?_
  decide +kernel

theorem step1174 : Forces 16 158 10 [1,3,0,0,0,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step2616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2617⟩, step2618⟩, step2619⟩, step2620⟩, step2621⟩, step2622⟩, True.intro⟩, step2623⟩, True.intro⟩, step2624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step519 : Forces 16 158 8 [1,3,0,0,0,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 10004 [(90,p 0x1f7cf62c7b146595d74cf34618830c2),(451,p 0x1f7cf62c7b146575d54cf34618830c2),(90,p 0x1f7cf62c7b146575d544f34618830c2),(90,p 0x1f7cf62c7b145d75533cd2c518828c2),(90,p 0x1f64c62c63145d744f2cb24418820c2),(360,p 0x3e63184d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step520 : Forces 16 158 8 [1,3,0,0,0,0,0,0,0,0,5,7,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x1f3dac1ed59f6575554cf34618830c2),(371,p 0x1f3dac1ed59965555344d2c518828c2),(370,p 0xf9ed6195d54d13cb24418820c2)] ?_
  decide +kernel

end Pure16L158
