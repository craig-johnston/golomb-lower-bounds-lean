import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1909 : Forces 16 158 10 [1,6,0,0,0,0,4,0,0,0,8,0,0,3,2] [9] Required := by
  refine priced 118 [(4,p 0x1f7cf62cfb2b9683954cf34618830c2),(4,p 0x1f7cf62cdb2b94839344f34518828c2),(4,p 0x1f7cc62cbaea9283913cb24418820c2),(2,p 0x1f318c2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step5010 : Forces 16 158 11 [1,6,9,0,0,0,4,0,0,0,8,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167d95cb41caa678c41862083102),(4,p 0xfbe7b166d95ca41c9a278c41852082902),(4,p 0xfbe63165d754941c89e58841842082102),(2,p 0xf98c6154c84206962108)] ?_
  decide +kernel

theorem step5011 : Forces 16 158 11 [1,6,9,10,0,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(88,p 0x7df3d8b3edae5a0e5d320a40e51872883942),(620,p 0x7df3d8b36cae520e4d11ca40c51852882942),(354,p 0xfbe63165d754941c89e2948),(177,p 0xf98c61755121071e294a)] ?_
  decide +kernel

theorem step5012 : Forces 16 158 11 [1,6,9,0,10,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(52,p 0x7df3d8b3ecae5a0e54931478e41862083102),(157,p 0x7df3d8b3ecae5a0e4c931478c41852082902),(419,p 0x7df3d8b36cae520e4c831478c41852082902),(262,p 0x7df3d8b32bae520e4c831478a41852082902),(314,p 0x1f318c2eaa2420e3c63142108)] ?_
  decide +kernel

theorem step5013 : Forces 16 158 11 [1,6,9,0,0,10,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(128,p 0x7df3d8b3edb25a0e2d062688e41872083902),(321,p 0x7df3d8b3ecae5a0e29062678e41862083102),(128,p 0x7df3d8b32baa520e25062268a41842082102),(256,p 0x7df358b32ba64a0e21061e58841842082102),(193,p 0x7dd318b2eba64a0e21061e58841842082102),(192,p 0xf98c6174d12107162108)] ?_
  decide +kernel

theorem step5014 : Forces 16 158 11 [1,6,9,0,0,0,4,10,0,0,8,0,0,3,2] [] Required := by
  refine priced 10005 [(37,p 0x7df3d8b3ec98940c49cba689041872083902),(25,p 0x7df3d8b3ec98940c49cba688e41862083102),(38,p 0x7df3d8b3ec96940b49cba688e41862083102),(597,p 0x7df3d8b36b96940b49c9a278c41852082902),(261,p 0x7df3d8b32b96940a49c9a258a41842082102),(12,p 0xfb263165c94a489648841842082102),(62,p 0x3ec98c5972529225922106),(25,p 0xfb263165c94a47962108),(62,p 0x3e63185c94a47962108)] ?_
  decide +kernel

theorem step10450 : Forces 16 158 12 [1,6,9,0,0,0,4,0,10,0,8,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step10451 : Forces 16 158 12 [1,6,9,11,0,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x3ef9ec59931492e520e4cf1ca40c51852882942),(370,p 0x7df318b2e5a9254941c89e2948),(370,p 0x7d9318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step16590 : Forces 16 158 13 [1,6,9,0,11,0,4,0,10,0,8,0,0,3,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step16591 : Forces 16 158 13 [1,6,9,12,11,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step16592 : Forces 16 158 13 [1,6,9,0,11,12,4,0,10,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step16593 : Forces 16 158 13 [1,6,9,0,11,0,4,12,10,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step16594 : Forces 16 158 13 [1,6,9,0,11,0,4,0,10,12,8,0,0,3,2] [] Required := by
  refine priced 4999 [(11,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(67,p 0x1f7cf62c7b143d892e5a0e54931478e41872083902),(11,p 0x1f7cf62c7b1439892e5a0e54931478e41872083902),(334,p 0x1f7cf62c631431892e520e4c831478a41852082902),(223,p 0x7cc63089083873182108)] ?_
  decide +kernel

theorem step16595 : Forces 16 158 13 [1,6,9,0,11,0,4,0,10,0,8,12,0,3,2] [] Required := by
  refine priced 9997 [(86,p 0x1f3dac1ed59f3d4932620e5ca31488e41872083902),(11,p 0x1f3dac1ed59f31492e5a0e4c931478c41852082902),(706,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(11,p 0x1f3dac1ed59b31492e520e4c831468a41852082902),(70,p 0x1f3dac1ed5992d492a520e4c831458a41842082102),(129,p 0xf9ed6172949264a0e3c73142108)] ?_
  decide +kernel

theorem step16596 : Forces 16 158 13 [1,6,9,0,11,0,4,0,10,0,8,0,12,3,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step10452 : Forces 16 158 12 [1,6,9,0,11,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step16590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16591⟩, True.intro⟩, step16592⟩, True.intro⟩, step16593⟩, True.intro⟩, step16594⟩, True.intro⟩, step16595⟩, step16596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10453 : Forces 16 158 12 [1,6,9,0,0,11,4,0,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step10454 : Forces 16 158 12 [1,6,9,0,0,0,4,11,10,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step10455 : Forces 16 158 12 [1,6,9,0,0,0,4,0,10,11,8,0,0,3,2] [] Required := by
  refine priced 10003 [(78,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(155,p 0x3ef9ec58f6286b125cb41caa678e41872083902),(542,p 0x3ef9ec58d62863125cb41c9a278a41852082902),(155,p 0xf98c61121071e5922106),(155,p 0x3e631821081e5922106),(155,p 0xf98c6084207962108)] ?_
  decide +kernel

theorem step10456 : Forces 16 158 12 [1,6,9,0,0,0,4,0,10,0,8,11,0,3,2] [] Required := by
  refine priced 9999 [(40,p 0x3e7b583dab3e7a9264c41cbaa88e41872083902),(723,p 0x3e7b583dab3662925ca41c9a278c41852082902),(60,p 0x3e7b583dab36629254a41c9a258a41842082102),(101,p 0x3e7b583dab32629254a41c9a258a41842082102),(60,p 0x3e7b583dab32629254a41c99e58841842082102),(20,p 0x1f3dac2e5a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step10457 : Forces 16 158 12 [1,6,9,0,0,0,4,0,10,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 12 15 16 ?_
  decide +kernel

theorem step5015 : Forces 16 158 11 [1,6,9,0,0,0,4,0,10,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step10450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10451⟩, step10452⟩, step10453⟩, True.intro⟩, step10454⟩, True.intro⟩, step10455⟩, True.intro⟩, step10456⟩, step10457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5016 : Forces 16 158 11 [1,6,9,0,0,0,4,0,0,10,8,0,0,3,2] [] Required := by
  refine priced 9997 [(132,p 0x7df3d8b1ec5195cb41caa678e41862083102),(131,p 0x7df3d8b1ec5195cb41caa278e41862083102),(132,p 0x7df3d8b1ec5195cb41caa278c41862083102),(131,p 0x7df3d8b1cc5195cb41c9a278c41852082902),(132,p 0x7df3d8b1cc5195cb41c9a278a41852082902),(131,p 0x7df3d8b18c5195cb41c9a278a41852082902),(132,p 0x3e631855121071e5922106),(263,p 0xf98c61544841c7962108)] ?_
  decide +kernel

theorem step5017 : Forces 16 158 11 [1,6,9,0,0,0,4,0,0,0,8,10,0,3,2] [] Required := by
  refine priced 10002 [(123,p 0x7cf6b07b567d95cb41caa278c41852082902),(618,p 0x7cf6b07b566d95ca41c9a278c41852082902),(123,p 0x7cf6b07b566d95ca41c9a278a41852082902),(124,p 0x7cf6b07b5665754a41c9a258841842082102)] ?_
  decide +kernel

theorem step5018 : Forces 16 158 11 [1,6,9,0,0,0,4,0,0,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step1910 : Forces 16 158 10 [1,6,9,0,0,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step5010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step5011⟩, step5012⟩, step5013⟩, True.intro⟩, step5014⟩, step5015⟩, step5016⟩, True.intro⟩, step5017⟩, step5018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1911 : Forces 16 158 10 [1,6,0,9,0,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(111,p 0xfbe7b167dd5cb41cba641483c718838c2),(22,p 0xfbe7b167d95cb41cba641483c618830c2),(132,p 0xfbe7b167d95cb41caa239483c518828c2),(89,p 0xfbe7b167d95cb41caa2394834518828c2),(442,p 0xfbe7b166575ca41c99e39482c518828c2),(45,p 0xfbe7b1665754941c99e39482c418820c2),(177,p 0xfba63165d74c941c89e294824418820c2),(88,p 0xf98c6174d121071e294a24318818c2)] ?_
  decide +kernel

theorem step1912 : Forces 16 158 10 [1,6,0,0,9,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(56,p 0xfbe7b167d95cb41ca9262913c718838c2),(111,p 0xfbe7b167d95cb41c992628f34518828c2),(222,p 0xfbe7b166d95cb41c990628f34518828c2),(55,p 0xfbe7b166d95ca41c990628f34518828c2),(223,p 0xfbe7b166d95ca41c990628f2c518828c2),(222,p 0xfbe7b1665754a41c990628f2c518828c2),(333,p 0x3e63185d544841c78c62891c318818c2),(278,p 0x94a418c6)] ?_
  decide +kernel

theorem step1913 : Forces 16 158 10 [1,6,0,0,0,9,4,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(372,p 0xfbe7b167db64b41c5a0c4d13c718838c2),(61,p 0xfbe7b167db5cb41c5a0c4d13c718838c2),(310,p 0xfbe7b1665754941c4a0c3cd24418820c2),(62,p 0xfbe63166574c941c420c3cb24418820c2),(62,p 0x1f318c2eaa2420e2c924318818c2),(186,p 0x1f318c2a9a2420e2c91c318818c2),(154,p 0x7cc630aa642102c91c318818c2)] ?_
  decide +kernel

theorem step1914 : Forces 16 158 10 [1,6,0,0,0,0,4,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(126,p 0xfbe7b167d931281693974d13c718838c2),(59,p 0xfbe7b167d92d2816939544f34518828c2),(73,p 0xfbe7b167d92d2816939544f2c518828c2),(111,p 0xfbe7b166d92d2816939344f2c518828c2),(59,p 0xfbe7b166d92d2814939344f2c518828c2),(306,p 0xfbe7b166572d2814939344f2c518828c2),(111,p 0xfbe7b166572d2814939344d2c518828c2),(64,p 0xfb663165d5252812939134b24418820c2),(306,p 0x7d9318b2e992940f2c91c318818c2),(92,p 0x7cc630b92948f2c91c318818c2)] ?_
  decide +kernel

theorem step5019 : Forces 16 158 11 [1,6,0,0,0,0,4,0,9,0,8,0,0,3,2] [10] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b9683954cf34618830c2),(4,p 0xfbe7b166cc524b94839344f34518828c2),(4,p 0xfbe63165cb524a9283913cb24418820c2),(2,p 0x3e6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10458 : Forces 16 158 12 [1,6,10,0,0,0,4,0,9,0,8,0,0,3,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step10459 : Forces 16 158 12 [1,6,10,11,0,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x3ef9ec59931492e520e4cf1ca40c51852882942),(370,p 0x7df318b2e5a9254941c89e2948),(370,p 0x7d9318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step10460 : Forces 16 158 12 [1,6,10,0,11,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(112,p 0x3ef9ec59f3d492e5a0e54931478e41872083902),(787,p 0x3ef9ec59931492e520e4c831478a41852082902),(337,p 0xf98c617294922420e3c63142108)] ?_
  decide +kernel

theorem step10461 : Forces 16 158 12 [1,6,10,0,0,11,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 9997 [(184,p 0x3ef9ec59f3d49325a0e2d062688e41872083902),(92,p 0x3ef9ec59f39492e5a0e2d062688e41872083902),(277,p 0x3ef9ec59931492e520e25062278a41852082902),(461,p 0x3ef98c5972d49264a0e21061e58841842082102),(184,p 0x1f64c62cb94a49321071a2108),(46,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step10462 : Forces 16 158 12 [1,6,10,0,0,0,4,11,9,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3ef9ec599314916a40b51c9a278c41852082902),(476,p 0x3ef9ec5992d4916a40a51c9a268a41852082902),(477,p 0xfb263165ca5247962108),(476,p 0x318c)] ?_
  decide +kernel

theorem step10463 : Forces 16 158 12 [1,6,10,0,0,0,4,0,9,11,8,0,0,3,2] [] Required := by
  refine priced 10003 [(78,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(155,p 0x3ef9ec58f6286b125cb41caa678e41872083902),(542,p 0x3ef9ec58d62863125cb41c9a278a41852082902),(155,p 0xf98c61121071e5922106),(155,p 0x3e631821081e5922106),(155,p 0xf98c6084207962108)] ?_
  decide +kernel

theorem step10464 : Forces 16 158 12 [1,6,10,0,0,0,4,0,9,0,8,11,0,3,2] [] Required := by
  refine priced 9999 [(40,p 0x3e7b583dab3e7a9264c41cbaa88e41872083902),(723,p 0x3e7b583dab3662925ca41c9a278c41852082902),(60,p 0x3e7b583dab36629254a41c9a258a41842082102),(101,p 0x3e7b583dab32629254a41c9a258a41842082102),(60,p 0x3e7b583dab32629254a41c99e58841842082102),(20,p 0x1f3dac2e5a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step10465 : Forces 16 158 12 [1,6,10,0,0,0,4,0,9,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 12 15 16 ?_
  decide +kernel

theorem step5020 : Forces 16 158 11 [1,6,10,0,0,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step10458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10459⟩, step10460⟩, step10461⟩, True.intro⟩, step10462⟩, True.intro⟩, step10463⟩, True.intro⟩, step10464⟩, step10465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5021 : Forces 16 158 11 [1,6,0,10,0,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x7df3d8b3e7a925cb41cba641483c718838c2),(71,p 0x7df3d8b3262925cb41c9a239482c518828c2),(143,p 0x7df3d8b3262925cb41c99e39482c518828c2),(71,p 0x7df3d8b325a925cb41c99e39482c518828c2),(260,p 0x7df3d8b325a9254a41c99e39482c518828c2),(285,p 0x7df318b2e5a9254941c89e294824418820c2),(47,p 0x7cc630b94a49121071e294a24318818c2)] ?_
  decide +kernel

theorem step5022 : Forces 16 158 11 [1,6,0,0,10,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 9994 [(120,p 0x7df3d8b3e7a9264b41cb9462913c718838c2),(362,p 0x7df3d8b3662925cb41c992628f34518828c2),(361,p 0x7df3d8b3662925ca41c990628f34518828c2),(964,p 0xd6b418c6)] ?_
  decide +kernel

theorem step5023 : Forces 16 158 11 [1,6,0,0,0,10,4,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(277,p 0x7df3d8b3e7a9264b41c5a0c4d13c718838c2),(138,p 0x7df3d8b3e6a925cb41c5a0c4d13c718838c2),(208,p 0x7df358b2e5a924c941c4a0c3cb24418820c2),(104,p 0x7df318b2e5a924c941c4a0c3cb24418820c2),(207,p 0x7df318b2e5a924c941c420c3cb24418820c2),(104,p 0x7df318b2e5a924c941c420c3cb24318818c2),(35,p 0x3e6318294a22420e2c91c318818c2)] ?_
  decide +kernel

theorem step5024 : Forces 16 158 11 [1,6,0,0,0,0,4,10,9,0,8,0,0,3,2] [] Required := by
  refine priced 164 [(1,p 0x7df3d8b3e6292314818a39755344718838c2),(4,p 0x7df3d8b3662922d4816a3954cf34518828c2),(3,p 0x7df3d8b3662922d4814a39344f34518828c2),(4,p 0x7df3d8b3262922d4814a39344d2c518828c2),(6,p 0x3ef98c5972d4914a4113cb24418820c2),(2,p 0x1f318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step5025 : Forces 16 158 11 [1,6,0,0,0,0,4,0,9,10,8,0,0,3,2] [] Required := by
  refine priced 41 [(1,p 0x7df3d8b1ec50f624c9683974d13c718838c2),(1,p 0x7df3d8b1cc50c624b96839544f34518828c2),(1,p 0x7df3d8b18c50c624b9683933cf2c518828c2),(1,p 0x7cc630890838f2c924318818c2),(1,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5026 : Forces 16 158 11 [1,6,0,0,0,0,4,0,9,0,8,10,0,3,2] [] Required := by
  refine priced 10003 [(52,p 0x7cf6b07b567cf524d9883995d33c718838c2),(729,p 0x7cf6b07b566cc524b94839344f34518828c2),(209,p 0x7cf6b07b5664c524a9283933cb24418820c2),(52,p 0x421034529418c6),(208,p 0x631818c6)] ?_
  decide +kernel

theorem step10466 : Forces 16 158 12 [1,6,0,0,0,0,4,0,9,0,8,0,10,3,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step10467 : Forces 16 158 12 [1,6,11,0,0,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1f318b2e5a924c941c79e58841842082102),(833,p 0x318c2e529244841c7962108),(833,p 0xc630529444841c7962108)] ?_
  decide +kernel

theorem step10468 : Forces 16 158 12 [1,6,0,11,0,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x1f3d8b3662925cb41c9a2394834518828c2),(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0x14a50731818c6)] ?_
  decide +kernel

theorem step10469 : Forces 16 158 12 [1,6,0,0,11,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 10000 [(112,p 0x1f3d8b3e7a925cb41ca92628f3c718838c2),(787,p 0x1f3d8b3262925ca41c990628f2c518828c2),(337,p 0x318c2e529244841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10470 : Forces 16 158 12 [1,6,0,0,0,11,4,0,9,0,8,0,10,3,2] [] Required := by
  refine collision 5 7 12 15 15 ?_
  decide +kernel

theorem step10471 : Forces 16 158 12 [1,6,0,0,0,0,4,11,9,0,8,0,10,3,2] [] Required := by
  refine collision 6 8 12 15 15 ?_
  decide +kernel

theorem step10472 : Forces 16 158 12 [1,6,0,0,0,0,4,0,9,11,8,0,10,3,2] [] Required := by
  refine priced 9999 [(147,p 0x1f3d8b1ec50f624c9683974d13c718838c2),(637,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(49,p 0xc630990838f2c91c318818c2),(442,p 0x318c10840f2c91c318818c2),(49,p 0x10840d2c91c318818c2),(441,p 0x1a59218c6)] ?_
  decide +kernel

theorem step10473 : Forces 16 158 12 [1,6,0,0,0,0,4,0,9,0,8,11,10,3,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step5027 : Forces 16 158 11 [1,6,0,0,0,0,4,0,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step10466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10467⟩, step10468⟩, step10469⟩, step10470⟩, True.intro⟩, step10471⟩, True.intro⟩, step10472⟩, True.intro⟩, step10473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1915 : Forces 16 158 10 [1,6,0,0,0,0,4,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step5019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5020⟩, step5021⟩, step5022⟩, step5023⟩, True.intro⟩, step5024⟩, True.intro⟩, step5025⟩, True.intro⟩, step5026⟩, step5027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1916 : Forces 16 158 10 [1,6,0,0,0,0,4,0,0,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(11,p 0xfbe7b163d8a3ac9683974d13c718838c2),(12,p 0xfbe7b163d8a32b9683954d13c718838c2),(69,p 0xfbe7b163d8a32b9683954cf3c618830c2),(310,p 0xfbe7b163d8a32b9683954cf34618830c2),(69,p 0xfbe7b163d8a32b96839344f34618830c2),(275,p 0xfbe7b16398a32b96839344f2c518828c2),(23,p 0xfbe6b16318a2eb9483913cd2c518828c2),(379,p 0x1f318c2a890838f2c924318818c2)] ?_
  decide +kernel

theorem step1917 : Forces 16 158 10 [1,6,0,0,0,0,4,0,0,0,8,9,0,3,2] [] Required := by
  refine priced 10002 [(118,p 0xf9ed60f6acfb6c9883974d13c718838c2),(568,p 0xf9ed60f6acdb2b94839344f34518828c2),(118,p 0xf9ed60f6accb2b94839344d2c418820c2),(137,p 0xf9ed60f6accb299283913cb24418820c2),(59,p 0xf9ed60d6accaa99283913c924418820c2),(78,p 0x1ad6954d121071e294a1c318818c2)] ?_
  decide +kernel

theorem step1918 : Forces 16 158 10 [1,6,0,0,0,0,4,0,0,0,8,0,9,3,2] [] Required := by
  refine priced 10002 [(130,p 0x7cf62cfbeb9683974d13c718838c2),(260,p 0x7cf62cfb2b96839344f34518828c2),(389,p 0x7cf62ccaeb94839344f2c518828c2),(130,p 0x7cd62cbae99283913cb24418820c2),(260,p 0xc630ba6890838f2c91c318818c2),(130,p 0x2a990840f2c91c318818c2)] ?_
  decide +kernel

theorem step863 : Forces 16 158 9 [1,6,0,0,0,0,4,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step1909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1910⟩, step1911⟩, step1912⟩, step1913⟩, True.intro⟩, step1914⟩, step1915⟩, step1916⟩, True.intro⟩, step1917⟩, step1918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step864 : Forces 16 158 9 [1,6,0,0,0,0,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 1000000 [(2924,p 0x1f3dac3efbec9883975513c718838c2),(2924,p 0x1f3dac3efbec9883955513c718838c2),(8772,p 0x1f3dac3efb6c9683955513c718838c2),(40936,p 0x1f3dac3edb2a94839344f2c518828c2),(5848,p 0x1f3dac3ecb2a94839344f2c518828c2),(8771,p 0x1f3dac3ecb2a94839344d2c518828c2),(29240,p 0x1f3dac32caea9283913cb24418820c2),(11696,p 0x1f3dac32caaa9283913cb24418820c2),(11696,p 0x1ad69755321081e294a1c318818c2)] ?_
  decide +kernel

end Pure16L158
