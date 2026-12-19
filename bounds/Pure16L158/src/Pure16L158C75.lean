import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7295 : Forces 16 158 12 [1,3,9,0,0,0,6,0,8,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41caa678c41862083102),(4,p 0x7df3d8b3662925ca41c9a278c41852082902),(4,p 0x7df318b2e5a9254941c89e58841842082102),(2,p 0x1f318c14a5084206962108)] ?_
  decide +kernel

theorem step7296 : Forces 16 158 12 [1,3,9,11,0,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(690,p 0x3ef9ec59b31492e520e4d11ca40c51852882942),(344,p 0x7df318b2e5a9254941c89e2948),(345,p 0x7d9318b2e5a924c841c79a2948)] ?_
  decide +kernel

theorem step20161 : Forces 16 158 15 [1,3,9,0,11,0,6,0,8,0,10,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step20162 : Forces 16 158 15 [1,3,9,14,11,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10004 [(233,p 0x1f7cf62cf98a4972d072a418a1cc40c61863083182),(232,p 0x7df3d8b3662925ca41c99062873103186),(233,p 0x3ef9ec59b2d492e520e4c73143988),(232,p 0x3ef98c5972d492a4a0e4473143188),(233,p 0x3ee98c5972d492a4a0e4473143188)] ?_
  decide +kernel

theorem step22201 : Forces 16 158 16 [1,3,9,0,11,14,6,0,8,0,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(4,p 0x1f7cf62cd98a497290712830841478c41852082902),(4,p 0xfbe63165cb524a92838841858841842082102),(2,p 0x1f318c14a5084202108)] ?_
  decide +kernel

theorem step22202 : Forces 16 158 16 [1,3,9,15,11,14,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b167cc524b96838a4184a0a),(4,p 0xfbe7b166cc524b948389418420a),(4,p 0x7df318b2e5a9254941c420c),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step22203 : Forces 16 158 16 [1,3,9,0,11,14,6,15,8,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(667,p 0x3ef9ec599314916a40a51c78a41852082902),(666,p 0xfb663165cb52458841842082102),(1334,p 0x6cc6305294)] ?_
  decide +kernel

theorem step22204 : Forces 16 158 16 [1,3,9,0,11,14,6,0,8,15,10,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step22205 : Forces 16 158 16 [1,3,9,0,11,14,6,0,8,0,10,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step22206 : Forces 16 158 16 [1,3,9,0,11,14,6,0,8,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 12 14 20 ?_
  decide +kernel

theorem step20163 : Forces 16 158 15 [1,3,9,0,11,14,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22203⟩, True.intro⟩, step22204⟩, True.intro⟩, step22205⟩, step22206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20164 : Forces 16 158 15 [1,3,9,0,11,0,6,14,8,0,10,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f7ce62cc96a48b520528e4c831468a41852082902),(1,p 0xd98c60a528318c)] ?_
  decide +kernel

theorem step22207 : Forces 16 158 16 [1,3,9,0,11,0,6,0,8,14,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22208 : Forces 16 158 16 [1,3,9,15,11,0,6,0,8,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step22209 : Forces 16 158 16 [1,3,9,0,11,15,6,0,8,14,10,0,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step22210 : Forces 16 158 16 [1,3,9,0,11,0,6,15,8,14,10,0,0,5,2] [] Required := by
  refine priced 10001 [(851,p 0x3ef9ec58c62863124c831468a41852082902),(426,p 0xfb6631644731458841842082102),(212,p 0xf98c6073182108)] ?_
  decide +kernel

theorem step22211 : Forces 16 158 16 [1,3,9,0,11,0,6,0,8,14,10,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b583dab2e520e4c831478a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step22212 : Forces 16 158 16 [1,3,9,0,11,0,6,0,8,14,10,0,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step20165 : Forces 16 158 15 [1,3,9,0,11,0,6,0,8,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22208⟩, True.intro⟩, step22209⟩, True.intro⟩, step22210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22211⟩, step22212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20166 : Forces 16 158 15 [1,3,9,0,11,0,6,0,8,0,10,14,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1f3dac1ed59931492e520e4c831478a41852082902),(527,p 0x1f3dac1ed59931492a520e4c831468a41852082902),(526,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step22213 : Forces 16 158 16 [1,3,9,0,11,0,6,0,8,0,10,0,14,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22214 : Forces 16 158 16 [1,3,9,15,11,0,6,0,8,0,10,0,14,5,2] [] Required := by
  refine priced 10003 [(27,p 0x7cf62cf9aa4992d072a498a20c40e61873083982),(28,p 0x7cf62cf98a4992d072a498a1cc40e61873083982),(15,p 0x7cf62cf98a4972d072a498a1cc40e61873083982),(36,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(12,p 0x7cf62cf98a4972d072a418a1cc40c61863083182),(43,p 0x7cf62cd98a4972d072a418a1cc40c61863083182),(130,p 0x7cf62cd98a497290726418a1cc40c61863083182),(24,p 0x7cf62cd98a497290726418a18c40c61863083182),(131,p 0x1f3d8b3662925ca41c99062863103186),(185,p 0x7cd62cc96a495250722398a),(130,p 0x7cc62cc96a495250722398a),(24,p 0x6cc62cc96a495250722398a),(131,p 0x6cc62cb96a495250722398a),(370,p 0x6cc62cb94a49321071e318a),(1103,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step22215 : Forces 16 158 16 [1,3,9,0,11,15,6,0,8,0,10,0,14,5,2] [] Required := by
  refine collision 5 7 12 15 21 ?_
  decide +kernel

theorem step22216 : Forces 16 158 16 [1,3,9,0,11,0,6,15,8,0,10,0,14,5,2] [] Required := by
  refine collision 6 8 12 15 21 ?_
  decide +kernel

theorem step24059 : Forces 16 158 17 [1,3,9,0,11,0,6,0,8,15,10,0,14,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24060 : Forces 16 158 17 [1,3,9,16,11,0,6,0,8,15,10,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step24061 : Forces 16 158 17 [1,3,9,0,11,16,6,0,8,15,10,0,14,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step24062 : Forces 16 158 17 [1,3,9,0,11,0,6,16,8,15,10,0,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63144c831468a41852082902)] ?_
  decide +kernel

theorem step24063 : Forces 16 158 17 [1,3,9,0,11,0,6,0,8,15,10,16,14,5,2] [] Required := by
  refine priced 17 [(1,p 0x2e520e4c831468a41852082902),(1,p 0x2a520e44731458a41852082902)] ?_
  decide +kernel

theorem step22217 : Forces 16 158 16 [1,3,9,0,11,0,6,0,8,15,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step24059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24060⟩, True.intro⟩, step24061⟩, True.intro⟩, step24062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22218 : Forces 16 158 16 [1,3,9,0,11,0,6,0,8,0,10,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20167 : Forces 16 158 15 [1,3,9,0,11,0,6,0,8,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step22213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22214⟩, True.intro⟩, step22215⟩, True.intro⟩, step22216⟩, True.intro⟩, step22217⟩, True.intro⟩, step22218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17751 : Forces 16 158 14 [1,3,9,0,11,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20162⟩, True.intro⟩, step20163⟩, True.intro⟩, step20164⟩, True.intro⟩, step20165⟩, True.intro⟩, step20166⟩, step20167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12836 : Forces 16 158 13 [1,3,9,0,11,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17751
  decide +kernel

theorem step7297 : Forces 16 158 12 [1,3,9,0,11,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12836
  decide +kernel

theorem step20168 : Forces 16 158 15 [1,3,9,0,0,11,6,0,8,0,10,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e29062678c41862083102),(4,p 0x3ef9ec59b31492e520e25062278c41852082902),(4,p 0x3ef98c5972d492a4a0e21061e58841842082102),(2,p 0x7cc63052942108162108)] ?_
  decide +kernel

theorem step20169 : Forces 16 158 15 [1,3,9,14,0,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1f6cc62cb96a49325071e2948)] ?_
  decide +kernel

theorem step20170 : Forces 16 158 15 [1,3,9,0,14,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1f7cf62cf9aa4972d0714830941478e41872083902),(1,p 0x1f7cf62cc98a497290712830841478c41852082902),(1,p 0xfba63165cb524992838841858841842082102),(1,p 0x1d318c14a5084202108),(4,p 0xd98c60a5284210)] ?_
  decide +kernel

theorem step20171 : Forces 16 158 15 [1,3,9,0,0,11,6,14,8,0,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a162108)] ?_
  decide +kernel

theorem step22219 : Forces 16 158 16 [1,3,9,0,0,11,6,0,8,14,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e29062678c41862083102),(4,p 0x1f7cf62c6b1431892e520e25062278c41852082902),(4,p 0x7df318b2a4a0e21061e58841842082102),(2,p 0x3e63182108162108)] ?_
  decide +kernel

theorem step22220 : Forces 16 158 16 [1,3,9,15,0,11,6,0,8,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step22221 : Forces 16 158 16 [1,3,9,0,15,11,6,0,8,14,10,0,0,5,2] [] Required := by
  refine collision 4 7 8 11 32 ?_
  decide +kernel

theorem step22222 : Forces 16 158 16 [1,3,9,0,0,11,6,15,8,14,10,0,0,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step24064 : Forces 16 158 17 [1,3,9,0,0,11,6,0,8,14,10,15,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e29062678c41862083102),(4,p 0x7cf6b07b5635aa2e520e25062278c41852082902),(4,p 0x1f3dac2a4a0e21061e58841842082102),(2,p 0x7b5a2108162108)] ?_
  decide +kernel

theorem step24065 : Forces 16 158 17 [1,3,9,16,0,11,6,0,8,14,10,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step24066 : Forces 16 158 17 [1,3,9,0,16,11,6,0,8,14,10,15,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x7cf6b07b563daa1ed499310716830941488e41872083902),(1177,p 0x6b5a)] ?_
  decide +kernel

theorem step24067 : Forces 16 158 17 [1,3,9,0,0,11,6,16,8,14,10,15,0,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step24068 : Forces 16 158 17 [1,3,9,0,0,11,6,0,8,14,10,15,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102),(1,p 0x294a)] ?_
  decide +kernel

theorem step22223 : Forces 16 158 16 [1,3,9,0,0,11,6,0,8,14,10,15,0,5,2] [] Required := by
  refine splitGap ?_ step24064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24065⟩, step24066⟩, True.intro⟩, True.intro⟩, step24067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22224 : Forces 16 158 16 [1,3,9,0,0,11,6,0,8,14,10,0,15,5,2] [] Required := by
  refine collision 8 10 12 15 22 ?_
  decide +kernel

theorem step20172 : Forces 16 158 15 [1,3,9,0,0,11,6,0,8,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22220⟩, step22221⟩, True.intro⟩, True.intro⟩, step22222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22223⟩, step22224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22225 : Forces 16 158 16 [1,3,9,0,0,11,6,0,8,0,10,14,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac1ed59f31492e5a0e29062678c41862083102),(4,p 0x1f3dac1ed59b31492e520e25062278c41852082902),(4,p 0xf9ed6172d492a4a0e21061e58841842082102),(2,p 0xf6b452942108162108)] ?_
  decide +kernel

theorem step22226 : Forces 16 158 16 [1,3,9,15,0,11,6,0,8,0,10,14,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step24069 : Forces 16 158 17 [1,3,9,0,15,11,6,0,8,0,10,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed60f6acf98a4972d0714830941478c41862083102),(4,p 0xf9ed60f6acd98a497290712830841478c41852082902),(4,p 0x3e7b585cb524a92838841858841842082102),(2,p 0x3dad14a5084202108)] ?_
  decide +kernel

theorem step24070 : Forces 16 158 17 [1,3,9,16,15,11,6,0,8,0,10,14,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b07b567cc524b96838a4184a0a),(4,p 0x7cf6b07b566cc524b948389418420a),(4,p 0x1f3dac2e5a9254941c420c),(2,p 0x1ed68a5284210)] ?_
  decide +kernel

theorem step24071 : Forces 16 158 17 [1,3,9,0,15,11,6,16,8,0,10,14,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step24072 : Forces 16 158 17 [1,3,9,0,15,11,6,0,8,16,10,14,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step24073 : Forces 16 158 17 [1,3,9,0,15,11,6,0,8,0,10,14,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x5cb524992838841858841842082102),(1,p 0x5294)] ?_
  decide +kernel

theorem step22227 : Forces 16 158 16 [1,3,9,0,15,11,6,0,8,0,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step24069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24071⟩, True.intro⟩, step24072⟩, True.intro⟩, True.intro⟩, step24073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22228 : Forces 16 158 16 [1,3,9,0,0,11,6,15,8,0,10,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf6b07b5664c5245a9029472268a41852082902)] ?_
  decide +kernel

theorem step24074 : Forces 16 158 17 [1,3,9,0,0,11,6,0,8,15,10,14,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e29062678c41862083102),(4,p 0x7cf6b07b5635aa2e520e25062278c41852082902),(4,p 0x1f3dac2a4a0e21061e58841842082102),(2,p 0x7b5a2108162108)] ?_
  decide +kernel

theorem step24075 : Forces 16 158 17 [1,3,9,16,0,11,6,0,8,15,10,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step24076 : Forces 16 158 17 [1,3,9,0,16,11,6,0,8,15,10,14,0,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step24077 : Forces 16 158 17 [1,3,9,0,0,11,6,16,8,15,10,14,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step24078 : Forces 16 158 17 [1,3,9,0,0,11,6,0,8,15,10,14,16,5,2] [] Required := by
  refine collision 8 10 12 15 23 ?_
  decide +kernel

theorem step22229 : Forces 16 158 16 [1,3,9,0,0,11,6,0,8,15,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step24074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24075⟩, step24076⟩, True.intro⟩, True.intro⟩, step24077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22230 : Forces 16 158 16 [1,3,9,0,0,11,6,0,8,0,10,14,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step20173 : Forces 16 158 15 [1,3,9,0,0,11,6,0,8,0,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step22225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22226⟩, step22227⟩, True.intro⟩, True.intro⟩, step22228⟩, True.intro⟩, step22229⟩, True.intro⟩, True.intro⟩, step22230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20174 : Forces 16 158 15 [1,3,9,0,0,11,6,0,8,0,10,0,14,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xf98c5972d49264a0e21061e58841842082102),(1666,p 0x318c2a52922108162108)] ?_
  decide +kernel

theorem step17752 : Forces 16 158 14 [1,3,9,0,0,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20169⟩, step20170⟩, True.intro⟩, True.intro⟩, step20171⟩, True.intro⟩, step20172⟩, True.intro⟩, step20173⟩, step20174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12837 : Forces 16 158 13 [1,3,9,0,0,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17752
  decide +kernel

theorem step7298 : Forces 16 158 12 [1,3,9,0,0,11,6,0,8,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12837
  decide +kernel

theorem step7299 : Forces 16 158 12 [1,3,9,0,0,0,6,11,8,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(377,p 0x3ef9ec59b314916a40b51caa678c41852082902),(378,p 0x3ef9ec599314916a40a51c9a278a41852082902),(377,p 0x1f7cc62cb96a48a52089e58841842082102),(189,p 0xf98c60a5286962108)] ?_
  decide +kernel

theorem step7300 : Forces 16 158 12 [1,3,9,0,0,0,6,0,8,11,10,0,0,5,2] [] Required := by
  refine priced 10001 [(248,p 0x3ef9ec58f6287b1264c41cbaa88e41872083902),(413,p 0x3ef9ec58c62863125ca41c99e68a41852082902),(331,p 0xfb663164c941c79e58841842082102),(41,p 0x3e63184c841c7962108),(372,p 0xf98c6084207962108),(248,p 0x294a)] ?_
  decide +kernel

theorem step7301 : Forces 16 158 12 [1,3,9,0,0,0,6,0,8,0,10,11,0,5,2] [] Required := by
  refine priced 9998 [(72,p 0x3e7b583dab3e7a9264c41cba678e41872083902),(397,p 0x3e7b583dab3662925ca41c9a278c41852082902),(397,p 0x3e7b583dab3262925ca41c9a268a41852082902),(181,p 0x3e7b5835ab325a924c941c89e58841842082102),(108,p 0x6b5a294a1a294a),(542,p 0x318c)] ?_
  decide +kernel

theorem step7302 : Forces 16 158 12 [1,3,9,0,0,0,6,0,8,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084206962108)] ?_
  decide +kernel

theorem step3297 : Forces 16 158 11 [1,3,9,0,0,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step7295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7296⟩, step7297⟩, step7298⟩, True.intro⟩, step7299⟩, True.intro⟩, step7300⟩, True.intro⟩, step7301⟩, step7302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3298 : Forces 16 158 11 [1,3,9,0,0,0,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x7cf6b0fb2629254a41c9a278a41852082902),(333,p 0x7cf6b0cb25a9254a41c89e58841842082102),(333,p 0x7cf6b0cb25a924c941c89e58841842082102),(667,p 0x17294a1a294a)] ?_
  decide +kernel

theorem step3299 : Forces 16 158 11 [1,3,9,0,0,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a5084206962108)] ?_
  decide +kernel

theorem step3300 : Forces 16 158 11 [1,3,0,9,0,0,6,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41caa6394834618830c2),(4,p 0xfbefb662925ca41c9a2394834518828c2),(4,p 0xfbecae5a9254941c89e294824418820c2),(2,p 0x3ecae529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step3301 : Forces 16 158 11 [1,3,10,9,0,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(24,p 0x7df7db31492e5a0e55320a40e51872883942),(435,p 0x7df7db31492e520e4d11ca40c51852882942),(24,p 0x7df7d931492e520e4d11ca40c51852882942),(121,p 0x7df6d92d492a4a0e44f1ca40a51852882942),(459,p 0xfbecae5a9254941c89e2948),(531,p 0xfb2cae5a924c841c79a2948)] ?_
  decide +kernel

theorem step3302 : Forces 16 158 11 [1,3,0,9,10,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x7df7db31492e520e4c8314398834518828c2),(1,p 0x7df6572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step3303 : Forces 16 158 11 [1,3,0,9,0,10,6,0,8,0,0,0,0,5,2] [] Required := by
  refine priced 99 [(1,p 0x7df7df3d49325a0e2d062649483c718838c2),(2,p 0x7df7df3d49325a0e2d062641483c718838c2),(2,p 0x7df7d92d492a520e25061e39482c518828c2),(2,p 0x7df6572d492a4a0e21061e314824418820c2),(2,p 0x7df6572d492a4a0e21061e294824418820c2),(2,p 0x7df6572d49264a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step3304 : Forces 16 158 11 [1,3,0,9,0,0,6,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(179,p 0x7df7db314916a40b51caa6414834518828c2),(178,p 0x7df7db314916a40b51c9a2394834518828c2),(179,p 0x7df7db314916a40a51c9a239482c518828c2),(178,p 0x7df7592d4916a40a51c9a239482c518828c2),(536,p 0x3efb2b96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step7303 : Forces 16 158 12 [1,3,0,9,0,0,6,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41caa6394834618830c2),(4,p 0x7df7cd5a862d25ca41c9a2394834518828c2),(4,p 0x7df64b5a85ad254941c89e294824418820c2),(2,p 0xfb25ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step7304 : Forces 16 158 12 [1,3,11,9,0,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0x3efb662d42d692a520e4cf1ca40a51852882942),(263,p 0x7df64b5a85ad254941c89e2948),(1316,p 0x7d964b5a85ad24c841c79a2948),(263,p 0x3ecae5ad421081e294a)] ?_
  decide +kernel

theorem step7305 : Forces 16 158 12 [1,3,0,9,11,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 51 [(1,p 0x3efbe7ad431692e5a0e549314398834618830c2),(3,p 0x3efbe6ad431692e520e4c8314398834518828c2),(1,p 0x3efb25ad42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step7306 : Forces 16 158 12 [1,3,0,9,0,11,6,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(281,p 0x3efbe7ad43d69325a0e2d062641483c718838c2),(105,p 0x3efbe7ad435692e5a0e29062241483c718838c2),(70,p 0x3efb662d42d692a520e25061e39482c518828c2),(140,p 0x3efb662d42d692a4a0e21061e314824418820c2),(457,p 0x3efb25ad42d692a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step7307 : Forces 16 158 12 [1,3,0,9,0,0,6,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x3efbe7ad4316916b40b59caa639483c618830c2),(400,p 0x1f7df356a18b48b5a09a239482c518828c2),(133,p 0xfbec96b50b5a489e29482c418820c2),(267,p 0xfbec96b50b5a489e294824418820c2),(133,p 0x1f6572d6a1e314a1c318818c2)] ?_
  decide +kernel

theorem step7308 : Forces 16 158 12 [1,3,0,9,0,0,6,0,8,10,11,0,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x3ef9ec58f6287b1264b41cba641483c718838c2),(143,p 0x3ef9ec58e62863125cb41caa2394834518828c2),(285,p 0x3ef9ec58d62863125cb41c99e39482c518828c2),(143,p 0x3e63184c841c79a294824418820c2),(143,p 0x3e63184c841c796294824418820c2)] ?_
  decide +kernel

theorem step7309 : Forces 16 158 12 [1,3,0,9,0,0,6,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(143,p 0x3e7b587cf5a87ad264c41ccaa49483c718838c2),(571,p 0x3e7b587cc5a862d254a41c99e39482c518828c2),(143,p 0x3e7b5864c5a85ad254941c89e31482c418820c2),(286,p 0x3e7b5864b5a85ad254941c89e294824418820c2)] ?_
  decide +kernel

theorem step7310 : Forces 16 158 12 [1,3,0,9,0,0,6,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step3305 : Forces 16 158 11 [1,3,0,9,0,0,6,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7304⟩, True.intro⟩, step7305⟩, step7306⟩, True.intro⟩, step7307⟩, True.intro⟩, True.intro⟩, step7308⟩, step7309⟩, step7310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3306 : Forces 16 158 11 [1,3,0,9,0,0,6,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(152,p 0x7df3d8b3e7a9264b41cba641483c718838c2),(75,p 0x7df3d8b3662925cb41c99e39482c518828c2),(682,p 0x7df3d8b325a925ca41c99e39482c518828c2),(76,p 0x7db318b2e5a924c941c89a294824418820c2),(76,p 0x7db318b2e5a924c941c79a294824418820c2),(227,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step3307 : Forces 16 158 11 [1,3,0,9,0,0,6,0,8,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x7cf6b0fb662925ca41c9a2394834518828c2),(385,p 0x7cf6b0cae5a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step7311 : Forces 16 158 12 [1,3,0,9,0,0,6,0,8,0,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3efbe62925cb41caa6394834618830c2),(4,p 0x3efb662925ca41c9a2394834518828c2),(4,p 0x3ecae5a9254941c89e294824418820c2),(2,p 0xcae529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step7312 : Forces 16 158 12 [1,3,11,9,0,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step7313 : Forces 16 158 12 [1,3,0,9,11,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine priced 10003 [(41,p 0x1f7db31492e5a0e54931441883c718838c2),(763,p 0x1f7db31492e520e4c8314398834518828c2),(122,p 0x1f6d72d492e520e4c831439882c518828c2),(28,p 0x1f6572d492a4a0e44731439882c518828c2),(41,p 0xfb2b96a495250722398a24418820c2),(27,p 0xdb2b96a495250722398a24418820c2)] ?_
  decide +kernel

theorem step7314 : Forces 16 158 12 [1,3,0,9,0,11,6,0,8,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step7315 : Forces 16 158 12 [1,3,0,9,0,0,6,11,8,0,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step12838 : Forces 16 158 13 [1,3,0,9,0,0,6,0,8,11,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step12839 : Forces 16 158 13 [1,3,12,9,0,0,6,0,8,11,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step12840 : Forces 16 158 13 [1,3,0,9,12,0,6,0,8,11,0,0,10,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12841 : Forces 16 158 13 [1,3,0,9,0,12,6,0,8,11,0,0,10,5,2] [] Required := by
  refine priced 42 [(1,p 0xfbe7ad43d692e5a0e2d062641483c718838c2),(1,p 0xfbe6ad431692e520e25061e39482c518828c2),(3,p 0xfb25ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step12842 : Forces 16 158 13 [1,3,0,9,0,0,6,12,8,11,0,0,10,5,2] [] Required := by
  refine priced 25 [(2,p 0x7df356a16b48b5a09a239482c518828c2),(1,p 0x3ec96b50b5a489e294824418820c2),(1,p 0x5ad634529418c6)] ?_
  decide +kernel

theorem step17753 : Forces 16 158 14 [1,3,0,9,0,0,6,0,8,11,12,0,10,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step17754 : Forces 16 158 14 [1,3,13,9,0,0,6,0,8,11,12,0,10,5,2] [] Required := by
  refine collision 0 3 12 15 17 ?_
  decide +kernel

theorem step17755 : Forces 16 158 14 [1,3,0,9,13,0,6,0,8,11,12,0,10,5,2] [] Required := by
  refine priced 9997 [(69,p 0x7cf62c7b1435892e5a0e54931441883c718838c2),(554,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(277,p 0x3e7316318a2e520e4c831439882c518828c2),(103,p 0x3e6b16318a2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step17756 : Forces 16 158 14 [1,3,0,9,0,13,6,0,8,11,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17757 : Forces 16 158 14 [1,3,0,9,0,0,6,13,8,11,12,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17758 : Forces 16 158 14 [1,3,0,9,0,0,6,0,8,11,12,13,10,5,2] [] Required := by
  refine collision 9 11 11 13 23 ?_
  decide +kernel

theorem step12843 : Forces 16 158 13 [1,3,0,9,0,0,6,0,8,11,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step17753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17754⟩, True.intro⟩, step17755⟩, step17756⟩, True.intro⟩, step17757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12844 : Forces 16 158 13 [1,3,0,9,0,0,6,0,8,11,0,12,10,5,2] [] Required := by
  refine priced 10000 [(769,p 0x7cd5a862d25ca41c9a2394834518828c2),(385,p 0x64b5a85ad254941c89e294824418820c2)] ?_
  decide +kernel

theorem step7316 : Forces 16 158 12 [1,3,0,9,0,0,6,0,8,11,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12839⟩, True.intro⟩, step12840⟩, step12841⟩, True.intro⟩, step12842⟩, True.intro⟩, True.intro⟩, step12843⟩, step12844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7317 : Forces 16 158 12 [1,3,0,9,0,0,6,0,8,0,11,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f3d8b325a925ca41c99e39482c518828c2),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step7318 : Forces 16 158 12 [1,3,0,9,0,0,6,0,8,0,0,11,10,5,2] [] Required := by
  refine priced 10000 [(769,p 0xfb662925ca41c9a2394834518828c2),(385,p 0xcae5a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step3308 : Forces 16 158 11 [1,3,0,9,0,0,6,0,8,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step7311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7312⟩, True.intro⟩, step7313⟩, step7314⟩, True.intro⟩, step7315⟩, True.intro⟩, step7316⟩, step7317⟩, step7318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1391 : Forces 16 158 10 [1,3,0,9,0,0,6,0,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step3300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3301⟩, True.intro⟩, step3302⟩, step3303⟩, True.intro⟩, step3304⟩, True.intro⟩, step3305⟩, step3306⟩, step3307⟩, step3308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3309 : Forces 16 158 11 [1,3,0,0,9,0,6,0,8,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

end Pure16L158
