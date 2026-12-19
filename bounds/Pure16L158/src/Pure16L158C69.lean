import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1372 : Forces 16 158 10 [1,3,0,0,8,9,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xfbefbecae5a0e290612828f34618830c2),(1,p 0xfbefb6caa520e290612828f34518828c2),(1,p 0xfb2baa99084091c318818c2)] ?_
  decide +kernel

theorem step1373 : Forces 16 158 10 [1,3,0,0,8,0,6,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(221,p 0xfbefbec96940b49ca94629134618830c2),(664,p 0xfbefb2b96940a49c990628d2c518828c2),(88,p 0xfbefb2b94940a49c890628d2c518828c2),(45,p 0xfbecaea94940949c88e628b24318818c2),(88,p 0x7d95d525291e318a1c318818c2),(44,p 0xd98c60a528318c1c318818c2)] ?_
  decide +kernel

theorem step3228 : Forces 16 158 11 [1,3,0,0,8,0,6,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbefbe62925cb41ca92628f34618830c2),(4,p 0xfbefb662925ca41c990628f34518828c2),(4,p 0xfbecae5a9254941c88e628b24418820c2),(2,p 0x3ecae529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7135 : Forces 16 158 12 [1,3,10,0,8,0,6,0,9,0,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step7136 : Forces 16 158 12 [1,3,10,11,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step7137 : Forces 16 158 12 [1,3,10,0,8,11,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(317,p 0x3efbef98a4972d0714830941478e41872083902),(318,p 0x3efbed98a497290714830941478e41862083102),(476,p 0xfb2b94a5084202108),(1587,p 0x6d95ca5284210)] ?_
  decide +kernel

theorem step7138 : Forces 16 158 12 [1,3,10,0,8,0,6,11,9,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x3efbec98a48b5205a8e4c931478a41852082902),(666,p 0x1f7d95cb524529044731458841842082102)] ?_
  decide +kernel

theorem step12637 : Forces 16 158 13 [1,3,10,0,8,0,6,0,9,11,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step12638 : Forces 16 158 13 [1,3,10,12,8,0,6,0,9,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step12639 : Forces 16 158 13 [1,3,10,0,8,12,6,0,9,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step12640 : Forces 16 158 13 [1,3,10,0,8,0,6,12,9,11,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step22098 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,11,12,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22099 : Forces 16 158 16 [1,3,10,15,8,0,6,0,9,11,12,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step22100 : Forces 16 158 16 [1,3,10,0,8,15,6,0,9,11,12,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step22101 : Forces 16 158 16 [1,3,10,0,8,0,6,15,9,11,12,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x3ef9ec58d62863124c831478c41852082902),(217,p 0x3e63183c63142108)] ?_
  decide +kernel

theorem step22102 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,11,12,15,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(271,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(270,p 0x7cf6b07b5635aa2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step22103 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,11,12,0,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20119 : Forces 16 158 15 [1,3,10,0,8,0,6,0,9,11,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step22098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22099⟩, True.intro⟩, step22100⟩, True.intro⟩, step22101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22102⟩, step22103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17607 : Forces 16 158 14 [1,3,10,0,8,0,6,0,9,11,12,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20119
  decide +kernel

theorem step12641 : Forces 16 158 13 [1,3,10,0,8,0,6,0,9,11,12,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17607
  decide +kernel

theorem step22104 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,11,0,12,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step22105 : Forces 16 158 16 [1,3,10,15,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step23954 : Forces 16 158 17 [1,3,10,0,8,15,6,0,9,11,0,12,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d0714830941478c41862083102),(4,p 0xf9ed61f356a18b497290712830841478c41852082902),(4,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(2,p 0x3dad16b5884202108)] ?_
  decide +kernel

theorem step23955 : Forces 16 158 17 [1,3,10,16,8,15,6,0,9,11,0,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step23956 : Forces 16 158 17 [1,3,10,0,8,15,6,16,9,11,0,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf6b0d98b50b5a468a41852082902),(2,p 0xd6b45ad6)] ?_
  decide +kernel

theorem step23957 : Forces 16 158 17 [1,3,10,0,8,15,6,0,9,11,16,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf6b07b563daa1ad4992d0714830a41478e41872083902),(1,p 0xd6b44210)] ?_
  decide +kernel

theorem step23958 : Forces 16 158 17 [1,3,10,0,8,15,6,0,9,11,0,12,16,5,2] [] Required := by
  refine collision 4 6 12 15 23 ?_
  decide +kernel

theorem step22106 : Forces 16 158 16 [1,3,10,0,8,15,6,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step23954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23956⟩, True.intro⟩, True.intro⟩, step23957⟩, True.intro⟩, step23958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22107 : Forces 16 158 16 [1,3,10,0,8,0,6,15,9,11,0,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b5874c5a862d24c831468a41852082902),(1,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step22108 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,11,15,12,0,5,2] [] Required := by
  refine priced 10003 [(233,p 0xf9ed60f6ac7b543da9325a0e54a31478e41872083902),(232,p 0x3e7b583dab2e520e4c831468a41852082902),(465,p 0x3e7b583dab2a520e4c831468a41852082902),(233,p 0xd6b4318c)] ?_
  decide +kernel

theorem step22109 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,11,0,12,15,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step20120 : Forces 16 158 15 [1,3,10,0,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step22104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22105⟩, True.intro⟩, step22106⟩, True.intro⟩, step22107⟩, True.intro⟩, True.intro⟩, step22108⟩, True.intro⟩, step22109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17608 : Forces 16 158 14 [1,3,10,0,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20120
  decide +kernel

theorem step12642 : Forces 16 158 13 [1,3,10,0,8,0,6,0,9,11,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17608
  decide +kernel

theorem step12643 : Forces 16 158 13 [1,3,10,0,8,0,6,0,9,11,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step7139 : Forces 16 158 12 [1,3,10,0,8,0,6,0,9,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12638⟩, True.intro⟩, step12639⟩, True.intro⟩, step12640⟩, True.intro⟩, True.intro⟩, step12641⟩, step12642⟩, step12643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12644 : Forces 16 158 13 [1,3,10,0,8,0,6,0,9,0,11,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step12645 : Forces 16 158 13 [1,3,10,12,8,0,6,0,9,0,11,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step12646 : Forces 16 158 13 [1,3,10,0,8,12,6,0,9,0,11,0,0,5,2] [] Required := by
  refine priced 80 [(3,p 0x1f7cf62cf98a4972d0714830941478c41862083102),(3,p 0x1f7cf62cd98a497290712830941478c41862083102),(2,p 0x7db318b2e52924c841c2108),(2,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step12647 : Forces 16 158 13 [1,3,10,0,8,0,6,12,9,0,11,0,0,5,2] [] Required := by
  refine priced 10003 [(247,p 0x1f7cf62cc98a48b5205a8e4c931478c41862083102),(741,p 0x1f7cf62cc98a48b520528e4c931468a41852082902),(123,p 0x1f318c14a5063182108),(741,p 0xd6b45294)] ?_
  decide +kernel

theorem step22110 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,12,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22111 : Forces 16 158 16 [1,3,10,15,8,0,6,0,9,12,11,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step22112 : Forces 16 158 16 [1,3,10,0,8,15,6,0,9,12,11,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step22113 : Forces 16 158 16 [1,3,10,0,8,0,6,15,9,12,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step22114 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,12,11,15,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xf9ed60f6ac7b543da932620e54a31488e41872083902),(271,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(270,p 0x7cf6b07b5635aa2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step23959 : Forces 16 158 17 [1,3,10,0,8,0,6,0,9,12,11,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23960 : Forces 16 158 17 [1,3,10,16,8,0,6,0,9,12,11,0,15,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d072a498a1cc40c61863083182),(4,p 0xf9ec58d62863125ca41c99062873103186),(4,p 0xf98c595250722398a),(2,p 0x18c608420318c)] ?_
  decide +kernel

theorem step23961 : Forces 16 158 17 [1,3,10,0,8,16,6,0,9,12,11,0,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step23962 : Forces 16 158 17 [1,3,10,0,8,0,6,16,9,12,11,0,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step23963 : Forces 16 158 17 [1,3,10,0,8,0,6,0,9,12,11,16,15,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22115 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,12,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step23959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23960⟩, True.intro⟩, step23961⟩, True.intro⟩, step23962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20121 : Forces 16 158 15 [1,3,10,0,8,0,6,0,9,12,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22111⟩, True.intro⟩, step22112⟩, True.intro⟩, step22113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22114⟩, step22115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17609 : Forces 16 158 14 [1,3,10,0,8,0,6,0,9,12,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20121
  decide +kernel

theorem step12648 : Forces 16 158 13 [1,3,10,0,8,0,6,0,9,12,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step17609
  decide +kernel

theorem step12649 : Forces 16 158 13 [1,3,10,0,8,0,6,0,9,0,11,12,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step22116 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,0,11,0,12,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22117 : Forces 16 158 16 [1,3,10,15,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x1f3d8b3662925ca41c99062873103186),(4,p 0x7cc62cb96a495250722398a),(2,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step22118 : Forces 16 158 16 [1,3,10,0,8,15,6,0,9,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step22119 : Forces 16 158 16 [1,3,10,0,8,0,6,15,9,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5063182108)] ?_
  decide +kernel

theorem step23964 : Forces 16 158 17 [1,3,10,0,8,0,6,0,9,15,11,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23965 : Forces 16 158 17 [1,3,10,16,8,0,6,0,9,15,11,0,12,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step23966 : Forces 16 158 17 [1,3,10,0,8,16,6,0,9,15,11,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step23967 : Forces 16 158 17 [1,3,10,0,8,0,6,16,9,15,11,0,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63144c831468a41852082902)] ?_
  decide +kernel

theorem step23968 : Forces 16 158 17 [1,3,10,0,8,0,6,0,9,15,11,16,12,5,2] [] Required := by
  refine collision 8 11 11 15 35 ?_
  decide +kernel

theorem step22120 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,15,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step23964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23965⟩, True.intro⟩, step23966⟩, True.intro⟩, step23967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22121 : Forces 16 158 16 [1,3,10,0,8,0,6,0,9,0,11,15,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x192d492a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step20122 : Forces 16 158 15 [1,3,10,0,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step22116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22117⟩, True.intro⟩, step22118⟩, True.intro⟩, step22119⟩, True.intro⟩, step22120⟩, True.intro⟩, step22121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17610 : Forces 16 158 14 [1,3,10,0,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step20122
  decide +kernel

theorem step12650 : Forces 16 158 13 [1,3,10,0,8,0,6,0,9,0,11,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step17610
  decide +kernel

theorem step7140 : Forces 16 158 12 [1,3,10,0,8,0,6,0,9,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step12644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12645⟩, True.intro⟩, step12646⟩, True.intro⟩, step12647⟩, True.intro⟩, step12648⟩, True.intro⟩, step12649⟩, step12650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7141 : Forces 16 158 12 [1,3,10,0,8,0,6,0,9,0,0,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b587d931492a520e4c831478a41852082902),(1,p 0xd6b4b94a508420318c)] ?_
  decide +kernel

theorem step7142 : Forces 16 158 12 [1,3,10,0,8,0,6,0,9,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x657294a1084063182108)] ?_
  decide +kernel

theorem step3229 : Forces 16 158 11 [1,3,10,0,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7136⟩, True.intro⟩, step7137⟩, True.intro⟩, step7138⟩, True.intro⟩, step7139⟩, step7140⟩, step7141⟩, step7142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3230 : Forces 16 158 11 [1,3,0,10,8,0,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x7df7db31492e520e4c8314398834518828c2),(1,p 0x7df6572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step3231 : Forces 16 158 11 [1,3,0,0,8,10,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x7df7df3d49325a0e29061482933c718838c2),(425,p 0x7df7df31492e5a0e290612828f34618830c2),(177,p 0x7df7d931492a520e250612828f34518828c2),(35,p 0x3efb2a94a493250710830b1c318818c2),(36,p 0x3edaea94a493250710830b1c318818c2),(35,p 0x3edaea94a493210710830b1c318818c2),(407,p 0x1f657294a1084091c318818c2)] ?_
  decide +kernel

theorem step3232 : Forces 16 158 11 [1,3,0,0,8,0,6,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x7df7db314916a40b51c992628f2c518828c2),(1,p 0x7df7d92d4916a40a51c992628f2c518828c2),(1,p 0x7df7d92d4916a40a51c992628d2c518828c2),(1,p 0x3efb2b96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step7143 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12651 : Forces 16 158 13 [1,3,11,0,8,0,6,0,9,10,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step12652 : Forces 16 158 13 [1,3,11,12,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step12653 : Forces 16 158 13 [1,3,11,0,8,12,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10004 [(114,p 0x1f7df3d6a18b4972d0714830a41488e41872083902),(454,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(114,p 0x1f7df356a18b4972d0714830941478c41862083102),(113,p 0xfb25ad64c841c2108),(569,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step12654 : Forces 16 158 13 [1,3,11,0,8,0,6,12,9,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(413,p 0x1f7df356a18b48b5a05ace54931468a41852082902),(661,p 0xfbed98b50b5a45ad04c831468a41852082902),(83,p 0xfb25ad63c63142108),(248,p 0x3ec96b5863182108),(83,p 0x1f64b5ac318c)] ?_
  decide +kernel

theorem step17611 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,10,12,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17612 : Forces 16 158 14 [1,3,11,13,8,0,6,0,9,10,12,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a18c4972d072a498a1cc40c61863083182),(4,p 0x3ef9ec58d62863125ca41c99062873103186),(4,p 0x3ef98c595250722398a),(2,p 0xf98c608420318c)] ?_
  decide +kernel

theorem step17613 : Forces 16 158 14 [1,3,11,0,8,13,6,0,9,10,12,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17614 : Forces 16 158 14 [1,3,11,0,8,0,6,13,9,10,12,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step17615 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,10,12,13,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23969 : Forces 16 158 17 [1,3,11,0,8,0,6,0,9,10,12,0,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23970 : Forces 16 158 17 [1,3,11,16,8,0,6,0,9,10,12,0,13,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step23971 : Forces 16 158 17 [1,3,11,0,8,16,6,0,9,10,12,0,13,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step23972 : Forces 16 158 17 [1,3,11,0,8,0,6,16,9,10,12,0,13,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step23973 : Forces 16 158 17 [1,3,11,0,8,0,6,0,9,10,12,16,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22122 : Forces 16 158 16 [1,3,11,0,8,0,6,0,9,10,12,0,13,5,2] [] Required := by
  refine splitGap ?_ step23969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23970⟩, True.intro⟩, step23971⟩, True.intro⟩, step23972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20123 : Forces 16 158 15 [1,3,11,0,8,0,6,0,9,10,12,0,13,5,2] [] Required := by
  refine advance 0 3 ?_ step22122
  decide +kernel

theorem step17616 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,10,12,0,13,5,2] [] Required := by
  refine advance 1 3 ?_ step20123
  decide +kernel

theorem step12655 : Forces 16 158 13 [1,3,11,0,8,0,6,0,9,10,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step17611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17612⟩, True.intro⟩, step17613⟩, True.intro⟩, step17614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17615⟩, step17616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17617 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,10,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17618 : Forces 16 158 14 [1,3,11,13,8,0,6,0,9,10,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17619 : Forces 16 158 14 [1,3,11,0,8,13,6,0,9,10,0,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17620 : Forces 16 158 14 [1,3,11,0,8,0,6,13,9,10,0,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17621 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,10,13,12,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step23974 : Forces 16 158 17 [1,3,11,0,8,0,6,0,9,10,0,12,13,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3e7ad431692e5a0e54931478c41862083102),(4,p 0x3e6ad431692e520e4c831478c41852082902),(4,p 0x325ad42d692a4a0e44731458841842082102),(2,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step23975 : Forces 16 158 17 [1,3,11,16,8,0,6,0,9,10,0,12,13,5,2] [] Required := by
  refine collision 1 4 11 14 30 ?_
  decide +kernel

theorem step23976 : Forces 16 158 17 [1,3,11,0,8,16,6,0,9,10,0,12,13,5,2] [] Required := by
  refine collision 4 7 11 14 30 ?_
  decide +kernel

theorem step23977 : Forces 16 158 17 [1,3,11,0,8,0,6,16,9,10,0,12,13,5,2] [] Required := by
  refine collision 7 9 11 13 25 ?_
  decide +kernel

theorem step23978 : Forces 16 158 17 [1,3,11,0,8,0,6,0,9,10,16,12,13,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22123 : Forces 16 158 16 [1,3,11,0,8,0,6,0,9,10,0,12,13,5,2] [] Required := by
  refine splitGap ?_ step23974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23975⟩, True.intro⟩, step23976⟩, True.intro⟩, step23977⟩, True.intro⟩, True.intro⟩, step23978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20124 : Forces 16 158 15 [1,3,11,0,8,0,6,0,9,10,0,12,13,5,2] [] Required := by
  refine advance 0 3 ?_ step22123
  decide +kernel

theorem step17622 : Forces 16 158 14 [1,3,11,0,8,0,6,0,9,10,0,12,13,5,2] [] Required := by
  refine advance 1 3 ?_ step20124
  decide +kernel

theorem step12656 : Forces 16 158 13 [1,3,11,0,8,0,6,0,9,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step17617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17618⟩, True.intro⟩, step17619⟩, True.intro⟩, step17620⟩, True.intro⟩, True.intro⟩, step17621⟩, True.intro⟩, step17622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12657 : Forces 16 158 13 [1,3,11,0,8,0,6,0,9,10,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step7144 : Forces 16 158 12 [1,3,11,0,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12652⟩, True.intro⟩, step12653⟩, True.intro⟩, step12654⟩, True.intro⟩, True.intro⟩, step12655⟩, step12656⟩, step12657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7145 : Forces 16 158 12 [1,3,0,11,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step7146 : Forces 16 158 12 [1,3,0,0,8,11,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step7147 : Forces 16 158 12 [1,3,0,0,8,0,6,11,9,10,0,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x3efbe62d4316916b40b59c992628f2c518828c2),(666,p 0xfbec96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step12658 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,11,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(4,p 0x3ef9ec58d62863125ca41c990628f34518828c2),(4,p 0xfbe631654941c88e628b24418820c2),(2,p 0x3e631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17623 : Forces 16 158 14 [1,3,12,0,8,0,6,0,9,10,11,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step17624 : Forces 16 158 14 [1,3,12,13,8,0,6,0,9,10,11,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step17625 : Forces 16 158 14 [1,3,12,0,8,13,6,0,9,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step17626 : Forces 16 158 14 [1,3,12,0,8,0,6,13,9,10,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17627 : Forces 16 158 14 [1,3,12,0,8,0,6,0,9,10,11,13,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step20125 : Forces 16 158 15 [1,3,12,0,8,0,6,0,9,10,11,0,13,5,2] [14] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step20126 : Forces 16 158 15 [1,3,12,14,8,0,6,0,9,10,11,0,13,5,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step20127 : Forces 16 158 15 [1,3,12,0,8,14,6,0,9,10,11,0,13,5,2] [] Required := by
  refine collision 5 7 12 15 20 ?_
  decide +kernel

theorem step20128 : Forces 16 158 15 [1,3,12,0,8,0,6,14,9,10,11,0,13,5,2] [] Required := by
  refine collision 6 8 12 15 20 ?_
  decide +kernel

theorem step20129 : Forces 16 158 15 [1,3,12,0,8,0,6,0,9,10,11,14,13,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e54931478c41862083102),(4,p 0x2e520e4c831478c41852082902),(4,p 0x2a4a0e44731458841842082102),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step17628 : Forces 16 158 14 [1,3,12,0,8,0,6,0,9,10,11,0,13,5,2] [] Required := by
  refine splitGap ?_ step20125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20126⟩, True.intro⟩, step20127⟩, True.intro⟩, step20128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12659 : Forces 16 158 13 [1,3,12,0,8,0,6,0,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step17623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17624⟩, True.intro⟩, step17625⟩, True.intro⟩, step17626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17627⟩, step17628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12660 : Forces 16 158 13 [1,3,0,12,8,0,6,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 10002 [(61,p 0x1f7cf62c6b1431892e5a0e54931441883c718838c2),(62,p 0x1f7cf62c6b1431892e5a0e4c8314398834518828c2),(736,p 0x1f7cf62c6b1431892e520e4c8314398834518828c2),(61,p 0xfbe6316318a2e520e4c831439882c518828c2),(62,p 0x7db318b2e520e44731431882c518828c2)] ?_
  decide +kernel

theorem step12661 : Forces 16 158 13 [1,3,0,0,8,12,6,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x1f7cf62c7b1431892e5a0e290612828f34618830c2),(370,p 0x1f318c1084091c318818c2)] ?_
  decide +kernel

theorem step12662 : Forces 16 158 13 [1,3,0,0,8,0,6,12,9,10,11,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step12663 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,11,12,0,5,2] [] Required := by
  refine priced 10003 [(85,p 0x1f3dac1ed58f6a87b5264c41ca92628f34618830c2),(257,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(85,p 0xf9ed60f6ac7b545cb41ca92628f34518828c2),(342,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(86,p 0xf9ed60f6ac6b545ca41c990628f2c518828c2),(342,p 0xd6b418c6)] ?_
  decide +kernel

theorem step12664 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,11,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step7148 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step12658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12659⟩, step12660⟩, True.intro⟩, step12661⟩, True.intro⟩, step12662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12663⟩, step12664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12665 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step17629 : Forces 16 158 14 [1,3,12,0,8,0,6,0,9,10,0,11,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step17630 : Forces 16 158 14 [1,3,12,13,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step17631 : Forces 16 158 14 [1,3,12,0,8,13,6,0,9,10,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17632 : Forces 16 158 14 [1,3,12,0,8,0,6,13,9,10,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step17633 : Forces 16 158 14 [1,3,12,0,8,0,6,0,9,10,13,11,0,5,2] [] Required := by
  refine priced 9999 [(108,p 0xf9ed60f6ac7b5439a9325a0e54931478c41862083102),(215,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(107,p 0x7cf6b07b563daa2e5a0e54931478c41852082902),(323,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(107,p 0x7cf6b07b5635aa2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step17634 : Forces 16 158 14 [1,3,12,0,8,0,6,0,9,10,0,11,13,5,2] [] Required := by
  refine priced 10001 [(789,p 0x3e6ad431692a520e4c831478a41852082902),(264,p 0x3662d42d692a520e44731458a41842082102),(526,p 0x2d6b22420e3c63142108)] ?_
  decide +kernel

theorem step12666 : Forces 16 158 13 [1,3,12,0,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step17629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17630⟩, True.intro⟩, step17631⟩, True.intro⟩, step17632⟩, True.intro⟩, True.intro⟩, step17633⟩, True.intro⟩, step17634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12667 : Forces 16 158 13 [1,3,0,12,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(831,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(66,p 0x1f3dac325ad42d692a520e4c831439882c518828c2),(33,p 0x1f3dac325ad42d692a520e4c831439882c418820c2),(67,p 0x1f3dac325ad42d692a4a0e44731439882c418820c2),(66,p 0x7cf6b0c96b515250722398a24418820c2)] ?_
  decide +kernel

theorem step12668 : Forces 16 158 13 [1,3,0,0,8,12,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 2501 [(125,p 0x1f3dac3e7ad43d69325a0e29061482913c718838c2),(14,p 0x1f3dac3e6ad431692e520e290612828f34618830c2),(97,p 0xf9cd60b5ac990838b1c318818c2)] ?_
  decide +kernel

theorem step12669 : Forces 16 158 13 [1,3,0,0,8,0,6,12,9,10,0,11,0,5,2] [] Required := by
  refine priced 10004 [(148,p 0x1f3dac3e7ad4356918b40b59ca9462913c618830c2),(237,p 0xf9ed61f356a18b48b5a0990628d2c518828c2),(562,p 0x7cf6b0d98b50c5a4990628d2c518828c2),(207,p 0x7cf6b0c96b50b5a478e628b1c318818c2),(89,p 0x3e7b5864b5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step12670 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,12,11,0,5,2] [] Required := by
  refine priced 10003 [(85,p 0x1f3dac1ed58f6a87b5264c41ca92628f34618830c2),(257,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(85,p 0xf9ed60f6ac7b545cb41ca92628f34518828c2),(342,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(86,p 0xf9ed60f6ac6b545ca41c990628f2c518828c2),(342,p 0xd6b418c6)] ?_
  decide +kernel

theorem step12671 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,0,11,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step7149 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step12665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12666⟩, step12667⟩, True.intro⟩, step12668⟩, True.intro⟩, step12669⟩, True.intro⟩, True.intro⟩, step12670⟩, True.intro⟩, step12671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12672 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step12673 : Forces 16 158 13 [1,3,12,0,8,0,6,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step12674 : Forces 16 158 13 [1,3,0,12,8,0,6,0,9,10,0,0,11,5,2] [] Required := by
  refine priced 10001 [(286,p 0xfbe7ad435692e5a0e549314418834618830c2),(143,p 0xfbe6ad431692e520e4c8314398834518828c2),(142,p 0xfbe6ad42d692e520e4c831439882c518828c2),(143,p 0xfb662d42d692e520e44731439882c518828c2),(286,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step12675 : Forces 16 158 13 [1,3,0,0,8,12,6,0,9,10,0,0,11,5,2] [] Required := by
  refine collision 5 7 12 15 18 ?_
  decide +kernel

theorem step12676 : Forces 16 158 13 [1,3,0,0,8,0,6,12,9,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 12 15 18 ?_
  decide +kernel

theorem step17635 : Forces 16 158 14 [1,3,0,0,8,0,6,0,9,10,12,0,11,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step17636 : Forces 16 158 14 [1,3,13,0,8,0,6,0,9,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 12 14 16 ?_
  decide +kernel

theorem step17637 : Forces 16 158 14 [1,3,0,13,8,0,6,0,9,10,12,0,11,5,2] [] Required := by
  refine priced 10006 [(78,p 0x7cf62c7b1431892e5a0e54a31441883c718838c2),(77,p 0x7cf62c6b1431892e5a0e4c8314398834518828c2),(620,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(78,p 0x3e6b16318a2e520e4c831439882c518828c2),(77,p 0x1f318b2a520e44731431882c518828c2),(78,p 0xf98c595250722398a24418820c2)] ?_
  decide +kernel

theorem step17638 : Forces 16 158 14 [1,3,0,0,8,13,6,0,9,10,12,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step17639 : Forces 16 158 14 [1,3,0,0,8,0,6,13,9,10,12,0,11,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step17640 : Forces 16 158 14 [1,3,0,0,8,0,6,0,9,10,12,13,11,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step12677 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step17635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17636⟩, step17637⟩, True.intro⟩, step17638⟩, True.intro⟩, step17639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12678 : Forces 16 158 13 [1,3,0,0,8,0,6,0,9,10,0,12,11,5,2] [] Required := by
  refine priced 9999 [(833,p 0x7cd5a862d254a41c990628f2c518828c2),(834,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7150 : Forces 16 158 12 [1,3,0,0,8,0,6,0,9,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step12672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12673⟩, step12674⟩, True.intro⟩, step12675⟩, True.intro⟩, step12676⟩, True.intro⟩, True.intro⟩, step12677⟩, step12678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3233 : Forces 16 158 11 [1,3,0,0,8,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7144⟩, step7145⟩, True.intro⟩, step7146⟩, True.intro⟩, step7147⟩, True.intro⟩, True.intro⟩, step7148⟩, step7149⟩, step7150⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
