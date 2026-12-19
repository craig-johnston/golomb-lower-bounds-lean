import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7111 : Forces 16 158 12 [1,3,9,0,8,0,6,0,10,0,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step7112 : Forces 16 158 12 [1,3,9,11,8,0,6,0,10,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step7113 : Forces 16 158 12 [1,3,9,0,8,11,6,0,10,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(235,p 0x3efbef98a4972d0714830941478e41862083102),(236,p 0x3efbef98a4972d0714830941478c41862083102),(235,p 0x3efbec98a497290714830941478c41862083102),(588,p 0xfb2b94a5084202108),(471,p 0x1b64b5ac4210)] ?_
  decide +kernel

theorem step7114 : Forces 16 158 12 [1,3,9,0,8,0,6,11,10,0,0,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x3efbec98a48b5205a8e4c931478a41852082902),(666,p 0x1f7d95cb524529044731458841842082102)] ?_
  decide +kernel

theorem step20077 : Forces 16 158 15 [1,3,9,0,8,0,6,0,10,11,0,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step20078 : Forces 16 158 15 [1,3,9,14,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step20079 : Forces 16 158 15 [1,3,9,0,8,14,6,0,10,11,0,0,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(810,p 0x3ec96b5884202108),(541,p 0x1b64b5ac4210)] ?_
  decide +kernel

theorem step20080 : Forces 16 158 15 [1,3,9,0,8,0,6,14,10,11,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x7df64c5a85ad244831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step22044 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,11,14,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22045 : Forces 16 158 16 [1,3,9,15,8,0,6,0,10,11,14,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 35 ?_
  decide +kernel

theorem step22046 : Forces 16 158 16 [1,3,9,0,8,15,6,0,10,11,14,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step22047 : Forces 16 158 16 [1,3,9,0,8,0,6,15,10,11,14,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step23904 : Forces 16 158 17 [1,3,9,0,8,0,6,0,10,11,14,15,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(4,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(4,p 0x1f3dac2a4a0e44731458841842082102),(2,p 0x3dad1084063182108)] ?_
  decide +kernel

theorem step23905 : Forces 16 158 17 [1,3,9,16,8,0,6,0,10,11,14,15,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step23906 : Forces 16 158 17 [1,3,9,0,8,16,6,0,10,11,14,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x7cf6b07b563daa1ad4992d0714830a41478e41872083902),(1,p 0xd6b44210)] ?_
  decide +kernel

theorem step23907 : Forces 16 158 17 [1,3,9,0,8,0,6,16,10,11,14,15,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b5844731458a41852082902),(2,p 0xd6b4318c)] ?_
  decide +kernel

theorem step23908 : Forces 16 158 17 [1,3,9,0,8,0,6,0,10,11,14,15,16,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step22048 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,11,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step23904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23905⟩, True.intro⟩, step23906⟩, True.intro⟩, step23907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23909 : Forces 16 158 17 [1,3,9,0,8,0,6,0,10,11,14,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23910 : Forces 16 158 17 [1,3,9,16,8,0,6,0,10,11,14,0,15,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step23911 : Forces 16 158 17 [1,3,9,0,8,16,6,0,10,11,14,0,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step23912 : Forces 16 158 17 [1,3,9,0,8,0,6,16,10,11,14,0,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step25552 : Forces 16 158 18 [1,3,9,0,8,0,6,0,10,11,14,16,15,5,2] [17] Required := by
  refine priced 118 [(4,p 0x2e5a0e54931478c41862083102),(4,p 0x2e520e4c831478c41852082902),(4,p 0x2a4a0e44731458841842082102),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step25553 : Forces 16 158 18 [1,3,9,17,8,0,6,0,10,11,14,16,15,5,2] [] Required := by
  refine collision 0 5 11 15 38 ?_
  decide +kernel

theorem step25554 : Forces 16 158 18 [1,3,9,0,8,17,6,0,10,11,14,16,15,5,2] [] Required := by
  refine collision 4 7 11 13 31 ?_
  decide +kernel

theorem step25555 : Forces 16 158 18 [1,3,9,0,8,0,6,17,10,11,14,16,15,5,2] [] Required := by
  refine collision 7 10 11 15 38 ?_
  decide +kernel

theorem step23913 : Forces 16 158 17 [1,3,9,0,8,0,6,0,10,11,14,16,15,5,2] [] Required := by
  refine splitGap ?_ step25552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25553⟩, True.intro⟩, step25554⟩, True.intro⟩, step25555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22049 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,11,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step23909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23910⟩, True.intro⟩, step23911⟩, True.intro⟩, step23912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20081 : Forces 16 158 15 [1,3,9,0,8,0,6,0,10,11,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step22044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22045⟩, True.intro⟩, step22046⟩, True.intro⟩, step22047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22048⟩, step22049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20082 : Forces 16 158 15 [1,3,9,0,8,0,6,0,10,11,0,14,0,5,2] [] Required := by
  refine priced 10002 [(192,p 0x1f3dac3e7ad435692e5a0e54931478e41872083902),(770,p 0x1f3dac3662d42d692a520e44731468a41852082902),(2115,p 0x35ad16b588420318c)] ?_
  decide +kernel

theorem step20083 : Forces 16 158 15 [1,3,9,0,8,0,6,0,10,11,0,0,14,5,2] [] Required := by
  refine collision 8 10 12 15 21 ?_
  decide +kernel

theorem step17601 : Forces 16 158 14 [1,3,9,0,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20078⟩, True.intro⟩, step20079⟩, True.intro⟩, step20080⟩, True.intro⟩, True.intro⟩, step20081⟩, step20082⟩, step20083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12631 : Forces 16 158 13 [1,3,9,0,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17601
  decide +kernel

theorem step7115 : Forces 16 158 12 [1,3,9,0,8,0,6,0,10,11,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12631
  decide +kernel

theorem step20084 : Forces 16 158 15 [1,3,9,0,8,0,6,0,10,0,11,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step20085 : Forces 16 158 15 [1,3,9,14,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step20086 : Forces 16 158 15 [1,3,9,0,8,14,6,0,10,0,11,0,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x1f7cf62ce98a4972d0714830941478e41872083902),(238,p 0x1f7cf62cc98a495290712830841478a41852082902),(1667,p 0xd98c60a5284210),(238,p 0x6cc6305294)] ?_
  decide +kernel

theorem step20087 : Forces 16 158 15 [1,3,9,0,8,0,6,14,10,0,11,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f7ce62cc96a48b520528e4c831468a41852082902),(1,p 0xd98c60a528318c)] ?_
  decide +kernel

theorem step22050 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,14,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22051 : Forces 16 158 16 [1,3,9,15,8,0,6,0,10,14,11,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 35 ?_
  decide +kernel

theorem step22052 : Forces 16 158 16 [1,3,9,0,8,15,6,0,10,14,11,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xfbe7b163d8a18c4972d0714830941478e41872083902),(3,p 0x6cc6304210)] ?_
  decide +kernel

theorem step22053 : Forces 16 158 16 [1,3,9,0,8,0,6,15,10,14,11,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step22054 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,14,11,15,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(1,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step23914 : Forces 16 158 17 [1,3,9,0,8,0,6,0,10,14,11,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23915 : Forces 16 158 17 [1,3,9,16,8,0,6,0,10,14,11,0,15,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step23916 : Forces 16 158 17 [1,3,9,0,8,16,6,0,10,14,11,0,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step23917 : Forces 16 158 17 [1,3,9,0,8,0,6,16,10,14,11,0,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step23918 : Forces 16 158 17 [1,3,9,0,8,0,6,0,10,14,11,16,15,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22055 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,14,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step23914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23915⟩, True.intro⟩, step23916⟩, True.intro⟩, step23917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20088 : Forces 16 158 15 [1,3,9,0,8,0,6,0,10,14,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22051⟩, True.intro⟩, step22052⟩, True.intro⟩, step22053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22054⟩, step22055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20089 : Forces 16 158 15 [1,3,9,0,8,0,6,0,10,0,11,14,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step22056 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,0,11,0,14,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22057 : Forces 16 158 16 [1,3,9,15,8,0,6,0,10,0,11,0,14,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x1f3d8b3662925ca41c99062873103186),(4,p 0x7cc62cb96a495250722398a),(2,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step22058 : Forces 16 158 16 [1,3,9,0,8,15,6,0,10,0,11,0,14,5,2] [] Required := by
  refine collision 5 7 12 15 21 ?_
  decide +kernel

theorem step22059 : Forces 16 158 16 [1,3,9,0,8,0,6,15,10,0,11,0,14,5,2] [] Required := by
  refine collision 6 8 12 15 21 ?_
  decide +kernel

theorem step23919 : Forces 16 158 17 [1,3,9,0,8,0,6,0,10,15,11,0,14,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23920 : Forces 16 158 17 [1,3,9,16,8,0,6,0,10,15,11,0,14,5,2] [] Required := by
  refine collision 1 5 8 11 36 ?_
  decide +kernel

theorem step25556 : Forces 16 158 18 [1,3,9,0,8,16,6,0,10,15,11,0,14,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step25557 : Forces 16 158 18 [1,3,9,17,8,16,6,0,10,15,11,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step26059 : Forces 16 158 19 [1,3,9,0,8,16,6,17,10,15,11,0,14,5,2] [18] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c62478c41862083102),(4,p 0x1f3d8b1ac50c62478c41852082902),(4,p 0x7cc62c58841842082102),(2,p 0xc6302108)] ?_
  decide +kernel

theorem step26060 : Forces 16 158 19 [1,3,9,18,8,16,6,17,10,15,11,0,14,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step26061 : Forces 16 158 19 [1,3,9,0,8,16,6,17,10,15,11,18,14,5,2] [] Required := by
  refine collision 5 8 11 15 39 ?_
  decide +kernel

theorem step25558 : Forces 16 158 18 [1,3,9,0,8,16,6,17,10,15,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step26059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25559 : Forces 16 158 18 [1,3,9,0,8,16,6,0,10,15,11,17,14,5,2] [] Required := by
  refine collision 8 11 11 14 36 ?_
  decide +kernel

theorem step23921 : Forces 16 158 17 [1,3,9,0,8,16,6,0,10,15,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step25556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23922 : Forces 16 158 17 [1,3,9,0,8,0,6,16,10,15,11,0,14,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step23923 : Forces 16 158 17 [1,3,9,0,8,0,6,0,10,15,11,16,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22060 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,15,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step23919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23920⟩, True.intro⟩, step23921⟩, True.intro⟩, step23922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22061 : Forces 16 158 16 [1,3,9,0,8,0,6,0,10,0,11,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x192d492a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step20090 : Forces 16 158 15 [1,3,9,0,8,0,6,0,10,0,11,0,14,5,2] [] Required := by
  refine splitGap ?_ step22056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22057⟩, True.intro⟩, step22058⟩, True.intro⟩, step22059⟩, True.intro⟩, step22060⟩, True.intro⟩, step22061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17602 : Forces 16 158 14 [1,3,9,0,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20085⟩, True.intro⟩, step20086⟩, True.intro⟩, step20087⟩, True.intro⟩, step20088⟩, True.intro⟩, step20089⟩, step20090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12632 : Forces 16 158 13 [1,3,9,0,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17602
  decide +kernel

theorem step7116 : Forces 16 158 12 [1,3,9,0,8,0,6,0,10,0,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12632
  decide +kernel

theorem step7117 : Forces 16 158 12 [1,3,9,0,8,0,6,0,10,0,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b587d931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step7118 : Forces 16 158 12 [1,3,9,0,8,0,6,0,10,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x657294a1084063182108)] ?_
  decide +kernel

theorem step3223 : Forces 16 158 11 [1,3,9,0,8,0,6,0,10,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7112⟩, True.intro⟩, step7113⟩, True.intro⟩, step7114⟩, True.intro⟩, step7115⟩, step7116⟩, step7117⟩, step7118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7119 : Forces 16 158 12 [1,3,9,0,8,0,6,0,0,10,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8cae5a0e54931478c41862083102),(4,p 0x7df7cd5a8cae520e4c831478c41852082902),(4,p 0x7df64b5a8baa4a0e44731458841842082102),(2,p 0x1f64b5ac99084063182108)] ?_
  decide +kernel

theorem step7120 : Forces 16 158 12 [1,3,9,11,8,0,6,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbe7ad46572d072a498a1cc40c61863083182),(4,p 0xfbef9ab5195ca41c99062873103186),(4,p 0x3efb25ad45d5250722398a),(2,p 0xfb25ad64c8420318c)] ?_
  decide +kernel

theorem step7121 : Forces 16 158 12 [1,3,9,0,8,11,6,0,0,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(116,p 0x3efbe7ad46572d0714830a41488e41872083902),(465,p 0x3efbe7ad46572d0714830941478c41862083102),(117,p 0x3efbe72d4657290714830941478c41862083102),(465,p 0xfb25ad64c84202108),(349,p 0x1b318c264210)] ?_
  decide +kernel

theorem step7122 : Forces 16 158 12 [1,3,9,0,8,0,6,11,0,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(159,p 0x3efbe7ad464c4a05a4e54a31488e41872083902),(158,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(635,p 0x3efb662d45ca4a0524e44831458a41852082902),(477,p 0x7592d6b1294863182108),(1111,p 0x36c96b5894a4318c)] ?_
  decide +kernel

theorem step20091 : Forces 16 158 15 [1,3,9,0,8,0,6,0,11,10,0,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step20092 : Forces 16 158 15 [1,3,9,14,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step20093 : Forces 16 158 15 [1,3,9,0,8,14,6,0,11,10,0,0,0,5,2] [] Required := by
  refine priced 10007 [(541,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(810,p 0x3ec96b5884202108),(541,p 0x1b64b5ac4210)] ?_
  decide +kernel

theorem step20094 : Forces 16 158 15 [1,3,9,0,8,0,6,14,11,10,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x7df64c5a85ad244831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step22062 : Forces 16 158 16 [1,3,9,0,8,0,6,0,11,10,14,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22063 : Forces 16 158 16 [1,3,9,15,8,0,6,0,11,10,14,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step22064 : Forces 16 158 16 [1,3,9,0,8,15,6,0,11,10,14,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step22065 : Forces 16 158 16 [1,3,9,0,8,0,6,15,11,10,14,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step23924 : Forces 16 158 17 [1,3,9,0,8,0,6,0,11,10,14,15,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(4,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(4,p 0x1f3dac2a4a0e44731458841842082102),(2,p 0x3dad1084063182108)] ?_
  decide +kernel

theorem step23925 : Forces 16 158 17 [1,3,9,16,8,0,6,0,11,10,14,15,0,5,2] [] Required := by
  refine collision 0 4 10 12 29 ?_
  decide +kernel

theorem step23926 : Forces 16 158 17 [1,3,9,0,8,16,6,0,11,10,14,15,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step23927 : Forces 16 158 17 [1,3,9,0,8,0,6,16,11,10,14,15,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x3e7b5844731458a41852082902),(2,p 0xd6b4318c)] ?_
  decide +kernel

theorem step23928 : Forces 16 158 17 [1,3,9,0,8,0,6,0,11,10,14,15,16,5,2] [] Required := by
  refine collision 8 10 12 14 21 ?_
  decide +kernel

theorem step22066 : Forces 16 158 16 [1,3,9,0,8,0,6,0,11,10,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step23924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23925⟩, True.intro⟩, step23926⟩, True.intro⟩, step23927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23929 : Forces 16 158 17 [1,3,9,0,8,0,6,0,11,10,14,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23930 : Forces 16 158 17 [1,3,9,16,8,0,6,0,11,10,14,0,15,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step23931 : Forces 16 158 17 [1,3,9,0,8,16,6,0,11,10,14,0,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step23932 : Forces 16 158 17 [1,3,9,0,8,0,6,16,11,10,14,0,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step25560 : Forces 16 158 18 [1,3,9,0,8,0,6,0,11,10,14,16,15,5,2] [17] Required := by
  refine priced 118 [(4,p 0x2e5a0e54931478c41862083102),(4,p 0x2e520e4c831478c41852082902),(4,p 0x2a4a0e44731458841842082102),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step25561 : Forces 16 158 18 [1,3,9,17,8,0,6,0,11,10,14,16,15,5,2] [] Required := by
  refine collision 0 5 11 15 38 ?_
  decide +kernel

theorem step25562 : Forces 16 158 18 [1,3,9,0,8,17,6,0,11,10,14,16,15,5,2] [] Required := by
  refine collision 4 7 11 13 31 ?_
  decide +kernel

theorem step25563 : Forces 16 158 18 [1,3,9,0,8,0,6,17,11,10,14,16,15,5,2] [] Required := by
  refine collision 7 10 11 15 38 ?_
  decide +kernel

theorem step23933 : Forces 16 158 17 [1,3,9,0,8,0,6,0,11,10,14,16,15,5,2] [] Required := by
  refine splitGap ?_ step25560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25561⟩, True.intro⟩, step25562⟩, True.intro⟩, step25563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22067 : Forces 16 158 16 [1,3,9,0,8,0,6,0,11,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step23929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23930⟩, True.intro⟩, step23931⟩, True.intro⟩, step23932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20095 : Forces 16 158 15 [1,3,9,0,8,0,6,0,11,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step22062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22063⟩, True.intro⟩, step22064⟩, True.intro⟩, step22065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22066⟩, step22067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20096 : Forces 16 158 15 [1,3,9,0,8,0,6,0,11,10,0,14,0,5,2] [] Required := by
  refine priced 10002 [(192,p 0x1f3dac3e7ad435692e5a0e54931478e41872083902),(770,p 0x1f3dac3662d42d692a520e44731468a41852082902),(2115,p 0x35ad16b588420318c)] ?_
  decide +kernel

theorem step20097 : Forces 16 158 15 [1,3,9,0,8,0,6,0,11,10,0,0,14,5,2] [] Required := by
  refine collision 8 10 12 15 21 ?_
  decide +kernel

theorem step17603 : Forces 16 158 14 [1,3,9,0,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20092⟩, True.intro⟩, step20093⟩, True.intro⟩, step20094⟩, True.intro⟩, True.intro⟩, step20095⟩, step20096⟩, step20097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12633 : Forces 16 158 13 [1,3,9,0,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17603
  decide +kernel

theorem step7123 : Forces 16 158 12 [1,3,9,0,8,0,6,0,11,10,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12633
  decide +kernel

theorem step20098 : Forces 16 158 15 [1,3,9,0,8,0,6,0,0,10,11,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec58f628cae5a0e54931478c41862083102),(4,p 0x3ef9ec58d628cae520e4c831478c41852082902),(4,p 0x1f7cc62cbaa4a0e44731458841842082102),(2,p 0x7cc63099084063182108)] ?_
  decide +kernel

theorem step20099 : Forces 16 158 15 [1,3,9,14,8,0,6,0,0,10,11,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b146572d072a498a1cc40c61863083182),(4,p 0x7df3d8b1ac5195ca41c99062873103186),(4,p 0xfbe63165d5250722398a),(2,p 0x3e63184c8420318c)] ?_
  decide +kernel

theorem step20100 : Forces 16 158 15 [1,3,9,0,8,14,6,0,0,10,11,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x1f7cf62c7b146572d0714830941478e41872083102),(323,p 0x3e63184c84202108),(1290,p 0x1b318c264210)] ?_
  decide +kernel

theorem step22068 : Forces 16 158 16 [1,3,9,0,8,0,6,14,0,10,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(4,p 0x1f7cf62c6b1464b4a0524e4c831478c41852082902),(4,p 0xfbe63165ca4a04a4e44731458841842082102),(2,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step22069 : Forces 16 158 16 [1,3,9,15,8,0,6,14,0,10,11,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a325a502d272a498a1cc40c61863083182),(4,p 0x3ef9ec58d628c96940a49c99062873103186),(4,p 0x7df318b2e5250252722398a),(2,p 0xf98c6094a4318c)] ?_
  decide +kernel

theorem step22070 : Forces 16 158 16 [1,3,9,0,8,15,6,14,0,10,11,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step23934 : Forces 16 158 17 [1,3,9,0,8,0,6,14,15,10,11,0,0,5,2] [16] Required := by
  refine priced 118 [(4,p 0x3ef9ec58f628631254931478c41862083102),(4,p 0x3ef9ec58d62863124c831478c41852082902),(4,p 0xfbe631644731458841842082102),(2,p 0xf98c6063182108)] ?_
  decide +kernel

theorem step23935 : Forces 16 158 17 [1,3,9,16,8,0,6,14,15,10,11,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 36 ?_
  decide +kernel

theorem step23936 : Forces 16 158 17 [1,3,9,0,8,16,6,14,15,10,11,0,0,5,2] [] Required := by
  refine collision 5 8 8 11 36 ?_
  decide +kernel

theorem step23937 : Forces 16 158 17 [1,3,9,0,8,0,6,14,15,10,11,16,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ed60f6ac6b544c831478c41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step23938 : Forces 16 158 17 [1,3,9,0,8,0,6,14,15,10,11,0,16,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step22071 : Forces 16 158 16 [1,3,9,0,8,0,6,14,15,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step23934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23935⟩, True.intro⟩, step23936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23937⟩, step23938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22072 : Forces 16 158 16 [1,3,9,0,8,0,6,14,0,10,11,15,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ed60f6ac6b5464b4a0524e4c831478c41852082902),(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step22073 : Forces 16 158 16 [1,3,9,0,8,0,6,14,0,10,11,0,15,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step20101 : Forces 16 158 15 [1,3,9,0,8,0,6,14,0,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22069⟩, True.intro⟩, step22070⟩, True.intro⟩, True.intro⟩, step22071⟩, True.intro⟩, True.intro⟩, step22072⟩, step22073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22074 : Forces 16 158 16 [1,3,9,0,8,0,6,0,14,10,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22075 : Forces 16 158 16 [1,3,9,15,8,0,6,0,14,10,11,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 35 ?_
  decide +kernel

theorem step22076 : Forces 16 158 16 [1,3,9,0,8,15,6,0,14,10,11,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step22077 : Forces 16 158 16 [1,3,9,0,8,0,6,15,14,10,11,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step22078 : Forces 16 158 16 [1,3,9,0,8,0,6,0,14,10,11,15,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(1,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step23939 : Forces 16 158 17 [1,3,9,0,8,0,6,0,14,10,11,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23940 : Forces 16 158 17 [1,3,9,16,8,0,6,0,14,10,11,0,15,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step23941 : Forces 16 158 17 [1,3,9,0,8,16,6,0,14,10,11,0,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step23942 : Forces 16 158 17 [1,3,9,0,8,0,6,16,14,10,11,0,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step23943 : Forces 16 158 17 [1,3,9,0,8,0,6,0,14,10,11,16,15,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2e5a0e4c831478c41862083102),(435,p 0x2e520e4c831478a41852082902),(869,p 0x8420318c)] ?_
  decide +kernel

theorem step22079 : Forces 16 158 16 [1,3,9,0,8,0,6,0,14,10,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step23939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23940⟩, True.intro⟩, step23941⟩, True.intro⟩, step23942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20102 : Forces 16 158 15 [1,3,9,0,8,0,6,0,14,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22075⟩, True.intro⟩, step22076⟩, True.intro⟩, step22077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22078⟩, step22079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20103 : Forces 16 158 15 [1,3,9,0,8,0,6,0,0,10,11,14,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(416,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step20104 : Forces 16 158 15 [1,3,9,0,8,0,6,0,0,10,11,0,14,5,2] [] Required := by
  refine collision 9 11 12 15 21 ?_
  decide +kernel

theorem step17604 : Forces 16 158 14 [1,3,9,0,8,0,6,0,0,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20099⟩, True.intro⟩, step20100⟩, True.intro⟩, step20101⟩, step20102⟩, True.intro⟩, True.intro⟩, step20103⟩, step20104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12634 : Forces 16 158 13 [1,3,9,0,8,0,6,0,0,10,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17604
  decide +kernel

theorem step7124 : Forces 16 158 12 [1,3,9,0,8,0,6,0,0,10,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12634
  decide +kernel

theorem step7125 : Forces 16 158 12 [1,3,9,0,8,0,6,0,0,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(96,p 0x3e7b587cf5a8db25a0e54a31488e41872083902),(577,p 0x3e7b587cd5a8caa520e4c831478a41852082902),(289,p 0x3e7b586cc5a8baa520e44831468a41852082902),(961,p 0xd6b45ad64c8420318c),(289,p 0x4a52)] ?_
  decide +kernel

theorem step7126 : Forces 16 158 12 [1,3,9,0,8,0,6,0,0,10,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x64b5ac99084063182108)] ?_
  decide +kernel

theorem step3224 : Forces 16 158 11 [1,3,9,0,8,0,6,0,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7120⟩, True.intro⟩, step7121⟩, True.intro⟩, step7122⟩, step7123⟩, True.intro⟩, step7124⟩, step7125⟩, step7126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7127 : Forces 16 158 12 [1,3,9,0,8,0,6,0,0,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3ecae5a0e54931478c41862083102),(4,p 0x7df3d8b36cae520e4c831478c41852082902),(4,p 0x7df318b2ebaa4a0e44731458841842082102),(2,p 0x1f318c2a99084063182108)] ?_
  decide +kernel

theorem step7128 : Forces 16 158 12 [1,3,9,11,8,0,6,0,0,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f6572d072a498a1cc40c61863083182),(4,p 0xfbe7b166d95ca41c99062873103186),(4,p 0x3ef98c5975d5250722398a),(2,p 0xf98c6154c8420318c)] ?_
  decide +kernel

theorem step7129 : Forces 16 158 12 [1,3,9,0,8,11,6,0,0,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(44,p 0x3ef9ec59f6572d0714830941488e41872083902),(305,p 0x3ef9ec59f6572d0714830941478c41862083102),(44,p 0x3ef9ec59b6572d0714830941478c41862083102),(393,p 0x3ef9ec59b657290712830841478c41852082902),(262,p 0x3e631855344841c2108),(131,p 0xf98c6154c84202108),(262,p 0x6cc630aa64210)] ?_
  decide +kernel

theorem step7130 : Forces 16 158 12 [1,3,9,0,8,0,6,11,0,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(139,p 0x3ef9ec59f64c4a05a4e54931488e41872083902),(833,p 0x3ef9ec5995cb4a0524e4c831468a41852082902),(139,p 0x1f318c2e4a523c63142108),(417,p 0x3663185494a4318c),(555,p 0x5294)] ?_
  decide +kernel

theorem step20105 : Forces 16 158 15 [1,3,9,0,8,0,6,0,11,0,10,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step20106 : Forces 16 158 15 [1,3,9,14,8,0,6,0,11,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step20107 : Forces 16 158 15 [1,3,9,0,8,14,6,0,11,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x1f7cf62ce98a4972d0714830941478e41872083902),(238,p 0x1f7cf62cc98a495290712830841478a41852082902),(1667,p 0xd98c60a5284210),(238,p 0x6cc6305294)] ?_
  decide +kernel

theorem step20108 : Forces 16 158 15 [1,3,9,0,8,0,6,14,11,0,10,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1f7ce62cc96a48b520528e4c831468a41852082902),(1,p 0xd98c60a528318c)] ?_
  decide +kernel

theorem step20109 : Forces 16 158 15 [1,3,9,0,8,0,6,0,11,14,10,0,0,5,2] [] Required := by
  refine priced 10005 [(179,p 0x1f7cf62c7b1431892e5a0e54931478e41872083902),(714,p 0x1f7cf62c631431892e520e4c831478a41852082902),(536,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step20110 : Forces 16 158 15 [1,3,9,0,8,0,6,0,11,0,10,14,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step22080 : Forces 16 158 16 [1,3,9,0,8,0,6,0,11,0,10,0,14,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22081 : Forces 16 158 16 [1,3,9,15,8,0,6,0,11,0,10,0,14,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x1f3d8b3662925ca41c99062873103186),(4,p 0x7cc62cb96a495250722398a),(2,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step22082 : Forces 16 158 16 [1,3,9,0,8,15,6,0,11,0,10,0,14,5,2] [] Required := by
  refine collision 5 7 12 15 21 ?_
  decide +kernel

theorem step22083 : Forces 16 158 16 [1,3,9,0,8,0,6,15,11,0,10,0,14,5,2] [] Required := by
  refine collision 6 8 12 15 21 ?_
  decide +kernel

theorem step23944 : Forces 16 158 17 [1,3,9,0,8,0,6,0,11,15,10,0,14,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23945 : Forces 16 158 17 [1,3,9,16,8,0,6,0,11,15,10,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step25564 : Forces 16 158 18 [1,3,9,0,8,16,6,0,11,15,10,0,14,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step25565 : Forces 16 158 18 [1,3,9,17,8,16,6,0,11,15,10,0,14,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step26062 : Forces 16 158 19 [1,3,9,0,8,16,6,17,11,15,10,0,14,5,2] [18] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c62478c41862083102),(4,p 0x1f3d8b1ac50c62478c41852082902),(4,p 0x7cc62c58841842082102),(2,p 0xc6302108)] ?_
  decide +kernel

theorem step26063 : Forces 16 158 19 [1,3,9,18,8,16,6,17,11,15,10,0,14,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step26064 : Forces 16 158 19 [1,3,9,0,8,16,6,17,11,15,10,18,14,5,2] [] Required := by
  refine collision 5 8 11 15 39 ?_
  decide +kernel

theorem step25566 : Forces 16 158 18 [1,3,9,0,8,16,6,17,11,15,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step26062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25567 : Forces 16 158 18 [1,3,9,0,8,16,6,0,11,15,10,17,14,5,2] [] Required := by
  refine collision 8 11 11 14 36 ?_
  decide +kernel

theorem step23946 : Forces 16 158 17 [1,3,9,0,8,16,6,0,11,15,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step25564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23947 : Forces 16 158 17 [1,3,9,0,8,0,6,16,11,15,10,0,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x7cf62c63144c831468a41852082902)] ?_
  decide +kernel

theorem step23948 : Forces 16 158 17 [1,3,9,0,8,0,6,0,11,15,10,16,14,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step22084 : Forces 16 158 16 [1,3,9,0,8,0,6,0,11,15,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step23944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23945⟩, True.intro⟩, step23946⟩, True.intro⟩, step23947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22085 : Forces 16 158 16 [1,3,9,0,8,0,6,0,11,0,10,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x192d492a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step20111 : Forces 16 158 15 [1,3,9,0,8,0,6,0,11,0,10,0,14,5,2] [] Required := by
  refine splitGap ?_ step22080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22081⟩, True.intro⟩, step22082⟩, True.intro⟩, step22083⟩, True.intro⟩, step22084⟩, True.intro⟩, step22085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17605 : Forces 16 158 14 [1,3,9,0,8,0,6,0,11,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20106⟩, True.intro⟩, step20107⟩, True.intro⟩, step20108⟩, True.intro⟩, step20109⟩, True.intro⟩, step20110⟩, step20111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12635 : Forces 16 158 13 [1,3,9,0,8,0,6,0,11,0,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17605
  decide +kernel

theorem step7131 : Forces 16 158 12 [1,3,9,0,8,0,6,0,11,0,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12635
  decide +kernel

theorem step20112 : Forces 16 158 15 [1,3,9,0,8,0,6,0,0,11,10,0,0,5,2] [14] Required := by
  refine priced 118 [(4,p 0x3ef9ec58f628cae5a0e54931478c41862083102),(4,p 0x3ef9ec58d628cae520e4c831478c41852082902),(4,p 0x1f7cc62cbaa4a0e44731458841842082102),(2,p 0x7cc63099084063182108)] ?_
  decide +kernel

theorem step20113 : Forces 16 158 15 [1,3,9,14,8,0,6,0,0,11,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b146572d072a498a1cc40c61863083182),(4,p 0x7df3d8b1ac5195ca41c99062873103186),(4,p 0xfbe63165d5250722398a),(2,p 0x3e63184c8420318c)] ?_
  decide +kernel

theorem step20114 : Forces 16 158 15 [1,3,9,0,8,14,6,0,0,11,10,0,0,5,2] [] Required := by
  refine priced 9999 [(645,p 0x1f7cf62c7b146572d0714830941478e41872083102),(323,p 0x3e63184c84202108),(1290,p 0x1b318c264210)] ?_
  decide +kernel

theorem step22086 : Forces 16 158 16 [1,3,9,0,8,0,6,14,0,11,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(4,p 0x1f7cf62c6b1464b4a0524e4c831478c41852082902),(4,p 0xfbe63165ca4a04a4e44731458841842082102),(2,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step22087 : Forces 16 158 16 [1,3,9,15,8,0,6,14,0,11,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xfbe7b163d8a325a502d272a498a1cc40c61863083182),(4,p 0x3ef9ec58d628c96940a49c99062873103186),(4,p 0x7df318b2e5250252722398a),(2,p 0xf98c6094a4318c)] ?_
  decide +kernel

theorem step22088 : Forces 16 158 16 [1,3,9,0,8,15,6,14,0,11,10,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step22089 : Forces 16 158 16 [1,3,9,0,8,0,6,14,15,11,10,0,0,5,2] [] Required := by
  refine priced 9998 [(278,p 0x3ef9ec58f628631254931478e41862083102),(555,p 0x3ef9ec58d62863124c831478c41852082902),(278,p 0x6cc630318c)] ?_
  decide +kernel

theorem step22090 : Forces 16 158 16 [1,3,9,0,8,0,6,14,0,11,10,15,0,5,2] [] Required := by
  refine priced 11 [(1,p 0xf9ed60f6ac6b5464b4a0524e4c831478c41852082902),(1,p 0x1ad6894a4318c)] ?_
  decide +kernel

theorem step22091 : Forces 16 158 16 [1,3,9,0,8,0,6,14,0,11,10,0,15,5,2] [] Required := by
  refine collision 6 8 12 14 20 ?_
  decide +kernel

theorem step20115 : Forces 16 158 15 [1,3,9,0,8,0,6,14,0,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22087⟩, True.intro⟩, step22088⟩, True.intro⟩, True.intro⟩, step22089⟩, True.intro⟩, True.intro⟩, step22090⟩, step22091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22092 : Forces 16 158 16 [1,3,9,0,8,0,6,0,14,11,10,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22093 : Forces 16 158 16 [1,3,9,15,8,0,6,0,14,11,10,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 35 ?_
  decide +kernel

theorem step22094 : Forces 16 158 16 [1,3,9,0,8,15,6,0,14,11,10,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step22095 : Forces 16 158 16 [1,3,9,0,8,0,6,15,14,11,10,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step22096 : Forces 16 158 16 [1,3,9,0,8,0,6,0,14,11,10,15,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step23949 : Forces 16 158 17 [1,3,9,0,8,0,6,0,14,11,10,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step23950 : Forces 16 158 17 [1,3,9,16,8,0,6,0,14,11,10,0,15,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step23951 : Forces 16 158 17 [1,3,9,0,8,16,6,0,14,11,10,0,15,5,2] [] Required := by
  refine collision 5 7 12 15 22 ?_
  decide +kernel

theorem step23952 : Forces 16 158 17 [1,3,9,0,8,0,6,16,14,11,10,0,15,5,2] [] Required := by
  refine collision 6 8 12 15 22 ?_
  decide +kernel

theorem step23953 : Forces 16 158 17 [1,3,9,0,8,0,6,0,14,11,10,16,15,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2e5a0e4c831478c41862083102),(435,p 0x2e520e4c831478a41852082902),(869,p 0x8420318c)] ?_
  decide +kernel

theorem step22097 : Forces 16 158 16 [1,3,9,0,8,0,6,0,14,11,10,0,15,5,2] [] Required := by
  refine splitGap ?_ step23949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23950⟩, True.intro⟩, step23951⟩, True.intro⟩, step23952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20116 : Forces 16 158 15 [1,3,9,0,8,0,6,0,14,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22093⟩, True.intro⟩, step22094⟩, True.intro⟩, step22095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22096⟩, step22097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20117 : Forces 16 158 15 [1,3,9,0,8,0,6,0,0,11,10,14,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(416,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902)] ?_
  decide +kernel

theorem step20118 : Forces 16 158 15 [1,3,9,0,8,0,6,0,0,11,10,0,14,5,2] [] Required := by
  refine collision 9 11 12 15 21 ?_
  decide +kernel

theorem step17606 : Forces 16 158 14 [1,3,9,0,8,0,6,0,0,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step20113⟩, True.intro⟩, step20114⟩, True.intro⟩, step20115⟩, step20116⟩, True.intro⟩, True.intro⟩, step20117⟩, step20118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12636 : Forces 16 158 13 [1,3,9,0,8,0,6,0,0,11,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step17606
  decide +kernel

theorem step7132 : Forces 16 158 12 [1,3,9,0,8,0,6,0,0,11,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step12636
  decide +kernel

theorem step7133 : Forces 16 158 12 [1,3,9,0,8,0,6,0,0,0,10,11,0,5,2] [] Required := by
  refine priced 10001 [(893,p 0x3e7b583dab36cae520e4c831478c41852082902),(178,p 0x1f35ac2eaa6420e3c73142108),(179,p 0x1ad6954c8420398c),(179,p 0xd6b4aa64210),(178,p 0xaa64210)] ?_
  decide +kernel

theorem step7134 : Forces 16 158 12 [1,3,9,0,8,0,6,0,0,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c2a99084063182108)] ?_
  decide +kernel

theorem step3225 : Forces 16 158 11 [1,3,9,0,8,0,6,0,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step7127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7128⟩, True.intro⟩, step7129⟩, True.intro⟩, step7130⟩, step7131⟩, step7132⟩, True.intro⟩, step7133⟩, step7134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3226 : Forces 16 158 11 [1,3,9,0,8,0,6,0,0,0,0,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x7cf6b0fb6caa520e4c831478a41852082902),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step3227 : Forces 16 158 11 [1,3,9,0,8,0,6,0,0,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x32baa99084063182108)] ?_
  decide +kernel

theorem step1371 : Forces 16 158 10 [1,3,0,9,8,0,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(39,p 0xfbefbacae5a0e54a31449883c718838c2),(788,p 0xfbefb6cae520e4c8314398834518828c2),(118,p 0xfbecaebae520e4c831439882c518828c2),(39,p 0x7df6575d5250722398a24418820c2),(79,p 0x7d95d54c8420318c1c318818c2)] ?_
  decide +kernel

end Pure16L158
