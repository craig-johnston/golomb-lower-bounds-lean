import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8077 : Forces 16 158 12 [1,3,10,0,8,0,9,0,6,0,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7df31492e5a0e54931478c41862083102),(4,p 0x7df7db31492e520e4c831478c41852082902),(4,p 0x7df6572d492a4a0e44731458841842082102),(2,p 0x1f657294a1084063182108)] ?_
  decide +kernel

theorem step8078 : Forces 16 158 12 [1,3,10,11,8,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3efbef98a4972d072a498a1cc40c61863083182),(4,p 0xfbefb662925ca41c99062873103186),(4,p 0x3efb2b96a495250722398a),(2,p 0xfb2b94a508420318c)] ?_
  decide +kernel

theorem step8079 : Forces 16 158 12 [1,3,10,0,8,11,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x3efbed98a497290714830941478c41862083102),(1,p 0x3efbed98a497290712830941478c41862083102),(1,p 0x3efbec98a497290712830941478c41852082902),(2,p 0x1f65754a5244a10),(5,p 0x36cae5294)] ?_
  decide +kernel

theorem step8080 : Forces 16 158 12 [1,3,10,0,8,0,9,11,6,0,0,0,0,5,2] [] Required := by
  refine priced 100 [(1,p 0x3efbec98a48b5205a8e4c931478c41862083102),(6,p 0x3efbec98a48b520528e4c931468a41852082902),(1,p 0x3efb2c96a48b520528e4c931468a41852082902),(2,p 0x3efb2c96a48b520528e4c731458a41852082902),(1,p 0x1f7d95cb524529044731458841842082102),(3,p 0xfb2b94a5063182108),(4,p 0x6d95ca528318c)] ?_
  decide +kernel

theorem step13658 : Forces 16 158 13 [1,3,10,0,8,0,9,0,6,11,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step13659 : Forces 16 158 13 [1,3,10,12,8,0,9,0,6,11,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step13660 : Forces 16 158 13 [1,3,10,0,8,12,9,0,6,11,0,0,0,5,2] [] Required := by
  refine priced 9998 [(308,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(307,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(308,p 0xfb25ad644841c2108),(462,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step13661 : Forces 16 158 13 [1,3,10,0,8,0,9,12,6,11,0,0,0,5,2] [] Required := by
  refine priced 10003 [(137,p 0x1f7df3d6a1eb48c5a062ce5ca31488e41872083902),(34,p 0x1f7dd316a18b48b5a05ace4c831478a41852082902),(343,p 0x1f7dd316a18b48b5a05ace4c831468a41852082902),(34,p 0x1f7d9316a16b48b5a05ace4c831468a41852082902),(788,p 0x7df64b5a85ad244731458841842082102),(102,p 0x5ad6)] ?_
  decide +kernel

theorem step22552 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,11,12,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22553 : Forces 16 158 16 [1,3,10,15,8,0,9,0,6,11,12,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step22554 : Forces 16 158 16 [1,3,10,0,8,15,9,0,6,11,12,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step22555 : Forces 16 158 16 [1,3,10,0,8,0,9,15,6,11,12,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x3ef9ec58d62863124c831478c41852082902),(217,p 0x3e63183c63142108)] ?_
  decide +kernel

theorem step22556 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,11,12,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b583dab2e520e4c831478a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step24385 : Forces 16 158 17 [1,3,10,0,8,0,9,0,6,11,12,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24386 : Forces 16 158 17 [1,3,10,16,8,0,9,0,6,11,12,0,15,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step24387 : Forces 16 158 17 [1,3,10,0,8,16,9,0,6,11,12,0,15,5,2] [] Required := by
  refine priced 17 [(1,p 0x3e7b163d8a1ec4992d0716830a41488e41872083902)] ?_
  decide +kernel

theorem step24388 : Forces 16 158 17 [1,3,10,0,8,0,9,16,6,11,12,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24389 : Forces 16 158 17 [1,3,10,0,8,0,9,0,6,11,12,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x2e520e4c731468a41852082902)] ?_
  decide +kernel

theorem step22557 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,11,12,0,15,5,2] [] Required := by
  refine splitGap ?_ step24385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24386⟩, True.intro⟩, step24387⟩, True.intro⟩, step24388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20565 : Forces 16 158 15 [1,3,10,0,8,0,9,0,6,11,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step22552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22553⟩, True.intro⟩, step22554⟩, True.intro⟩, step22555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22556⟩, step22557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18202 : Forces 16 158 14 [1,3,10,0,8,0,9,0,6,11,12,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20565
  decide +kernel

theorem step13662 : Forces 16 158 13 [1,3,10,0,8,0,9,0,6,11,12,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18202
  decide +kernel

theorem step13663 : Forces 16 158 13 [1,3,10,0,8,0,9,0,6,11,0,12,0,5,2] [] Required := by
  refine priced 10002 [(143,p 0x1f3dac3e7ad43d69325a0e54a31478e41872083902),(214,p 0x1f3dac3662d431692a520e4c831468a41852082902),(643,p 0x1f3dac3662d431692a520e44731468a41852082902),(1429,p 0x35ad16b588420318c),(428,p 0xd6b4318c)] ?_
  decide +kernel

theorem step13664 : Forces 16 158 13 [1,3,10,0,8,0,9,0,6,11,0,0,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step8081 : Forces 16 158 12 [1,3,10,0,8,0,9,0,6,11,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13659⟩, True.intro⟩, step13660⟩, True.intro⟩, step13661⟩, True.intro⟩, True.intro⟩, step13662⟩, step13663⟩, step13664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13665 : Forces 16 158 13 [1,3,10,0,8,0,9,0,6,0,11,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step13666 : Forces 16 158 13 [1,3,10,12,8,0,9,0,6,0,11,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step13667 : Forces 16 158 13 [1,3,10,0,8,12,9,0,6,0,11,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x1f7cf62cd98a497290712830941478c41862083102),(715,p 0x7d9318b2e52924c841c2108),(714,p 0x6cc6305294)] ?_
  decide +kernel

theorem step13668 : Forces 16 158 13 [1,3,10,0,8,0,9,12,6,0,11,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f7cf62cc98a48b5205a8e4c931478a41852082902),(477,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step22558 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,12,11,0,0,5,2] [15] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step22559 : Forces 16 158 16 [1,3,10,15,8,0,9,0,6,12,11,0,0,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step22560 : Forces 16 158 16 [1,3,10,0,8,15,9,0,6,12,11,0,0,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step22561 : Forces 16 158 16 [1,3,10,0,8,0,9,15,6,12,11,0,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x3ef9ec58d62863124c831478c41852082902),(217,p 0x3e63183c63142108)] ?_
  decide +kernel

theorem step22562 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,12,11,15,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x3e7b583dab2e520e4c831478a41852082902),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step24390 : Forces 16 158 17 [1,3,10,0,8,0,9,0,6,12,11,0,15,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x1f318b2a4a0e44731458841842082102),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step24391 : Forces 16 158 17 [1,3,10,16,8,0,9,0,6,12,11,0,15,5,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step25673 : Forces 16 158 18 [1,3,10,0,8,16,9,0,6,12,11,0,15,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step25674 : Forces 16 158 18 [1,3,10,17,8,16,9,0,6,12,11,0,15,5,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step25675 : Forces 16 158 18 [1,3,10,0,8,16,9,17,6,12,11,0,15,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step25676 : Forces 16 158 18 [1,3,10,0,8,16,9,0,6,12,11,17,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x192d0714830941478e41872083902),(2,p 0x4210)] ?_
  decide +kernel

theorem step24392 : Forces 16 158 17 [1,3,10,0,8,16,9,0,6,12,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step25673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24393 : Forces 16 158 17 [1,3,10,0,8,0,9,16,6,12,11,0,15,5,2] [] Required := by
  refine collision 7 9 12 15 22 ?_
  decide +kernel

theorem step24394 : Forces 16 158 17 [1,3,10,0,8,0,9,0,6,12,11,16,15,5,2] [] Required := by
  refine priced 10 [(1,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22563 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,12,11,0,15,5,2] [] Required := by
  refine splitGap ?_ step24390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24391⟩, True.intro⟩, step24392⟩, True.intro⟩, step24393⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20566 : Forces 16 158 15 [1,3,10,0,8,0,9,0,6,12,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22559⟩, True.intro⟩, step22560⟩, True.intro⟩, step22561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22562⟩, step22563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18203 : Forces 16 158 14 [1,3,10,0,8,0,9,0,6,12,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step20566
  decide +kernel

theorem step13669 : Forces 16 158 13 [1,3,10,0,8,0,9,0,6,12,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step18203
  decide +kernel

theorem step13670 : Forces 16 158 13 [1,3,10,0,8,0,9,0,6,0,11,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step22564 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,0,11,0,12,5,2] [15] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step22565 : Forces 16 158 16 [1,3,10,15,8,0,9,0,6,0,11,0,12,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x1f3d8b3662925ca41c99062873103186),(4,p 0x7cc62cb96a495250722398a),(2,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step24395 : Forces 16 158 17 [1,3,10,0,8,15,9,0,6,0,11,0,12,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d0714830941478c41862083102),(4,p 0x7cf62cd98a497290712830841478c41852082902),(4,p 0x3e63165cb524a92838841858841842082102),(2,p 0x318c14a5084202108)] ?_
  decide +kernel

theorem step24396 : Forces 16 158 17 [1,3,10,16,8,15,9,0,6,0,11,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step24397 : Forces 16 158 17 [1,3,10,0,8,15,9,16,6,0,11,0,12,5,2] [] Required := by
  refine priced 10004 [(323,p 0xf9ec59b314916a40b51c78c41862083102),(645,p 0xf9ec599314916a40a51c68a41852082902),(645,p 0x5294)] ?_
  decide +kernel

theorem step26093 : Forces 16 158 19 [1,3,10,0,8,15,9,0,6,16,11,0,12,5,2] [18] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d0714830941478c41862083102),(4,p 0x3e7b16358a18c497290712830841478c41852082902),(4,p 0x7cc62ca92838841858841842082102),(2,p 0x18c6084202108)] ?_
  decide +kernel

theorem step26094 : Forces 16 158 19 [1,3,10,18,8,15,9,0,6,16,11,0,12,5,2] [] Required := by
  refine collision 0 4 4 7 32 ?_
  decide +kernel

theorem step26095 : Forces 16 158 19 [1,3,10,0,8,15,9,18,6,16,11,0,12,5,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step26155 : Forces 16 158 21 [1,3,10,0,8,15,9,0,6,16,11,18,12,5,2] [20] Required := by
  refine priced 118 [(4,p 0x172d0714830941478c41862083102),(4,p 0x17290712830841478c41852082902),(4,p 0xa92838841858841842082102),(2,p 0x84202108)] ?_
  decide +kernel

theorem step26156 : Forces 16 158 21 [1,3,10,20,8,15,9,0,6,16,11,18,12,5,2] [] Required := by
  refine collision 2 4 11 13 30 ?_
  decide +kernel

theorem step26157 : Forces 16 158 21 [1,3,10,0,8,15,9,20,6,16,11,18,12,5,2] [] Required := by
  refine collision 6 9 11 14 35 ?_
  decide +kernel

theorem step26140 : Forces 16 158 20 [1,3,10,0,8,15,9,0,6,16,11,18,12,5,2] [] Required := by
  refine splitGap ?_ step26155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26096 : Forces 16 158 19 [1,3,10,0,8,15,9,0,6,16,11,18,12,5,2] [] Required := by
  refine advance 12 15 ?_ step26140
  decide +kernel

theorem step25677 : Forces 16 158 18 [1,3,10,0,8,15,9,0,6,16,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step26093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24398 : Forces 16 158 17 [1,3,10,0,8,15,9,0,6,16,11,0,12,5,2] [] Required := by
  refine advance 12 14 ?_ step25677
  decide +kernel

theorem step24399 : Forces 16 158 17 [1,3,10,0,8,15,9,0,6,0,11,16,12,5,2] [] Required := by
  refine priced 11 [(1,p 0xd98a497290712830841478c41852082902),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step22566 : Forces 16 158 16 [1,3,10,0,8,15,9,0,6,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step24395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24397⟩, True.intro⟩, step24398⟩, True.intro⟩, step24399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22567 : Forces 16 158 16 [1,3,10,0,8,0,9,15,6,0,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c14a5063182108)] ?_
  decide +kernel

theorem step22568 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,15,11,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step22569 : Forces 16 158 16 [1,3,10,0,8,0,9,0,6,0,11,15,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step20567 : Forces 16 158 15 [1,3,10,0,8,0,9,0,6,0,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step22564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22565⟩, True.intro⟩, step22566⟩, True.intro⟩, step22567⟩, True.intro⟩, step22568⟩, True.intro⟩, step22569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18204 : Forces 16 158 14 [1,3,10,0,8,0,9,0,6,0,11,0,12,5,2] [] Required := by
  refine advance 0 3 ?_ step20567
  decide +kernel

theorem step13671 : Forces 16 158 13 [1,3,10,0,8,0,9,0,6,0,11,0,12,5,2] [] Required := by
  refine advance 1 3 ?_ step18204
  decide +kernel

theorem step8082 : Forces 16 158 12 [1,3,10,0,8,0,9,0,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step13665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13666⟩, True.intro⟩, step13667⟩, True.intro⟩, step13668⟩, True.intro⟩, step13669⟩, True.intro⟩, step13670⟩, step13671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8083 : Forces 16 158 12 [1,3,10,0,8,0,9,0,6,0,0,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x3e7b587d931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step8084 : Forces 16 158 12 [1,3,10,0,8,0,9,0,6,0,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x657294a1084063182108)] ?_
  decide +kernel

theorem step3715 : Forces 16 158 11 [1,3,10,0,8,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8078⟩, True.intro⟩, step8079⟩, True.intro⟩, step8080⟩, True.intro⟩, step8081⟩, step8082⟩, step8083⟩, step8084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3716 : Forces 16 158 11 [1,3,0,10,8,0,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x7df7db31492e520e4c8314398834518828c2),(1,p 0x7df6572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step3717 : Forces 16 158 11 [1,3,0,0,8,10,9,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 9998 [(112,p 0x7df7df3d49325a0e29061482933c718838c2),(111,p 0x7df7df3d49325a0e290614828f3c718838c2),(134,p 0x7df7db31492e520e290612828f34618830c2),(357,p 0x7df7db31492e520e250612828f34518828c2),(45,p 0x1f7d95ca524992838b1c318818c2),(134,p 0x1f6d754a52499083891c318818c2),(312,p 0x1f657294a1084091c318818c2)] ?_
  decide +kernel

theorem step3718 : Forces 16 158 11 [1,3,0,0,8,0,9,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x7df7db314916a40b51c992628f2c518828c2),(1,p 0x7df7d92d4916a40a51c992628f2c518828c2),(1,p 0x7df7d92d4916a40a51c992628d2c518828c2),(1,p 0x3efb2b96a48a52088e628b24418820c2)] ?_
  decide +kernel

theorem step8085 : Forces 16 158 12 [1,3,0,0,8,0,9,0,6,10,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13672 : Forces 16 158 13 [1,3,11,0,8,0,9,0,6,10,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad431692e5a0e54931478c41862083102),(4,p 0x3efbe6ad431692e520e4c831478c41852082902),(4,p 0x3efb25ad42d692a4a0e44731458841842082102),(2,p 0x7d92d6b1084063182108)] ?_
  decide +kernel

theorem step13673 : Forces 16 158 13 [1,3,11,12,8,0,9,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x7df7cd5a862d25ca41c99062873103186),(4,p 0x1f7d92d6a16b495250722398a),(2,p 0x3ec96b588420318c)] ?_
  decide +kernel

theorem step13674 : Forces 16 158 13 [1,3,11,0,8,12,9,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(308,p 0x1f7df3d6a1ab4992d0714830a41488e41872083902),(307,p 0x1f7df3d6a18b4972d0714830941478c41862083102),(308,p 0xfb25ad644841c2108),(462,p 0x3ec96b5884202108)] ?_
  decide +kernel

theorem step13675 : Forces 16 158 13 [1,3,11,0,8,0,9,12,6,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(137,p 0x1f7df3d6a1eb48c5a062ce5ca31488e41872083902),(34,p 0x1f7dd316a18b48b5a05ace4c831478a41852082902),(343,p 0x1f7dd316a18b48b5a05ace4c831468a41852082902),(34,p 0x1f7d9316a16b48b5a05ace4c831468a41852082902),(788,p 0x7df64b5a85ad244731458841842082102),(102,p 0x5ad6)] ?_
  decide +kernel

theorem step13676 : Forces 16 158 13 [1,3,11,0,8,0,9,0,6,10,12,0,0,5,2] [] Required := by
  refine priced 9999 [(357,p 0x1f7cf62c7b143d8932620e5ca31488e41872083902),(357,p 0x1f7cd62c631431892e520e44731468a41852082902),(715,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step18205 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,10,0,12,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step18206 : Forces 16 158 14 [1,3,11,13,8,0,9,0,6,10,0,12,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step18207 : Forces 16 158 14 [1,3,11,0,8,13,9,0,6,10,0,12,0,5,2] [] Required := by
  refine priced 100 [(5,p 0xf9ed61f3d6a1cb4992d0714830a41488e41872083902),(2,p 0x7cf6b0c96b50b5a4a92838841858841842082102),(1,p 0x3dad2e5ad44c841c2108),(4,p 0x3dad16b5884202108),(1,p 0x1ed68b5ac4210)] ?_
  decide +kernel

theorem step18208 : Forces 16 158 14 [1,3,11,0,8,0,9,13,6,10,0,12,0,5,2] [] Required := by
  refine priced 9999 [(222,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(445,p 0x7cf6b0d98b50c5a45ad04c831468a41852082902),(444,p 0x3e7b5864c5a85ad244731458a41842082102),(222,p 0x1f3dac325ad43c73142908)] ?_
  decide +kernel

theorem step18209 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,10,13,12,0,5,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step18210 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,10,0,12,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step13677 : Forces 16 158 13 [1,3,11,0,8,0,9,0,6,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step18205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18206⟩, True.intro⟩, step18207⟩, True.intro⟩, step18208⟩, True.intro⟩, True.intro⟩, step18209⟩, True.intro⟩, step18210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13678 : Forces 16 158 13 [1,3,11,0,8,0,9,0,6,10,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step8086 : Forces 16 158 12 [1,3,11,0,8,0,9,0,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13673⟩, True.intro⟩, step13674⟩, True.intro⟩, step13675⟩, True.intro⟩, True.intro⟩, step13676⟩, step13677⟩, step13678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8087 : Forces 16 158 12 [1,3,0,11,8,0,9,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(40,p 0x3efbe7ad43969325a0e5ca31449883c718838c2),(686,p 0x3efbe6ad431692e520e4c8314398834518828c2),(201,p 0x3efb662d42d692e520e4c831439882c518828c2),(81,p 0x3efb25ad42d692a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step8088 : Forces 16 158 12 [1,3,0,0,8,11,9,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(267,p 0x3efbe7ad43d6932620e2d061482933c718838c2),(266,p 0x3efbe7ad435692e5a0e29061482913c718838c2),(134,p 0x1f6cb5ac99083891c318818c2),(533,p 0x7d92d6b1084091c318818c2),(400,p 0x366318)] ?_
  decide +kernel

theorem step8089 : Forces 16 158 12 [1,3,0,0,8,0,9,11,6,10,0,0,0,5,2] [] Required := by
  refine priced 10001 [(230,p 0x3efbe7ad4356918b40b59ca94629134618830c2),(77,p 0x3efbe6ad4316916b40b59c990628f34518828c2),(306,p 0x1f7df356a18b48b5a0990628f34518828c2),(77,p 0x1f7db316a16b48b5a0990628f2c518828c2),(306,p 0xfbec96b50b5a488e628b24418820c2),(268,p 0x7d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step8090 : Forces 16 158 12 [1,3,0,0,8,0,9,0,6,10,11,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(286,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(238,p 0x3e631821080c63091c318818c2)] ?_
  decide +kernel

theorem step13679 : Forces 16 158 13 [1,3,0,0,8,0,9,0,6,10,0,11,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13680 : Forces 16 158 13 [1,3,12,0,8,0,9,0,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step13681 : Forces 16 158 13 [1,3,0,12,8,0,9,0,6,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(831,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(66,p 0x1f3dac325ad42d692a520e4c831439882c518828c2),(33,p 0x1f3dac325ad42d692a520e4c831439882c418820c2),(67,p 0x1f3dac325ad42d692a4a0e44731439882c418820c2),(66,p 0x7cf6b0c96b515250722398a24418820c2)] ?_
  decide +kernel

theorem step13682 : Forces 16 158 13 [1,3,0,0,8,12,9,0,6,10,0,11,0,5,2] [] Required := by
  refine priced 9999 [(533,p 0x1f3dac3e7ad43969325a0e29061482913c718838c2),(134,p 0xf9ed6192d6a16b495250710830b24418820c2),(133,p 0xf9ad60b5ac99083891c318818c2),(133,p 0x7b5a2d6b1084091c318818c2),(134,p 0x1ed68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step13683 : Forces 16 158 13 [1,3,0,0,8,0,9,12,6,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(76,p 0x1f3dac3e7ad43d691ab40c59cb9462933c718838c2),(227,p 0x1f3dac3e6ad4316918b40b59ca92628f2c518828c2),(455,p 0xf9ed61b316a18b48b5a0990628d2c518828c2),(454,p 0x7cf6b0c96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step13684 : Forces 16 158 13 [1,3,0,0,8,0,9,0,6,10,12,11,0,5,2] [] Required := by
  refine priced 10003 [(85,p 0x1f3dac1ed58f6a87b5264c41ca92628f34618830c2),(257,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(85,p 0xf9ed60f6ac7b545cb41ca92628f34518828c2),(342,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(86,p 0xf9ed60f6ac6b545ca41c990628f2c518828c2),(342,p 0xd6b418c6)] ?_
  decide +kernel

theorem step13685 : Forces 16 158 13 [1,3,0,0,8,0,9,0,6,10,0,11,12,5,2] [] Required := by
  refine priced 40 [(1,p 0x7cf5a87ad264b41ca9462913c718838c2),(1,p 0x7cd5a862d254a41c990628f2c518828c2),(2,p 0x64b5a85ad254941c78e628b24418820c2),(1,p 0x64b5a85ad254941c78e628b24318818c2)] ?_
  decide +kernel

theorem step8091 : Forces 16 158 12 [1,3,0,0,8,0,9,0,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step13679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13680⟩, step13681⟩, True.intro⟩, step13682⟩, True.intro⟩, step13683⟩, True.intro⟩, True.intro⟩, step13684⟩, True.intro⟩, step13685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8092 : Forces 16 158 12 [1,3,0,0,8,0,9,0,6,10,0,0,11,5,2] [] Required := by
  refine collision 8 10 12 14 16 ?_
  decide +kernel

theorem step3719 : Forces 16 158 11 [1,3,0,0,8,0,9,0,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step8085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8086⟩, step8087⟩, True.intro⟩, step8088⟩, True.intro⟩, step8089⟩, True.intro⟩, True.intro⟩, step8090⟩, step8091⟩, step8092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8093 : Forces 16 158 12 [1,3,0,0,8,0,9,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df3d8b3e62925cb41ca92628f34618830c2),(4,p 0x7df3d8b3662925ca41c990628f34518828c2),(4,p 0x7df318b2e5a9254941c88e628b24418820c2),(2,p 0x7cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step13686 : Forces 16 158 13 [1,3,11,0,8,0,9,0,6,0,10,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3ef9ec59f31492e5a0e54931478c41862083102),(4,p 0x3ef9ec59b31492e520e4c831478c41852082902),(4,p 0x3ef98c5972d492a4a0e44731458841842082102),(2,p 0x3e6318294a1084063182108)] ?_
  decide +kernel

theorem step13687 : Forces 16 158 13 [1,3,11,12,8,0,9,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x7df3d8b3662925ca41c99062873103186),(4,p 0x1f7cc62cb96a495250722398a),(2,p 0x1f318c14a508420318c)] ?_
  decide +kernel

theorem step13688 : Forces 16 158 13 [1,3,11,0,8,12,9,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(267,p 0x1f7cf62cf9aa4972d0714830941478e41862083102),(66,p 0x1f7cf62cd98a497290712830941478c41862083102),(467,p 0x1f7cf62cd98a497290712830941478c41852082902),(267,p 0x7cc630a94a4894202108),(133,p 0xf98c60a5284210)] ?_
  decide +kernel

theorem step13689 : Forces 16 158 13 [1,3,11,0,8,0,9,12,6,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x1f7cf62cc98a48b5205a8e4c931478a41852082902),(477,p 0x1f318c14a5063182108)] ?_
  decide +kernel

theorem step18211 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,12,10,0,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f7cf62c7b1431892e5a0e54931478c41862083102),(4,p 0x1f7cf62c6b1431892e520e4c831478c41852082902),(4,p 0x7df318b2a4a0e44731458841842082102),(2,p 0x1f318c1084063182108)] ?_
  decide +kernel

theorem step18212 : Forces 16 158 14 [1,3,11,13,8,0,9,0,6,12,10,0,0,5,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step18213 : Forces 16 158 14 [1,3,11,0,8,13,9,0,6,12,10,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step18214 : Forces 16 158 14 [1,3,11,0,8,0,9,13,6,12,10,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step18215 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,12,10,13,0,5,2] [] Required := by
  refine priced 9996 [(167,p 0xf9ed60f6ac7b543da932620e54a31478e41862083102),(166,p 0xf9ed60f6ac7b543da9325a0e54931478c41862083102),(500,p 0x7cf6b07b5635aa2e520e4c831478c41852082902)] ?_
  decide +kernel

theorem step18216 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,12,10,0,13,5,2] [] Required := by
  refine collision 8 10 12 14 18 ?_
  decide +kernel

theorem step13690 : Forces 16 158 13 [1,3,11,0,8,0,9,0,6,12,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18212⟩, True.intro⟩, step18213⟩, True.intro⟩, step18214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18215⟩, step18216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13691 : Forces 16 158 13 [1,3,11,0,8,0,9,0,6,0,10,12,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x1f3dac1ed59b31492e520e4c831478c41852082902),(1,p 0x1f3dac1ed59b31492e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step18217 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,0,10,0,12,5,2] [13] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e54931478c41862083102),(4,p 0xf9ec59b31492e520e4c831478c41852082902),(4,p 0xf98c5972d492a4a0e44731458841842082102),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step18218 : Forces 16 158 14 [1,3,11,13,8,0,9,0,6,0,10,0,12,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf62cf98a4972d072a498a1cc40c61863083182),(4,p 0x1f3d8b3662925ca41c99062873103186),(4,p 0x7cc62cb96a495250722398a),(2,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step18219 : Forces 16 158 14 [1,3,11,0,8,13,9,0,6,0,10,0,12,5,2] [] Required := by
  refine priced 9998 [(833,p 0x7cf62cd98a497290712830941478c41852082902),(834,p 0xc630a94a4884202108)] ?_
  decide +kernel

theorem step18220 : Forces 16 158 14 [1,3,11,0,8,0,9,13,6,0,10,0,12,5,2] [] Required := by
  refine collision 7 9 12 15 19 ?_
  decide +kernel

theorem step18221 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,13,10,0,12,5,2] [] Required := by
  refine collision 8 10 12 15 19 ?_
  decide +kernel

theorem step18222 : Forces 16 158 14 [1,3,11,0,8,0,9,0,6,0,10,13,12,5,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c731468a41852082902),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step13692 : Forces 16 158 13 [1,3,11,0,8,0,9,0,6,0,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step18217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18218⟩, True.intro⟩, step18219⟩, True.intro⟩, step18220⟩, True.intro⟩, step18221⟩, True.intro⟩, step18222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8094 : Forces 16 158 12 [1,3,11,0,8,0,9,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13687⟩, True.intro⟩, step13688⟩, True.intro⟩, step13689⟩, True.intro⟩, step13690⟩, True.intro⟩, step13691⟩, step13692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8095 : Forces 16 158 12 [1,3,0,11,8,0,9,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(128,p 0x3ef9ec59b31492e5a0e549314418834618830c2),(769,p 0x3ef9ec59b31492e520e4c8314398834518828c2),(129,p 0x7cc630b96a49325071e318a24418820c2),(256,p 0xd6b45294)] ?_
  decide +kernel

theorem step8096 : Forces 16 158 12 [1,3,0,0,8,11,9,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 101 [(4,p 0x3ef9ec59f35492e5a0e290612828f3c618830c2),(4,p 0x3ef9ec59931492e520e250612828f34518828c2),(1,p 0xfb663165ca52499083891c318818c2),(2,p 0xf98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step8097 : Forces 16 158 12 [1,3,0,0,8,0,9,11,6,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(462,p 0x3ef9ec599314916a40b51c992628f2c518828c2),(76,p 0x3ef9ec599314916a40b51c990628d2c518828c2),(462,p 0x3ef9ec5992d4916a40a51c990628d2c518828c2),(77,p 0xfb663165cb52488e628b1c318818c2),(77,p 0x3e63185cb52478c628b1c318818c2),(77,p 0x3e63185ca52478c628b1c318818c2),(77,p 0xf98c60a52878c62891c318818c2)] ?_
  decide +kernel

theorem step8098 : Forces 16 158 12 [1,3,0,0,8,0,9,0,6,11,10,0,0,5,2] [] Required := by
  refine priced 4999 [(95,p 0x3ef9ec58f6287b1264b41cb9462913c718838c2),(286,p 0x3ef9ec58d62863125cb41c990628f34518828c2),(238,p 0x3e631821080c63091c318818c2)] ?_
  decide +kernel

theorem step8099 : Forces 16 158 12 [1,3,0,0,8,0,9,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 9998 [(57,p 0x3e7b583dab3e7a9264c41cb94628f34618830c2),(29,p 0x3e7b583dab3662925ca41c992628f34518828c2),(774,p 0x3e7b583dab3662925ca41c990628f34518828c2),(28,p 0x3e7b583dab3262925ca41c990628d2c518828c2),(172,p 0x1f39ac2e52924c941c78e62891c318818c2)] ?_
  decide +kernel

theorem step13693 : Forces 16 158 13 [1,3,0,0,8,0,9,0,6,0,10,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step13694 : Forces 16 158 13 [1,3,12,0,8,0,9,0,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step13695 : Forces 16 158 13 [1,3,0,12,8,0,9,0,6,0,10,0,11,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step13696 : Forces 16 158 13 [1,3,0,0,8,12,9,0,6,0,10,0,11,5,2] [] Required := by
  refine priced 10000 [(91,p 0xf9ec59f3d49325a0e2d061482913c718838c2),(727,p 0xf9ec59b31492e520e250612828f34518828c2),(455,p 0x18c61529491084091c318818c2)] ?_
  decide +kernel

theorem step13697 : Forces 16 158 13 [1,3,0,0,8,0,9,12,6,0,10,0,11,5,2] [] Required := by
  refine collision 7 9 12 15 18 ?_
  decide +kernel

theorem step13698 : Forces 16 158 13 [1,3,0,0,8,0,9,0,6,12,10,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step13699 : Forces 16 158 13 [1,3,0,0,8,0,9,0,6,0,10,12,11,5,2] [] Required := by
  refine priced 10004 [(267,p 0x3e62925cb41ca92628f3c618830c2),(400,p 0x3662925ca41c990628f2c518828c2),(133,p 0x2e5a9254941c88e628b2c418820c2),(133,p 0x2e5a9254941c88e628b24418820c2),(134,p 0x2e5a924c941c88e628b24418820c2),(133,p 0x2e529244841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8100 : Forces 16 158 12 [1,3,0,0,8,0,9,0,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step13693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13694⟩, step13695⟩, True.intro⟩, step13696⟩, True.intro⟩, step13697⟩, True.intro⟩, step13698⟩, True.intro⟩, step13699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3720 : Forces 16 158 11 [1,3,0,0,8,0,9,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step8093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8094⟩, step8095⟩, True.intro⟩, step8096⟩, True.intro⟩, step8097⟩, True.intro⟩, step8098⟩, True.intro⟩, step8099⟩, step8100⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
