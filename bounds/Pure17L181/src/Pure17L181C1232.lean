import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29593 : Forces 17 181 12 [1,6,8,0,10,0,4,0,9,0,0,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x2186185b3149325a0e54931478c41862083102),(4,p 0x2186185b31492e5a0e54831478c41862083102),(12,p 0x2186175b31492e520e4c831478c41852082902),(8,p 0x2185b6592d492a4a0e44731458841842082102),(4,p 0x216d9657294922420e3c63142108),(2,p 0x85b657294a1084063182108)] ?_
  decide +kernel

theorem step29594 : Forces 17 181 12 [1,6,8,11,10,0,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c2d98a4992d072a498a1cc40c61863083182),(4,p 0x10c30c2d98a4972d072a418a1cc40c61863083182),(12,p 0x430c2eb662925ca41c99062873103186),(8,p 0x10c2db2c96a495250722398a),(4,p 0x10b6cb2b94a49121071e318a),(2,p 0x42db2b94a508420318c)] ?_
  decide +kernel

theorem step29595 : Forces 17 181 12 [1,6,8,0,10,11,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step29596 : Forces 17 181 12 [1,6,8,0,10,0,4,11,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step54785 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,11,0,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step54786 : Forces 17 181 13 [1,6,8,12,10,0,4,0,9,11,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step54787 : Forces 17 181 13 [1,6,8,0,10,12,4,0,9,11,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(142,p 0x861861356a1ab4992d0714830941478e41862083102),(48,p 0x861861356a1ab497290714830941478e41862083102),(142,p 0x861861356a18b497290714830941478e41862083102),(47,p 0x86185b356a18b497290714830941478e41862083102),(142,p 0x86185b356a18b497290714830941478c41862083102),(237,p 0x86185b356a18b497290712830841468c41862083102),(1090,p 0x7db64b5ac4210),(143,p 0xd6b45ad6)] ?_
  decide +kernel

theorem step54788 : Forces 17 181 13 [1,6,8,0,10,0,4,12,9,11,0,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x430c2d98b50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step72926 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,11,12,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72927 : Forces 17 181 14 [1,6,8,13,10,0,4,0,9,11,12,0,0,0,3,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step72928 : Forces 17 181 14 [1,6,8,0,10,13,4,0,9,11,12,0,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step72929 : Forces 17 181 14 [1,6,8,0,10,0,4,13,9,11,12,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step72930 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,11,12,13,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step72931 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,11,12,0,13,0,3,2] [] Required := by
  refine priced 10002 [(335,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(168,p 0x42839a84f62c6b1431892e5a0e4c831478c41852082902),(112,p 0x42839a84e62c6b1431892e5a0e4c831478a41852082902),(279,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(223,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step72932 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,11,12,0,0,13,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x10b66316318a264a0e3c731458a41842082102),(1428,p 0x6d9318b22420e3c63142108),(1429,p 0x6cc6304210)] ?_
  decide +kernel

theorem step54789 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,11,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72927⟩, True.intro⟩, step72928⟩, True.intro⟩, step72929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72930⟩, step72931⟩, step72932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54790 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,11,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(294,p 0x86141ac427ad4356932620e54a31478e41872083902),(588,p 0x86141ac3662d431692a520e4c831468a41852082902),(589,p 0xe7385ad6)] ?_
  decide +kernel

theorem step54791 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,11,0,0,12,0,3,2] [] Required := by
  refine priced 9999 [(29,p 0x8507350c282d4356932620e5ca31488e41872083902),(29,p 0x8507350c282d43569325a0e54a31478e41872083902),(117,p 0x8507350c272d435692e5a0e54931478e41872083902),(612,p 0x8507350b66ad431692e520e4c831478a41852082902),(350,p 0x2141cd36c96b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step54792 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,11,0,0,0,12,3,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step29597 : Forces 17 181 12 [1,6,8,0,10,0,4,0,9,11,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54786⟩, True.intro⟩, step54787⟩, True.intro⟩, step54788⟩, True.intro⟩, True.intro⟩, step54789⟩, step54790⟩, step54791⟩, step54792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54793 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,0,11,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step54794 : Forces 17 181 13 [1,6,8,12,10,0,4,0,9,0,11,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step54795 : Forces 17 181 13 [1,6,8,0,10,12,4,0,9,0,11,0,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x86185062cd9aa4972d0716830a41488e41872083902),(513,p 0x216d9318b2e529244841c2108),(769,p 0x85b318c14a5084202108)] ?_
  decide +kernel

theorem step54796 : Forces 17 181 13 [1,6,8,0,10,0,4,12,9,0,11,0,0,0,3,2] [] Required := by
  refine priced 9997 [(377,p 0x86185062cd98a48c5205a8e54931478c41862083102),(189,p 0x86184d62cc98a48b5205a8e4c831468a41852082902),(189,p 0x86184d62cc96a48b520528e4c831468a41852082902),(188,p 0x8617cd62cc96a48b520528e4c831468a41852082902),(189,p 0x42d98c60a528318c)] ?_
  decide +kernel

theorem step72933 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,12,11,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72934 : Forces 17 181 14 [1,6,8,13,10,0,4,0,9,12,11,0,0,0,3,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step72935 : Forces 17 181 14 [1,6,8,0,10,13,4,0,9,12,11,0,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step72936 : Forces 17 181 14 [1,6,8,0,10,0,4,13,9,12,11,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step72937 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,12,11,13,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step72938 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,12,11,0,13,0,3,2] [] Required := by
  refine priced 10002 [(335,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(168,p 0x42839a84f62c6b1431892e5a0e4c831478c41852082902),(112,p 0x42839a84e62c6b1431892e5a0e4c831478a41852082902),(279,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(223,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step72939 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,12,11,0,0,13,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x10b66316318a264a0e3c731458a41842082102),(1428,p 0x6d9318b22420e3c63142108),(1429,p 0x6cc6304210)] ?_
  decide +kernel

theorem step54797 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,12,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72934⟩, True.intro⟩, step72935⟩, True.intro⟩, step72936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72937⟩, step72938⟩, step72939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72940 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,0,11,12,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step72941 : Forces 17 181 14 [1,6,8,13,10,0,4,0,9,0,11,12,0,0,3,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step72942 : Forces 17 181 14 [1,6,8,0,10,13,4,0,9,0,11,12,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step72943 : Forces 17 181 14 [1,6,8,0,10,0,4,13,9,0,11,12,0,0,3,2] [] Required := by
  refine priced 9997 [(121,p 0x430a0d6106acd98a48c520628e54931488e41872083902),(121,p 0x430a0d6106acd98a48c520628e54931478c41862083102),(181,p 0x430a0d6106acd98a48c520628e4c931478c41852082902),(121,p 0x430a0d60f6acd98a48c5205a8e4c931478c41852082902),(241,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(393,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step72944 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,13,11,12,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step72945 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,0,11,12,13,0,3,2] [] Required := by
  refine priced 9995 [(121,p 0x42839a41cc20e59f3549325a0e54931478e41872083902),(182,p 0x42839a41cc20e59b35492e5a0e54931478e41862083102),(242,p 0x42839a41cc20e59b31492e5a0e4c931478c41852082902),(61,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(242,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(182,p 0x739c)] ?_
  decide +kernel

theorem step169662 : Forces 17 181 18 [1,6,8,0,10,0,4,0,9,0,11,12,0,13,3,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step169663 : Forces 17 181 18 [1,6,8,17,10,0,4,0,9,0,11,12,0,13,3,2] [] Required := by
  refine priced 10004 [(233,p 0x10a0d6106ace9aa49931072a498a1cc40e61873083982),(25,p 0x10a0d6106ace9aa4992d072a498a1cc40e61873083982),(56,p 0x10a0d6106ace9aa4972d072a498a1cc40e61873083982),(26,p 0x10a0d6106ace98a4972d072a498a1cc40e61873083982),(213,p 0x10a0d60d6acc96a495290726418a),(227,p 0x109cd60d6acc96a495250722398a),(88,p 0x109ad60d6acc96a495250722398a),(126,p 0x84d6b0c96a495250722398a),(163,p 0x35ad2e529244841c398c),(51,p 0xd6b45a9444841c398c),(50,p 0xd6b4529444841c398c)] ?_
  decide +kernel

theorem step169664 : Forces 17 181 18 [1,6,8,0,10,17,4,0,9,0,11,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step169665 : Forces 17 181 18 [1,6,8,0,10,0,4,17,9,0,11,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step177581 : Forces 17 181 20 [1,6,8,0,10,0,4,0,9,17,11,12,0,13,3,2] [19] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step177582 : Forces 17 181 20 [1,6,8,19,10,0,4,0,9,17,11,12,0,13,3,2] [] Required := by
  refine collision 2 5 8 11 37 ?_
  decide +kernel

theorem step177583 : Forces 17 181 20 [1,6,8,0,10,19,4,0,9,17,11,12,0,13,3,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step177584 : Forces 17 181 20 [1,6,8,0,10,0,4,19,9,17,11,12,0,13,3,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step177585 : Forces 17 181 20 [1,6,8,0,10,0,4,0,9,17,11,12,19,13,3,2] [] Required := by
  refine collision 8 11 12 16 37 ?_
  decide +kernel

theorem step176497 : Forces 17 181 19 [1,6,8,0,10,0,4,0,9,17,11,12,0,13,3,2] [] Required := by
  refine splitGap ?_ step177581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177582⟩, True.intro⟩, step177583⟩, True.intro⟩, step177584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169666 : Forces 17 181 18 [1,6,8,0,10,0,4,0,9,17,11,12,0,13,3,2] [] Required := by
  refine advance 13 16 ?_ step176497
  decide +kernel

theorem step169667 : Forces 17 181 18 [1,6,8,0,10,0,4,0,9,0,11,12,17,13,3,2] [] Required := by
  refine priced 9997 [(769,p 0x1b31492e520e4c831478c41852082902),(769,p 0x5ca524990838f18c5122106)] ?_
  decide +kernel

theorem step148247 : Forces 17 181 17 [1,6,8,0,10,0,4,0,9,0,11,12,0,13,3,2] [] Required := by
  refine splitGap ?_ step169662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169663⟩, True.intro⟩, step169664⟩, True.intro⟩, step169665⟩, True.intro⟩, step169666⟩, True.intro⟩, True.intro⟩, step169667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117064 : Forces 17 181 16 [1,6,8,0,10,0,4,0,9,0,11,12,0,13,3,2] [] Required := by
  refine advance 13 15 ?_ step148247
  decide +kernel

theorem step92588 : Forces 17 181 15 [1,6,8,0,10,0,4,0,9,0,11,12,0,13,3,2] [] Required := by
  refine advance 0 3 ?_ step117064
  decide +kernel

theorem step72946 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,0,11,12,0,13,3,2] [] Required := by
  refine advance 1 3 ?_ step92588
  decide +kernel

theorem step54798 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,0,11,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step72940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72941⟩, True.intro⟩, step72942⟩, True.intro⟩, step72943⟩, True.intro⟩, step72944⟩, True.intro⟩, True.intro⟩, step72945⟩, step72946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54799 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,0,11,0,12,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x8507350a0c59b35492e5a0e54931478e41862083102),(357,p 0x85073509cc59b31492e5a0e4c831478a41852082902),(179,p 0x850734d98c5972d49264a0e3c731458841842082102),(178,p 0x2141cd3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step54800 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,0,11,0,0,12,3,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step29598 : Forces 17 181 12 [1,6,8,0,10,0,4,0,9,0,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54794⟩, True.intro⟩, step54795⟩, True.intro⟩, step54796⟩, True.intro⟩, step54797⟩, True.intro⟩, step54798⟩, step54799⟩, step54800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54801 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,0,0,11,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835885b3149325a0e54931478c41862083102),(4,p 0x10c2835885b31492e5a0e54831478c41862083102),(12,p 0x10c2835875b31492e520e4c831478c41852082902),(8,p 0x10c26b586592d492a4a0e44731458841842082102),(4,p 0x426b5a657294922420e3c63142108),(2,p 0x109ad697294a1084063182108)] ?_
  decide +kernel

theorem step54802 : Forces 17 181 13 [1,6,8,12,10,0,4,0,9,0,0,11,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac42d98a4992d072a498a1cc40c61863083182),(4,p 0x86141ac42d98a4972d072a418a1cc40c61863083182),(12,p 0x218506b0eb662925ca41c99062873103186),(8,p 0x86135ac32c96a495250722398a),(4,p 0x2135ad32b94a49121071e318a),(2,p 0x84d6b4b94a508420318c)] ?_
  decide +kernel

theorem step54803 : Forces 17 181 13 [1,6,8,0,10,12,4,0,9,0,0,11,0,0,3,2] [] Required := by
  refine priced 73 [(4,p 0x86141ac42d9aa4992d0714830a41488e41872083902),(2,p 0x84d6b4baa529244841c2108),(3,p 0x84d6b4b94a5084202108),(2,p 0x426b5a5ca5284210),(4,p 0x74d6b45294)] ?_
  decide +kernel

theorem step54804 : Forces 17 181 13 [1,6,8,0,10,0,4,12,9,0,0,11,0,0,3,2] [] Required := by
  refine priced 10000 [(83,p 0x86141ac42d98a48c520628e5ca31499041882084102),(250,p 0x86141ac3ad98a48b520528e4c931478c41852082902),(417,p 0x86141ac36c98a48b520528e4c931458a41852082902),(250,p 0x86141ac36c98a48b520528e4c831458a41852082902),(167,p 0x84d6b4b94a5063182108)] ?_
  decide +kernel

theorem step54805 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,12,0,11,0,0,3,2] [] Required := by
  refine priced 10002 [(258,p 0x86141ac4282d4356932620e54a31478e41872083902),(206,p 0x86141ac3662d431692e520e4c831478a41852082902),(51,p 0x86141ac3662d431692a520e4c831478a41852082902),(361,p 0x86141ac3662d431692a520e4c831468a41852082902),(52,p 0x109ad6992d6a22420e3c63142108),(412,p 0xe7385ad6)] ?_
  decide +kernel

theorem step72947 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,0,12,11,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step72948 : Forces 17 181 14 [1,6,8,13,10,0,4,0,9,0,12,11,0,0,3,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step72949 : Forces 17 181 14 [1,6,8,0,10,13,4,0,9,0,12,11,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step72950 : Forces 17 181 14 [1,6,8,0,10,0,4,13,9,0,12,11,0,0,3,2] [] Required := by
  refine priced 9997 [(121,p 0x430a0d6106acd98a48c520628e54931488e41872083902),(121,p 0x430a0d6106acd98a48c520628e54931478c41862083102),(181,p 0x430a0d6106acd98a48c520628e4c931478c41852082902),(121,p 0x430a0d60f6acd98a48c5205a8e4c931478c41852082902),(241,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(393,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step72951 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,13,12,11,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step72952 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,0,12,11,13,0,3,2] [] Required := by
  refine priced 9995 [(121,p 0x42839a41cc20e59f3549325a0e54931478e41872083902),(182,p 0x42839a41cc20e59b35492e5a0e54931478e41862083102),(242,p 0x42839a41cc20e59b31492e5a0e4c931478c41852082902),(61,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(242,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(182,p 0x739c)] ?_
  decide +kernel

theorem step72953 : Forces 17 181 14 [1,6,8,0,10,0,4,0,9,0,12,11,0,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac1ad59931492a520e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step54806 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,0,12,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step72947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72948⟩, True.intro⟩, step72949⟩, True.intro⟩, step72950⟩, True.intro⟩, step72951⟩, True.intro⟩, True.intro⟩, step72952⟩, step72953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54807 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,0,0,11,12,0,3,2] [] Required := by
  refine priced 10000 [(182,p 0x850734839885b35492e5a0e54931478c41852082902),(727,p 0x850734839875b31492e520e4c831478c41852082902),(182,p 0x41ce2ea94a49121071e318a)] ?_
  decide +kernel

theorem step54808 : Forces 17 181 13 [1,6,8,0,10,0,4,0,9,0,0,11,0,12,3,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step29599 : Forces 17 181 12 [1,6,8,0,10,0,4,0,9,0,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step54801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54802⟩, True.intro⟩, step54803⟩, True.intro⟩, step54804⟩, True.intro⟩, step54805⟩, step54806⟩, True.intro⟩, step54807⟩, step54808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29600 : Forces 17 181 12 [1,6,8,0,10,0,4,0,9,0,0,0,11,0,3,2] [] Required := by
  refine priced 10001 [(405,p 0x10a0e6a185b35492e5a0e54931478e41862083102),(144,p 0x10a0e6a175b31492e520e4c831478a41852082902),(29,p 0x10a0e6a16d92d492a520e4c831468a41852082902),(318,p 0x10a0e69d6d92d492a520e44731458a41842082102),(38,p 0x10a0e69b6572d49264a0e3c731458a41842082102),(164,p 0x42839a6d95cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step29601 : Forces 17 181 12 [1,6,8,0,10,0,4,0,9,0,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step12806 : Forces 17 181 11 [1,6,8,0,10,0,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step29593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29594⟩, True.intro⟩, step29595⟩, True.intro⟩, step29596⟩, True.intro⟩, step29597⟩, step29598⟩, step29599⟩, step29600⟩, step29601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12807 : Forces 17 181 11 [1,6,8,0,0,10,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step12808 : Forces 17 181 11 [1,6,8,0,0,0,4,10,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step29602 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,10,0,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a862d264b41caa678c41862083102),(4,p 0x2186184d5a862d25cb41caa278c41862083102),(12,p 0x2186174d5a862d25ca41c9a278c41852082902),(8,p 0x2185b64c5a85ad254941c89e58841842082102),(4,p 0x10b6cb25ad444841c79a2108),(2,p 0x10b6c96b5884206962108)] ?_
  decide +kernel

theorem step29603 : Forces 17 181 12 [1,6,8,11,0,0,4,0,9,10,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step54809 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,10,0,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step54810 : Forces 17 181 13 [1,6,8,12,11,0,4,0,9,10,0,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x861861356a18b4992d072a498a1cc40c61863083182),(4,p 0x861861356a18b4972d072a418a1cc40c61863083182),(12,p 0x2186174d5a862d25ca41c99062873103186),(8,p 0x8616d9316a16b495250722398a),(4,p 0x42db2c96b51121071e318a),(2,p 0x10b6c96b588420318c)] ?_
  decide +kernel

theorem step54811 : Forces 17 181 13 [1,6,8,0,11,12,4,0,9,10,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x861861356a1ab4972d0716830a41488e41872083902),(527,p 0x10b6cae5ad444841c2108),(526,p 0x10b6c96b5884202108),(526,p 0x3adb25ad6)] ?_
  decide +kernel

theorem step54812 : Forces 17 181 13 [1,6,8,0,11,0,4,12,9,10,0,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x430c2d98b50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step54813 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,10,12,0,0,0,3,2] [] Required := by
  refine priced 10000 [(335,p 0x86185062c8314398932620e5ca31478e41872083902),(31,p 0x86174d62c631431892a520e44731458a41852082902),(30,p 0x86174d62c631431892a520e44731458a41842082102),(31,p 0x8616cd62c631431892a520e44731458a41842082102),(488,p 0x430b66316318a2a4a0e44731458a41842082102),(183,p 0x430b66316318a264a0e3c731458a41842082102)] ?_
  decide +kernel

theorem step54814 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,10,0,12,0,0,3,2] [] Required := by
  refine priced 10003 [(286,p 0x86141ac427ad4356932620e54a31478e41872083902),(285,p 0x86141ac3662d431692a520e4c831468a41852082902),(286,p 0x86141ac3662d431692a520e4c731468a41852082902),(286,p 0x426b5a64b5a889083873182108)] ?_
  decide +kernel

theorem step54815 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,10,0,0,12,0,3,2] [] Required := by
  refine priced 10002 [(282,p 0x8507350c26ad435692e5a0e54931478e41862083102),(469,p 0x8507350b66ad431692e520e4c831478a41852082902),(47,p 0x8507350b662d42d692a520e44731458a41852082902),(329,p 0x2141cd36c96b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step54816 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,10,0,0,0,12,3,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step29604 : Forces 17 181 12 [1,6,8,0,11,0,4,0,9,10,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54810⟩, True.intro⟩, step54811⟩, True.intro⟩, step54812⟩, True.intro⟩, True.intro⟩, step54813⟩, step54814⟩, step54815⟩, step54816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29605 : Forces 17 181 12 [1,6,8,0,0,11,4,0,9,10,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step29606 : Forces 17 181 12 [1,6,8,0,0,0,4,11,9,10,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step29607 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,10,11,0,0,0,3,2] [] Required := by
  refine priced 10004 [(324,p 0x10c30a0c590628731264c41cbaa78e41872083902),(7,p 0x10c30a0c58e6286b125cb41caa678e41872083902),(95,p 0x10c2e9ac58c628631254a41c89e58a41852082902),(103,p 0x8616cd62c631454941c89e58a41842082102),(442,p 0x8616cc62c631454941c89e58a41842082102),(103,p 0x8616cc62c63144c941c79e58a41842082102),(58,p 0x42d98c6084207962108)] ?_
  decide +kernel

theorem step29608 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,10,0,11,0,0,3,2] [] Required := by
  refine priced 10003 [(266,p 0x10c283588505a86ad264c41cbaa88e41872083902),(543,p 0x10c283586cc5a862d254a41c99e68a41852082902),(48,p 0x10c26b5864c5a85ad254a41c89e58a41842082102),(25,p 0x216cd6b0c96b51121071e6922106),(48,p 0x85b35ac325ad444841c79a2108),(12,p 0x2135ad325ad444841c79a2108),(97,p 0x2135ad325ad444841c7962108),(72,p 0x84d6b45ad644841c7962108),(24,p 0x2135ad16b5884207962108)] ?_
  decide +kernel

theorem step29609 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,10,0,0,11,0,3,2] [] Required := by
  refine priced 9999 [(412,p 0x10a0e6a184d5a86ad25cb41caa678e41862083102),(103,p 0x10a0e6a16cd5a862d254a41c9a268a41852082902),(207,p 0x10a0e69f6cc5a85ad254a41c89e58a41842082102),(206,p 0x10a0e69b6cc5a85ad254941c89e58841842082102),(103,p 0x10a0e69b64c5a85ad254941c89e58841842082102),(103,p 0x10a0e69b64b5a85ad24c941c79e58841842082102)] ?_
  decide +kernel

theorem step29610 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,10,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step12809 : Forces 17 181 11 [1,6,8,0,0,0,4,0,9,10,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step29602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29603⟩, step29604⟩, step29605⟩, True.intro⟩, step29606⟩, True.intro⟩, True.intro⟩, step29607⟩, step29608⟩, step29609⟩, step29610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29611 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,0,10,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36629264b41caa678c41862083102),(4,p 0x21861418b3662925cb41caa278c41862083102),(12,p 0x21861398b3662925ca41c9a278c41852082902),(8,p 0x2185b318b325a9254941c89e58841842082102),(4,p 0x216d9318b2e529244841c79a2108),(2,p 0x85b318c14a5084206962108)] ?_
  decide +kernel

theorem step29612 : Forces 17 181 12 [1,6,8,11,0,0,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(101,p 0x10c30a0c59b3549325a0e55320a40e51872883942),(17,p 0x10c30a0c59b3149325a0e55320a40e51872883942),(101,p 0x10c30a0c59b3149325a0e5511ca40e51872883942),(135,p 0x10c309ac59b31492e520e4cf1ca40a51852882942),(387,p 0x10c309ac59931492a520e4cf1ca40a51852882942),(67,p 0x2185b358b325a9254941c89e2948),(236,p 0x2185b318b325a9254941c89e2948),(67,p 0x2185b318b325a924c941c89a2948),(152,p 0x85b6cc62cb94a49321071e294a)] ?_
  decide +kernel

theorem step54817 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,0,10,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step54818 : Forces 17 181 13 [1,6,8,12,11,0,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step54819 : Forces 17 181 13 [1,6,8,0,11,12,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(226,p 0x86185062ce9aa4992d0716830941478e41872083902),(150,p 0x86185062cd98a4992d0714830941478e41872083902),(150,p 0x430b66b1664b524992838841858a41842082102),(527,p 0x430b66b1664b524992838841858841842082102),(150,p 0x85b64c62cb94a4932107122106),(150,p 0x85b64c62c5a9444841c2108),(301,p 0x3ad98c60a5284210)] ?_
  decide +kernel

theorem step54820 : Forces 17 181 13 [1,6,8,0,11,0,4,12,9,0,10,0,0,0,3,2] [] Required := by
  refine priced 9997 [(377,p 0x86185062cd98a48c5205a8e54931478c41862083102),(189,p 0x86184d62cc98a48b5205a8e4c831468a41852082902),(189,p 0x86184d62cc96a48b520528e4c831468a41852082902),(188,p 0x8617cd62cc96a48b520528e4c831468a41852082902),(189,p 0x42d98c60a528318c)] ?_
  decide +kernel

theorem step54821 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,12,10,0,0,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x86185062c8314358932620e5ca31478e41872083902),(334,p 0x430b66b16318a2a4a0e44731458a41842082102),(333,p 0x430b66316318a2a4a0e3c731458a41842082102),(111,p 0x430b66316318a264a0e3c731458841842082102),(111,p 0x85b64c62c89083873182108)] ?_
  decide +kernel

theorem step72954 : Forces 17 181 14 [1,6,8,0,11,0,4,0,9,0,10,12,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step72955 : Forces 17 181 14 [1,6,8,13,11,0,4,0,9,0,10,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x430a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x10c2835839ab3662925ca41c99062873103186),(8,p 0x2184d6b0c96a495250722398a),(4,p 0x84d6b4b94a49121071e318a),(2,p 0x2135ad14a508420318c)] ?_
  decide +kernel

theorem step72956 : Forces 17 181 14 [1,6,8,0,11,13,4,0,9,0,10,12,0,0,3,2] [] Required := by
  refine priced 10003 [(488,p 0x430a0d6106ace9aa4992d0714830941478e41872083902),(488,p 0x216cd6b0b94a4932107122106),(244,p 0x85b35ac16a5112107122106),(243,p 0x85b35ac14a5112107122106),(244,p 0x216cd6b0529444841c2108),(244,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step72957 : Forces 17 181 14 [1,6,8,0,11,0,4,13,9,0,10,12,0,0,3,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step72958 : Forces 17 181 14 [1,6,8,0,11,0,4,0,9,13,10,12,0,0,3,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step72959 : Forces 17 181 14 [1,6,8,0,11,0,4,0,9,0,10,12,13,0,3,2] [] Required := by
  refine priced 9995 [(121,p 0x42839a41cc20e59f3549325a0e54931478e41872083902),(182,p 0x42839a41cc20e59b35492e5a0e54931478e41862083102),(242,p 0x42839a41cc20e59b31492e5a0e4c931478c41852082902),(61,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(242,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(182,p 0x739c)] ?_
  decide +kernel

theorem step169668 : Forces 17 181 18 [1,6,8,0,11,0,4,0,9,0,10,12,0,13,3,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step169669 : Forces 17 181 18 [1,6,8,17,11,0,4,0,9,0,10,12,0,13,3,2] [] Required := by
  refine priced 9999 [(263,p 0x10a0d6106acd98a4972d0726498a1cc40e61873083982),(526,p 0x84d6b0c96a495250722398a),(790,p 0x84d6b0c96a49325071e398a)] ?_
  decide +kernel

theorem step169670 : Forces 17 181 18 [1,6,8,0,11,17,4,0,9,0,10,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step169671 : Forces 17 181 18 [1,6,8,0,11,0,4,17,9,0,10,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step177586 : Forces 17 181 20 [1,6,8,0,11,0,4,0,9,17,10,12,0,13,3,2] [19] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step177587 : Forces 17 181 20 [1,6,8,19,11,0,4,0,9,17,10,12,0,13,3,2] [] Required := by
  refine collision 2 4 9 11 27 ?_
  decide +kernel

theorem step177914 : Forces 17 181 21 [1,6,8,0,11,19,4,0,9,17,10,12,0,13,3,2] [20] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step177915 : Forces 17 181 21 [1,6,8,20,11,19,4,0,9,17,10,12,0,13,3,2] [] Required := by
  refine collision 2 5 9 12 39 ?_
  decide +kernel

theorem step177916 : Forces 17 181 21 [1,6,8,0,11,19,4,20,9,17,10,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b42108)] ?_
  decide +kernel

theorem step177917 : Forces 17 181 21 [1,6,8,0,11,19,4,0,9,17,10,12,20,13,3,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step177588 : Forces 17 181 20 [1,6,8,0,11,19,4,0,9,17,10,12,0,13,3,2] [] Required := by
  refine splitGap ?_ step177914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177918 : Forces 17 181 21 [1,6,8,0,11,0,4,19,9,17,10,12,0,13,3,2] [20] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step177919 : Forces 17 181 21 [1,6,8,20,11,0,4,19,9,17,10,12,0,13,3,2] [] Required := by
  refine collision 2 5 9 12 39 ?_
  decide +kernel

theorem step177920 : Forces 17 181 21 [1,6,8,0,11,20,4,19,9,17,10,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b42108)] ?_
  decide +kernel

theorem step177921 : Forces 17 181 21 [1,6,8,0,11,0,4,19,9,17,10,12,20,13,3,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step177589 : Forces 17 181 20 [1,6,8,0,11,0,4,19,9,17,10,12,0,13,3,2] [] Required := by
  refine splitGap ?_ step177918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177919⟩, True.intro⟩, step177920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177590 : Forces 17 181 20 [1,6,8,0,11,0,4,0,9,17,10,12,19,13,3,2] [] Required := by
  refine priced 10006 [(313,p 0x2e5a0e4c931478c41852082902),(312,p 0x2e520e4c831478c41852082902),(313,p 0x2e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step176498 : Forces 17 181 19 [1,6,8,0,11,0,4,0,9,17,10,12,0,13,3,2] [] Required := by
  refine splitGap ?_ step177586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177587⟩, True.intro⟩, step177588⟩, True.intro⟩, step177589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169672 : Forces 17 181 18 [1,6,8,0,11,0,4,0,9,17,10,12,0,13,3,2] [] Required := by
  refine advance 13 16 ?_ step176498
  decide +kernel

theorem step169673 : Forces 17 181 18 [1,6,8,0,11,0,4,0,9,0,10,12,17,13,3,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step148248 : Forces 17 181 17 [1,6,8,0,11,0,4,0,9,0,10,12,0,13,3,2] [] Required := by
  refine splitGap ?_ step169668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169669⟩, True.intro⟩, step169670⟩, True.intro⟩, step169671⟩, True.intro⟩, step169672⟩, True.intro⟩, True.intro⟩, step169673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117065 : Forces 17 181 16 [1,6,8,0,11,0,4,0,9,0,10,12,0,13,3,2] [] Required := by
  refine advance 13 15 ?_ step148248
  decide +kernel

theorem step92589 : Forces 17 181 15 [1,6,8,0,11,0,4,0,9,0,10,12,0,13,3,2] [] Required := by
  refine advance 0 3 ?_ step117065
  decide +kernel

theorem step72960 : Forces 17 181 14 [1,6,8,0,11,0,4,0,9,0,10,12,0,13,3,2] [] Required := by
  refine advance 1 3 ?_ step92589
  decide +kernel

theorem step54822 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,0,10,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step72954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72955⟩, True.intro⟩, step72956⟩, True.intro⟩, step72957⟩, True.intro⟩, step72958⟩, True.intro⟩, True.intro⟩, step72959⟩, step72960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54823 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,0,10,0,12,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x8507350a0c59b35492e5a0e54931478e41862083102),(357,p 0x85073509cc59b31492e5a0e4c831478a41852082902),(179,p 0x850734d98c5972d49264a0e3c731458841842082102),(178,p 0x2141cd3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step54824 : Forces 17 181 13 [1,6,8,0,11,0,4,0,9,0,10,0,0,12,3,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step29613 : Forces 17 181 12 [1,6,8,0,11,0,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54818⟩, True.intro⟩, step54819⟩, True.intro⟩, step54820⟩, True.intro⟩, step54821⟩, True.intro⟩, step54822⟩, step54823⟩, step54824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29614 : Forces 17 181 12 [1,6,8,0,0,11,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step29615 : Forces 17 181 12 [1,6,8,0,0,0,4,11,9,0,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step29616 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,11,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(324,p 0x10c30a0c590628731264c41cbaa78e41872083902),(7,p 0x10c30a0c58e6286b125cb41caa678e41872083902),(95,p 0x10c2e9ac58c628631254a41c89e58a41852082902),(103,p 0x8616cd62c631454941c89e58a41842082102),(442,p 0x8616cc62c631454941c89e58a41842082102),(103,p 0x8616cc62c63144c941c79e58a41842082102),(58,p 0x42d98c6084207962108)] ?_
  decide +kernel

theorem step54825 : Forces 17 181 13 [1,6,8,0,0,0,4,0,9,0,10,11,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step54826 : Forces 17 181 13 [1,6,8,12,0,0,4,0,9,0,10,11,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0x86141ac20d59b3549325a0e5531ca40e51862883142),(244,p 0x86141ac20d59b3149325a0e4d11ca40e51862883142),(488,p 0x2184d6b06b5664b524a9283913c52902946),(244,p 0x2135ad16a51121071e294a),(243,p 0x7cd6b4529421081a294a)] ?_
  decide +kernel

theorem step72961 : Forces 17 181 14 [1,6,8,0,12,0,4,0,9,0,10,11,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step72962 : Forces 17 181 14 [1,6,8,13,12,0,4,0,9,0,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 21 ?_
  decide +kernel

theorem step72963 : Forces 17 181 14 [1,6,8,0,12,13,4,0,9,0,10,11,0,0,3,2] [] Required := by
  refine priced 10003 [(488,p 0x430a0d6106ace9aa4992d0714830941478e41872083902),(488,p 0x216cd6b0b94a4932107122106),(244,p 0x85b35ac16a5112107122106),(243,p 0x85b35ac14a5112107122106),(244,p 0x216cd6b0529444841c2108),(244,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step72964 : Forces 17 181 14 [1,6,8,0,12,0,4,13,9,0,10,11,0,0,3,2] [] Required := by
  refine priced 9997 [(121,p 0x430a0d6106acd98a48c520628e54931488e41872083902),(121,p 0x430a0d6106acd98a48c520628e54931478c41862083102),(181,p 0x430a0d6106acd98a48c520628e4c931478c41852082902),(121,p 0x430a0d60f6acd98a48c5205a8e4c931478c41852082902),(241,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(393,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step72965 : Forces 17 181 14 [1,6,8,0,12,0,4,0,9,13,10,11,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step72966 : Forces 17 181 14 [1,6,8,0,12,0,4,0,9,0,10,11,13,0,3,2] [] Required := by
  refine priced 9995 [(121,p 0x42839a41cc20e59f3549325a0e54931478e41872083902),(182,p 0x42839a41cc20e59b35492e5a0e54931478e41862083102),(242,p 0x42839a41cc20e59b31492e5a0e4c931478c41852082902),(61,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(242,p 0x42839a41cc1ce59b31492e520e4c831468a41852082902),(182,p 0x739c)] ?_
  decide +kernel

theorem step169674 : Forces 17 181 18 [1,6,8,0,12,0,4,0,9,0,10,11,0,13,3,2] [17] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step169675 : Forces 17 181 18 [1,6,8,17,12,0,4,0,9,0,10,11,0,13,3,2] [] Required := by
  refine priced 9999 [(263,p 0x10a0d6106acd98a4972d0726498a1cc40e61873083982),(526,p 0x84d6b0c96a495250722398a),(790,p 0x84d6b0c96a49325071e398a)] ?_
  decide +kernel

theorem step169676 : Forces 17 181 18 [1,6,8,0,12,17,4,0,9,0,10,11,0,13,3,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step169677 : Forces 17 181 18 [1,6,8,0,12,0,4,17,9,0,10,11,0,13,3,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step177591 : Forces 17 181 20 [1,6,8,0,12,0,4,0,9,17,10,11,0,13,3,2] [19] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step177592 : Forces 17 181 20 [1,6,8,19,12,0,4,0,9,17,10,11,0,13,3,2] [] Required := by
  refine collision 2 4 9 11 27 ?_
  decide +kernel

theorem step177593 : Forces 17 181 20 [1,6,8,0,12,19,4,0,9,17,10,11,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step177594 : Forces 17 181 20 [1,6,8,0,12,0,4,19,9,17,10,11,0,13,3,2] [] Required := by
  refine priced 10 [(1,p 0x8506b06b564c831468a41852082902),(1,p 0x1ad6873182108)] ?_
  decide +kernel

theorem step177595 : Forces 17 181 20 [1,6,8,0,12,0,4,0,9,17,10,11,19,13,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step176499 : Forces 17 181 19 [1,6,8,0,12,0,4,0,9,17,10,11,0,13,3,2] [] Required := by
  refine splitGap ?_ step177591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177592⟩, True.intro⟩, step177593⟩, True.intro⟩, step177594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169678 : Forces 17 181 18 [1,6,8,0,12,0,4,0,9,17,10,11,0,13,3,2] [] Required := by
  refine advance 13 16 ?_ step176499
  decide +kernel

theorem step169679 : Forces 17 181 18 [1,6,8,0,12,0,4,0,9,0,10,11,17,13,3,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step148249 : Forces 17 181 17 [1,6,8,0,12,0,4,0,9,0,10,11,0,13,3,2] [] Required := by
  refine splitGap ?_ step169674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169675⟩, True.intro⟩, step169676⟩, True.intro⟩, step169677⟩, True.intro⟩, step169678⟩, True.intro⟩, True.intro⟩, step169679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117066 : Forces 17 181 16 [1,6,8,0,12,0,4,0,9,0,10,11,0,13,3,2] [] Required := by
  refine advance 13 15 ?_ step148249
  decide +kernel

theorem step92590 : Forces 17 181 15 [1,6,8,0,12,0,4,0,9,0,10,11,0,13,3,2] [] Required := by
  refine advance 0 3 ?_ step117066
  decide +kernel

theorem step72967 : Forces 17 181 14 [1,6,8,0,12,0,4,0,9,0,10,11,0,13,3,2] [] Required := by
  refine advance 1 3 ?_ step92590
  decide +kernel

theorem step54827 : Forces 17 181 13 [1,6,8,0,12,0,4,0,9,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step72961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72962⟩, True.intro⟩, step72963⟩, True.intro⟩, step72964⟩, True.intro⟩, step72965⟩, True.intro⟩, True.intro⟩, step72966⟩, step72967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54828 : Forces 17 181 13 [1,6,8,0,0,12,4,0,9,0,10,11,0,0,3,2] [] Required := by
  refine priced 9999 [(233,p 0x86141ac20d59d354932620e2d062688e41872083902),(232,p 0x86141ac20d59b3549325a0e29062678e41872083902),(465,p 0x86135ac1ad5992d49264a0e21061e48841842082102),(465,p 0x84d6b452942108162108)] ?_
  decide +kernel

theorem step54829 : Forces 17 181 13 [1,6,8,0,0,0,4,12,9,0,10,11,0,0,3,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step54830 : Forces 17 181 13 [1,6,8,0,0,0,4,0,9,12,10,11,0,0,3,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step54831 : Forces 17 181 13 [1,6,8,0,0,0,4,0,9,0,10,11,12,0,3,2] [] Required := by
  refine priced 10001 [(136,p 0x850734839841cb366a9264b41caa678c41862083102),(364,p 0x850734839841cb3662925cb41caa278c41862083102),(136,p 0x850734839841cb3662925cb41caa278c41852082902),(46,p 0x850734839841cb3662925ca41c9a278c41852082902),(45,p 0x850734839841cb36629254a41c9a268a41852082902),(46,p 0x850734839839cb36629254a41c9a268a41852082902),(136,p 0x2141cd325a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step54832 : Forces 17 181 13 [1,6,8,0,0,0,4,0,9,0,10,11,0,12,3,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step29617 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step54825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54826⟩, step54827⟩, step54828⟩, True.intro⟩, step54829⟩, True.intro⟩, step54830⟩, True.intro⟩, True.intro⟩, step54831⟩, step54832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29618 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,0,10,0,11,0,3,2] [] Required := by
  refine priced 10004 [(38,p 0x10a0e6a1418b3a6a9264b41caa678e41872083902),(188,p 0x10a0e6a1418b366a925cb41caa678e41862083102),(189,p 0x10a0e6a1418b366a925cb41caa678e41852082902),(38,p 0x10a0e6a1418b3662925cb41caa678c41852082902),(151,p 0x10a0e6a1418b3662925cb41caa278c41852082902),(151,p 0x10a0e69b358b325a9254a41c89e58a41842082102),(302,p 0x10a0e69b318b2e5a924c941c79e58841842082102)] ?_
  decide +kernel

theorem step29619 : Forces 17 181 12 [1,6,8,0,0,0,4,0,9,0,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 13 15 14 ?_
  decide +kernel

theorem step12810 : Forces 17 181 11 [1,6,8,0,0,0,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step29611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29612⟩, step29613⟩, step29614⟩, True.intro⟩, step29615⟩, True.intro⟩, step29616⟩, True.intro⟩, step29617⟩, step29618⟩, step29619⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
