import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12854 : Forces 17 181 11 [1,6,9,0,8,0,4,0,0,0,0,0,0,0,3,2] [10] Required := by
  refine priced 282 [(4,p 0x430c30b6cb25a0e54931478c41862083102),(4,p 0x430c30b6cae5a0e54831478c41862083102),(12,p 0x430c2eb6cae520e4c831478c41852082902),(8,p 0x430b6cb2baa4a0e44731458841842082102),(4,p 0x42db2caeaa2420e3c63142108),(2,p 0x42db2baa99084063182108)] ?_
  decide +kernel

theorem step12855 : Forces 17 181 11 [1,6,9,10,8,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x2186185b6592d072a498a1cc40c61863083182),(4,p 0x2186185b6572d072a418a1cc40c61863083182),(12,p 0x86185d6d95ca41c99062873103186),(8,p 0x2185b6595d5250722398a),(4,p 0x216d965755121071e318a),(2,p 0x216d95d54c8420318c)] ?_
  decide +kernel

theorem step12856 : Forces 17 181 11 [1,6,9,0,8,10,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(100,p 0x2186185b6d92d0716830a41488e41872083902),(199,p 0x2186185b6d72d0716830a41488e41872083902),(99,p 0x218617db6572d0714830941478c41862083102),(199,p 0x218617db6572d0714830841478c41862083102),(398,p 0x85b6595d544841c2108),(647,p 0x216d95d54c84202108)] ?_
  decide +kernel

theorem step12857 : Forces 17 181 11 [1,6,9,0,8,0,4,10,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(154,p 0x218618616cc4a0624e5ca31489041872083902),(155,p 0x218617db64b4a05a4e4c931478c41852082902),(77,p 0x218617db64b4a05a4e4c931478a41852082902),(155,p 0x2186175b64b4a0524e4c831478a41852082902),(193,p 0x218616d95cb4a0524e4c831478a41852082902),(115,p 0x2185d6d95ca4a0524e44831468a41852082902),(116,p 0x10b6caeb9294863182108),(116,p 0x10b6caea9294863182108),(116,p 0x85b6575494a4318c)] ?_
  decide +kernel

theorem step29719 : Forces 17 181 12 [1,6,9,0,8,0,4,0,10,0,0,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x2186185b3149325a0e54931478c41862083102),(4,p 0x2186185b31492e5a0e54831478c41862083102),(12,p 0x2186175b31492e520e4c831478c41852082902),(8,p 0x2185b6592d492a4a0e44731458841842082102),(4,p 0x216d9657294922420e3c63142108),(2,p 0x85b657294a1084063182108)] ?_
  decide +kernel

theorem step29720 : Forces 17 181 12 [1,6,9,11,8,0,4,0,10,0,0,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c2d98a4992d072a498a1cc40c61863083182),(4,p 0x10c30c2d98a4972d072a418a1cc40c61863083182),(12,p 0x430c2eb662925ca41c99062873103186),(8,p 0x10c2db2c96a495250722398a),(4,p 0x10b6cb2b94a49121071e318a),(2,p 0x42db2b94a508420318c)] ?_
  decide +kernel

theorem step29721 : Forces 17 181 12 [1,6,9,0,8,11,4,0,10,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step29722 : Forces 17 181 12 [1,6,9,0,8,0,4,11,10,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step54913 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,11,0,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step54914 : Forces 17 181 13 [1,6,9,12,8,0,4,0,10,11,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step54915 : Forces 17 181 13 [1,6,9,0,8,12,4,0,10,11,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step54916 : Forces 17 181 13 [1,6,9,0,8,0,4,12,10,11,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step72982 : Forces 17 181 14 [1,6,9,0,8,0,4,0,10,11,12,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72983 : Forces 17 181 14 [1,6,9,13,8,0,4,0,10,11,12,0,0,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step72984 : Forces 17 181 14 [1,6,9,0,8,13,4,0,10,11,12,0,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step72985 : Forces 17 181 14 [1,6,9,0,8,0,4,13,10,11,12,0,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step72986 : Forces 17 181 14 [1,6,9,0,8,0,4,0,10,11,12,13,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step72987 : Forces 17 181 14 [1,6,9,0,8,0,4,0,10,11,12,0,13,0,3,2] [] Required := by
  refine priced 10002 [(335,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(168,p 0x42839a84f62c6b1431892e5a0e4c831478c41852082902),(112,p 0x42839a84e62c6b1431892e5a0e4c831478a41852082902),(279,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(223,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step72988 : Forces 17 181 14 [1,6,9,0,8,0,4,0,10,11,12,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54917 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,11,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72983⟩, True.intro⟩, step72984⟩, True.intro⟩, step72985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72986⟩, step72987⟩, step72988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54918 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,11,0,12,0,0,3,2] [] Required := by
  refine priced 10002 [(258,p 0x86141ac4282d4356932620e54a31478e41872083902),(206,p 0x86141ac3662d431692e520e4c831478a41852082902),(51,p 0x86141ac3662d431692a520e4c831478a41852082902),(361,p 0x86141ac3662d431692a520e4c831468a41852082902),(52,p 0x109ad6992d6a22420e3c63142108),(412,p 0xe7385ad6)] ?_
  decide +kernel

theorem step54919 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,11,0,0,12,0,3,2] [] Required := by
  refine priced 10005 [(150,p 0x8507350c282d43569325a0e54a31478e41872083902),(76,p 0x8507350c272d435692e5a0e54931478e41872083902),(451,p 0x8507350b66ad431692e520e4c831478a41852082902),(150,p 0x850734db662d42d692a520e44731458a41842082102),(38,p 0x850734db25ad42d69264a0e3c731458841842082102),(263,p 0x2141cd36c96b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step54920 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,11,0,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29723 : Forces 17 181 12 [1,6,9,0,8,0,4,0,10,11,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54914⟩, True.intro⟩, step54915⟩, True.intro⟩, step54916⟩, True.intro⟩, True.intro⟩, step54917⟩, step54918⟩, step54919⟩, step54920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54921 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,0,11,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step54922 : Forces 17 181 13 [1,6,9,12,8,0,4,0,10,0,11,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step54923 : Forces 17 181 13 [1,6,9,0,8,12,4,0,10,0,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step54924 : Forces 17 181 13 [1,6,9,0,8,0,4,12,10,0,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step72989 : Forces 17 181 14 [1,6,9,0,8,0,4,0,10,12,11,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72990 : Forces 17 181 14 [1,6,9,13,8,0,4,0,10,12,11,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step72991 : Forces 17 181 14 [1,6,9,0,8,13,4,0,10,12,11,0,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x430c28316358a1ac4972d0716830a41488e41872083902),(513,p 0x42db2631644841c2108),(769,p 0x42d98c6084202108),(1538,p 0x6b5a)] ?_
  decide +kernel

theorem step72992 : Forces 17 181 14 [1,6,9,0,8,0,4,13,10,12,11,0,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step72993 : Forces 17 181 14 [1,6,9,0,8,0,4,0,10,12,11,13,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step72994 : Forces 17 181 14 [1,6,9,0,8,0,4,0,10,12,11,0,13,0,3,2] [] Required := by
  refine priced 10002 [(335,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(168,p 0x42839a84f62c6b1431892e5a0e4c831478c41852082902),(112,p 0x42839a84e62c6b1431892e5a0e4c831478a41852082902),(279,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(223,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step72995 : Forces 17 181 14 [1,6,9,0,8,0,4,0,10,12,11,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54925 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,12,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72990⟩, True.intro⟩, step72991⟩, True.intro⟩, step72992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72993⟩, step72994⟩, step72995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54926 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,0,11,12,0,0,3,2] [] Required := by
  refine priced 10003 [(270,p 0x86141ac20d59d354932620e54931478e41872083902),(271,p 0x86141ac20d59b31492e5a0e4c931478c41852082902),(270,p 0x86141ac1ad59931492e520e4c831478a41852082902),(270,p 0xf7385294)] ?_
  decide +kernel

theorem step54927 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,0,11,0,12,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x8507350a0c59b35492e5a0e54931478e41862083102),(357,p 0x85073509cc59b31492e5a0e4c831478a41852082902),(179,p 0x850734d98c5972d49264a0e3c731458841842082102),(178,p 0x2141cd3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step54928 : Forces 17 181 13 [1,6,9,0,8,0,4,0,10,0,11,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29724 : Forces 17 181 12 [1,6,9,0,8,0,4,0,10,0,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54922⟩, True.intro⟩, step54923⟩, True.intro⟩, step54924⟩, True.intro⟩, step54925⟩, True.intro⟩, step54926⟩, step54927⟩, step54928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29725 : Forces 17 181 12 [1,6,9,0,8,0,4,0,10,0,0,11,0,0,3,2] [] Required := by
  refine priced 9998 [(102,p 0x10c28358861354932620e54a31488e41872083902),(179,p 0x10c2835885d354932620e54931478e41872083902),(128,p 0x10c2835885b31492e5a0e4c931478c41852082902),(77,p 0x10c283586d931492e520e4c831478a41852082902),(358,p 0x10c283586d931492a520e4c831468a41852082902),(51,p 0x10738b94a508420318c),(179,p 0x41ce2e5294)] ?_
  decide +kernel

theorem step29726 : Forces 17 181 12 [1,6,9,0,8,0,4,0,10,0,0,0,11,0,3,2] [] Required := by
  refine priced 10001 [(405,p 0x10a0e6a185b35492e5a0e54931478e41862083102),(144,p 0x10a0e6a175b31492e520e4c831478a41852082902),(29,p 0x10a0e6a16d92d492a520e4c831468a41852082902),(318,p 0x10a0e69d6d92d492a520e44731458a41842082102),(38,p 0x10a0e69b6572d49264a0e3c731458a41842082102),(164,p 0x42839a6d95cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step29727 : Forces 17 181 12 [1,6,9,0,8,0,4,0,10,0,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step12858 : Forces 17 181 11 [1,6,9,0,8,0,4,0,10,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step29719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29720⟩, True.intro⟩, step29721⟩, True.intro⟩, step29722⟩, True.intro⟩, step29723⟩, step29724⟩, step29725⟩, step29726⟩, step29727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29728 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,10,0,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8cb25a0e54931478c41862083102),(4,p 0x2186184d5a8cae5a0e54831478c41862083102),(12,p 0x2186174d5a8cae520e4c831478c41852082902),(8,p 0x2185b64c5a8baa4a0e44731458841842082102),(4,p 0x216d964b5a8aa2420e3c63142108),(2,p 0x85b64b5ac99084063182108)] ?_
  decide +kernel

theorem step29729 : Forces 17 181 12 [1,6,9,11,8,0,4,0,0,10,0,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x10c30c26ad46592d072a498a1cc40c61863083182),(4,p 0x10c30c26ad46572d072a418a1cc40c61863083182),(12,p 0x430c2e9ab5195ca41c99062873103186),(8,p 0x10c2db262d45d5250722398a),(4,p 0x10b6cb25ad455121071e318a),(2,p 0x42db25ad64c8420318c)] ?_
  decide +kernel

theorem step29730 : Forces 17 181 12 [1,6,9,0,8,11,4,0,0,10,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step29731 : Forces 17 181 12 [1,6,9,0,8,0,4,11,0,10,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step54929 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,10,0,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step54930 : Forces 17 181 13 [1,6,9,12,8,0,4,0,11,10,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step54931 : Forces 17 181 13 [1,6,9,0,8,12,4,0,11,10,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step54932 : Forces 17 181 13 [1,6,9,0,8,0,4,12,11,10,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step72996 : Forces 17 181 14 [1,6,9,0,8,0,4,0,11,10,12,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72997 : Forces 17 181 14 [1,6,9,13,8,0,4,0,11,10,12,0,0,0,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step72998 : Forces 17 181 14 [1,6,9,0,8,13,4,0,11,10,12,0,0,0,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step72999 : Forces 17 181 14 [1,6,9,0,8,0,4,13,11,10,12,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step73000 : Forces 17 181 14 [1,6,9,0,8,0,4,0,11,10,12,13,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step73001 : Forces 17 181 14 [1,6,9,0,8,0,4,0,11,10,12,0,13,0,3,2] [] Required := by
  refine priced 122 [(1,p 0x42839a85062c83143589325a0e54a31488e41872083902),(1,p 0x42839a85062c731435892e5a0e54931478e41872083902),(7,p 0x42839a84e62c6b1431892e5a0e4c831478c41852082902),(4,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step73002 : Forces 17 181 14 [1,6,9,0,8,0,4,0,11,10,12,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54933 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,10,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72997⟩, True.intro⟩, step72998⟩, True.intro⟩, step72999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73000⟩, step73001⟩, step73002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54934 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,10,0,12,0,0,3,2] [] Required := by
  refine priced 10002 [(258,p 0x86141ac4282d4356932620e54a31478e41872083902),(206,p 0x86141ac3662d431692e520e4c831478a41852082902),(51,p 0x86141ac3662d431692a520e4c831478a41852082902),(361,p 0x86141ac3662d431692a520e4c831468a41852082902),(52,p 0x109ad6992d6a22420e3c63142108),(412,p 0xe7385ad6)] ?_
  decide +kernel

theorem step54935 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,10,0,0,12,0,3,2] [] Required := by
  refine priced 10005 [(150,p 0x8507350c282d43569325a0e54a31478e41872083902),(76,p 0x8507350c272d435692e5a0e54931478e41872083902),(451,p 0x8507350b66ad431692e520e4c831478a41852082902),(150,p 0x850734db662d42d692a520e44731458a41842082102),(38,p 0x850734db25ad42d69264a0e3c731458841842082102),(263,p 0x2141cd36c96b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step54936 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,10,0,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29732 : Forces 17 181 12 [1,6,9,0,8,0,4,0,11,10,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54930⟩, True.intro⟩, step54931⟩, True.intro⟩, step54932⟩, True.intro⟩, True.intro⟩, step54933⟩, step54934⟩, step54935⟩, step54936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54937 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,10,11,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step54938 : Forces 17 181 13 [1,6,9,12,8,0,4,0,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step54939 : Forces 17 181 13 [1,6,9,0,8,12,4,0,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step54940 : Forces 17 181 13 [1,6,9,0,8,0,4,12,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step73003 : Forces 17 181 14 [1,6,9,0,8,0,4,0,12,10,11,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step73004 : Forces 17 181 14 [1,6,9,13,8,0,4,0,12,10,11,0,0,0,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step73005 : Forces 17 181 14 [1,6,9,0,8,13,4,0,12,10,11,0,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step73006 : Forces 17 181 14 [1,6,9,0,8,0,4,13,12,10,11,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step73007 : Forces 17 181 14 [1,6,9,0,8,0,4,0,12,10,11,13,0,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(200,p 0x10c2835835ab2e5a0e4c831478a41852082902),(133,p 0x10c27b5835ab2a520e44731458a41852082902),(67,p 0x86135ac2a520e44731458a41852082902),(733,p 0x739c)] ?_
  decide +kernel

theorem step73008 : Forces 17 181 14 [1,6,9,0,8,0,4,0,12,10,11,0,13,0,3,2] [] Required := by
  refine priced 122 [(1,p 0x42839a85062c83143589325a0e54a31488e41872083902),(1,p 0x42839a85062c731435892e5a0e54931478e41872083902),(7,p 0x42839a84e62c6b1431892e5a0e4c831478c41852082902),(4,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step73009 : Forces 17 181 14 [1,6,9,0,8,0,4,0,12,10,11,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54941 : Forces 17 181 13 [1,6,9,0,8,0,4,0,12,10,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73004⟩, True.intro⟩, step73005⟩, True.intro⟩, step73006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73007⟩, step73008⟩, step73009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54942 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,10,11,12,0,0,3,2] [] Required := by
  refine priced 9997 [(43,p 0x86141ac20d5906a8db2620e5ca31489041872083902),(178,p 0x86141ac20d5906a8db2620e54931489041872083902),(43,p 0x86141ac20d5906a8db2620e54931488e41872083902),(163,p 0x86141ac20d5906a8db2620e54931478e41872083902),(171,p 0x86141ac1cd58d6a8cae520e44831478a41852082902),(57,p 0x4309ad60d6accae520e44731458a41852082902),(513,p 0x2135ad2a89083863182108)] ?_
  decide +kernel

theorem step73010 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,10,11,0,12,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step73011 : Forces 17 181 14 [1,6,9,13,8,0,4,0,0,10,11,0,12,0,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step73012 : Forces 17 181 14 [1,6,9,0,8,13,4,0,0,10,11,0,12,0,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step73013 : Forces 17 181 14 [1,6,9,0,8,0,4,13,0,10,11,0,12,0,3,2] [] Required := by
  refine priced 10003 [(84,p 0x42839a85062c83146cc4a0624e5ca31489041872083902),(90,p 0x42839a85062c6b1464b4a05a4e4c831478a41852082902),(550,p 0x42839a84d62c6b145cb4a0524e4c831478a41852082902),(90,p 0x42839a84d62c6b145cb4a0524e4c831458a41852082902),(263,p 0x42839a6cd62c63145ca4a04a4e44831458841842082102),(54,p 0x10a0e69b318b2a4a504473142108)] ?_
  decide +kernel

theorem step73014 : Forces 17 181 14 [1,6,9,0,8,0,4,0,13,10,11,0,12,0,3,2] [] Required := by
  refine priced 122 [(1,p 0x42839a85062c83143589325a0e54a31488e41872083902),(1,p 0x42839a85062c731435892e5a0e54931478e41872083902),(7,p 0x42839a84e62c6b1431892e5a0e4c831478c41852082902),(4,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step73015 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,10,11,13,12,0,3,2] [] Required := by
  refine priced 10003 [(135,p 0x42839a41cc20e590728db2620e5c931488e41872083902),(62,p 0x42839a41cc20e58f728db2620e54931478e41872083902),(37,p 0x2141cd20e61072ccae5a0e4c931478e41852082902),(160,p 0x2141cd20e60f72ccae5a0e4c831478c41852082902),(258,p 0x10a0e690730caa520e4c831478a41852082902),(123,p 0x850734baa4a0e44731458a41842082102),(111,p 0x850734baa4a0e44731458841842082102),(61,p 0x850734ba64a0e44731458841842082102),(62,p 0x850734ba64a0e3c731458841842082102),(24,p 0x41ce2a89083873182108),(123,p 0x20e71344841c398c)] ?_
  decide +kernel

theorem step73016 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,10,11,0,12,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54943 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,10,11,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step73010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73011⟩, True.intro⟩, step73012⟩, True.intro⟩, step73013⟩, step73014⟩, True.intro⟩, True.intro⟩, step73015⟩, True.intro⟩, step73016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54944 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,10,11,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29733 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,10,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54938⟩, True.intro⟩, step54939⟩, True.intro⟩, step54940⟩, step54941⟩, True.intro⟩, True.intro⟩, step54942⟩, step54943⟩, step54944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29734 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,10,0,11,0,0,3,2] [] Required := by
  refine priced 10002 [(215,p 0x10c283588505a8db2620e54a31488e41872083902),(123,p 0x10c283586cd5a8cae520e4c831478a41852082902),(184,p 0x10c283586cd5a8caa520e4c831478a41852082902),(16,p 0x10c283586cc5a8caa520e4c831478a41852082902),(123,p 0x10c283586cc5a8caa520e4c831468a41852082902),(184,p 0x10c283586cc5a8caa520e44831468a41852082902),(353,p 0x109ad6992d6a2a89083873182108),(16,p 0x2135ad16b59544841c398c)] ?_
  decide +kernel

theorem step54945 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,10,0,0,11,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e54931478c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e54831478c41862083102),(12,p 0x10a0e6a174d5a8cae520e4c831478c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e44731458841842082102),(4,p 0x20e71964b5a8aa2420e3c63142108),(2,p 0x839c64b5ac99084063182108)] ?_
  decide +kernel

theorem step54946 : Forces 17 181 13 [1,6,9,12,8,0,4,0,0,10,0,0,11,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x8507350c26ad46592d072a498a1cc40c61863083182),(4,p 0x8507350c26ad46572d072a418a1cc40c61863083182),(12,p 0x2141cd42e9ab5195ca41c99062873103186),(8,p 0x850734db262d45d5250722398a),(4,p 0x10738cb25ad455121071e318a),(2,p 0x41ce325ad64c8420318c)] ?_
  decide +kernel

theorem step54947 : Forces 17 181 13 [1,6,9,0,8,12,4,0,0,10,0,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step54948 : Forces 17 181 13 [1,6,9,0,8,0,4,12,0,10,0,0,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step54949 : Forces 17 181 13 [1,6,9,0,8,0,4,0,12,10,0,0,11,0,3,2] [] Required := by
  refine priced 10005 [(150,p 0x8507350c282d43569325a0e54a31478e41872083902),(76,p 0x8507350c272d435692e5a0e54931478e41872083902),(451,p 0x8507350b66ad431692e520e4c831478a41852082902),(150,p 0x850734db662d42d692a520e44731458a41842082102),(38,p 0x850734db25ad42d69264a0e3c731458841842082102),(263,p 0x2141cd36c96b50b5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step73017 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,10,12,0,11,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step73018 : Forces 17 181 14 [1,6,9,13,8,0,4,0,0,10,12,0,11,0,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step73019 : Forces 17 181 14 [1,6,9,0,8,13,4,0,0,10,12,0,11,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x42839a85062c73146d72d0716830a41488e41872083902),(527,p 0x10738c98c59544841c2108),(526,p 0x1073863184c84202108)] ?_
  decide +kernel

theorem step73020 : Forces 17 181 14 [1,6,9,0,8,0,4,13,0,10,12,0,11,0,3,2] [] Required := by
  refine priced 10003 [(84,p 0x42839a85062c83146cc4a0624e5ca31489041872083902),(90,p 0x42839a85062c6b1464b4a05a4e4c831478a41852082902),(550,p 0x42839a84d62c6b145cb4a0524e4c831478a41852082902),(90,p 0x42839a84d62c6b145cb4a0524e4c831458a41852082902),(263,p 0x42839a6cd62c63145ca4a04a4e44831458841842082102),(54,p 0x10a0e69b318b2a4a504473142108)] ?_
  decide +kernel

theorem step73021 : Forces 17 181 14 [1,6,9,0,8,0,4,0,13,10,12,0,11,0,3,2] [] Required := by
  refine priced 122 [(1,p 0x42839a85062c83143589325a0e54a31488e41872083902),(1,p 0x42839a85062c731435892e5a0e54931478e41872083902),(7,p 0x42839a84e62c6b1431892e5a0e4c831478c41852082902),(4,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step73022 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,10,12,13,11,0,3,2] [] Required := by
  refine priced 10003 [(135,p 0x42839a41cc20e590728db2620e5c931488e41872083902),(62,p 0x42839a41cc20e58f728db2620e54931478e41872083902),(37,p 0x2141cd20e61072ccae5a0e4c931478e41852082902),(160,p 0x2141cd20e60f72ccae5a0e4c831478c41852082902),(258,p 0x10a0e690730caa520e4c831478a41852082902),(123,p 0x850734baa4a0e44731458a41842082102),(111,p 0x850734baa4a0e44731458841842082102),(61,p 0x850734ba64a0e44731458841842082102),(62,p 0x850734ba64a0e3c731458841842082102),(24,p 0x41ce2a89083873182108),(123,p 0x20e71344841c398c)] ?_
  decide +kernel

theorem step73023 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,10,12,0,11,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54950 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,10,12,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step73017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73018⟩, True.intro⟩, step73019⟩, True.intro⟩, step73020⟩, step73021⟩, True.intro⟩, True.intro⟩, step73022⟩, True.intro⟩, step73023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54951 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,10,0,12,11,0,3,2] [] Required := by
  refine priced 9994 [(36,p 0x85073483988505a90b66a0e5cb31488e41872083902),(92,p 0x850734839874d5a8cae520e4c931478c41852082902),(693,p 0x850734839874d5a8cae520e4c831478c41852082902),(91,p 0x85073483986cc5a8baa520e4c831458a41842082102),(19,p 0x42739a64b5a8aa6420e3c63142108),(182,p 0x839c64b5a8aa2420e3c63142108),(18,p 0x41ce325ad455121071e318a)] ?_
  decide +kernel

theorem step54952 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,10,0,0,11,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29735 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,10,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step54945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54946⟩, True.intro⟩, step54947⟩, True.intro⟩, step54948⟩, step54949⟩, True.intro⟩, step54950⟩, step54951⟩, True.intro⟩, step54952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29736 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,10,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step12859 : Forces 17 181 11 [1,6,9,0,8,0,4,0,0,10,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step29728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29729⟩, True.intro⟩, step29730⟩, True.intro⟩, step29731⟩, step29732⟩, True.intro⟩, step29733⟩, step29734⟩, step29735⟩, step29736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29737 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,0,10,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36cb25a0e54931478c41862083102),(4,p 0x21861418b36cae5a0e54831478c41862083102),(12,p 0x21861398b36cae520e4c831478c41852082902),(8,p 0x2185b318b32baa4a0e44731458841842082102),(4,p 0x216d9318b2eaa2420e3c63142108),(2,p 0x85b318c2a99084063182108)] ?_
  decide +kernel

theorem step29738 : Forces 17 181 12 [1,6,9,11,8,0,4,0,0,0,10,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b6592d072a498a1cc40c61863083182),(4,p 0x10c30a0c59b6572d072a418a1cc40c61863083182),(12,p 0x430c273166d95ca41c99062873103186),(8,p 0x10c2d98c5995d5250722398a),(4,p 0x10b6c98c59755121071e318a),(2,p 0x42d98c6154c8420318c)] ?_
  decide +kernel

theorem step29739 : Forces 17 181 12 [1,6,9,0,8,11,4,0,0,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step29740 : Forces 17 181 12 [1,6,9,0,8,0,4,11,0,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step54953 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,0,10,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step54954 : Forces 17 181 13 [1,6,9,12,8,0,4,0,11,0,10,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step54955 : Forces 17 181 13 [1,6,9,0,8,12,4,0,11,0,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step54956 : Forces 17 181 13 [1,6,9,0,8,0,4,12,11,0,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step73024 : Forces 17 181 14 [1,6,9,0,8,0,4,0,11,12,10,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step73025 : Forces 17 181 14 [1,6,9,13,8,0,4,0,11,12,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step73026 : Forces 17 181 14 [1,6,9,0,8,13,4,0,11,12,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x430c28316358a1ac4972d0716830a41488e41872083902),(513,p 0x42db2631644841c2108),(769,p 0x42d98c6084202108),(1538,p 0x6b5a)] ?_
  decide +kernel

theorem step73027 : Forces 17 181 14 [1,6,9,0,8,0,4,13,11,12,10,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step73028 : Forces 17 181 14 [1,6,9,0,8,0,4,0,11,12,10,13,0,0,3,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step73029 : Forces 17 181 14 [1,6,9,0,8,0,4,0,11,12,10,0,13,0,3,2] [] Required := by
  refine priced 122 [(1,p 0x42839a85062c83143589325a0e54a31488e41872083902),(1,p 0x42839a85062c731435892e5a0e54931478e41872083902),(7,p 0x42839a84e62c6b1431892e5a0e4c831478c41852082902),(4,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step73030 : Forces 17 181 14 [1,6,9,0,8,0,4,0,11,12,10,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54957 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,12,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73025⟩, True.intro⟩, step73026⟩, True.intro⟩, step73027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73028⟩, step73029⟩, step73030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54958 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,0,10,12,0,0,3,2] [] Required := by
  refine priced 10003 [(270,p 0x86141ac20d59d354932620e54931478e41872083902),(271,p 0x86141ac20d59b31492e5a0e4c931478c41852082902),(270,p 0x86141ac1ad59931492e520e4c831478a41852082902),(270,p 0xf7385294)] ?_
  decide +kernel

theorem step54959 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,0,10,0,12,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x8507350a0c59b35492e5a0e54931478e41862083102),(357,p 0x85073509cc59b31492e5a0e4c831478a41852082902),(179,p 0x850734d98c5972d49264a0e3c731458841842082102),(178,p 0x2141cd3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step54960 : Forces 17 181 13 [1,6,9,0,8,0,4,0,11,0,10,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29741 : Forces 17 181 12 [1,6,9,0,8,0,4,0,11,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54954⟩, True.intro⟩, step54955⟩, True.intro⟩, step54956⟩, True.intro⟩, step54957⟩, True.intro⟩, step54958⟩, step54959⟩, step54960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54961 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,11,10,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step54962 : Forces 17 181 13 [1,6,9,12,8,0,4,0,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step54963 : Forces 17 181 13 [1,6,9,0,8,12,4,0,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step54964 : Forces 17 181 13 [1,6,9,0,8,0,4,12,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step73031 : Forces 17 181 14 [1,6,9,0,8,0,4,0,12,11,10,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step73032 : Forces 17 181 14 [1,6,9,13,8,0,4,0,12,11,10,0,0,0,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step73033 : Forces 17 181 14 [1,6,9,0,8,13,4,0,12,11,10,0,0,0,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step73034 : Forces 17 181 14 [1,6,9,0,8,0,4,13,12,11,10,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step73035 : Forces 17 181 14 [1,6,9,0,8,0,4,0,12,11,10,13,0,0,3,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step73036 : Forces 17 181 14 [1,6,9,0,8,0,4,0,12,11,10,0,13,0,3,2] [] Required := by
  refine priced 122 [(1,p 0x42839a85062c83143589325a0e54a31488e41872083902),(1,p 0x42839a85062c731435892e5a0e54931478e41872083902),(7,p 0x42839a84e62c6b1431892e5a0e4c831478c41852082902),(4,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step73037 : Forces 17 181 14 [1,6,9,0,8,0,4,0,12,11,10,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54965 : Forces 17 181 13 [1,6,9,0,8,0,4,0,12,11,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step73031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73032⟩, True.intro⟩, step73033⟩, True.intro⟩, step73034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73035⟩, step73036⟩, step73037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54966 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,11,10,12,0,0,3,2] [] Required := by
  refine priced 9997 [(43,p 0x86141ac20d5906a8db2620e5ca31489041872083902),(178,p 0x86141ac20d5906a8db2620e54931489041872083902),(43,p 0x86141ac20d5906a8db2620e54931488e41872083902),(163,p 0x86141ac20d5906a8db2620e54931478e41872083902),(171,p 0x86141ac1cd58d6a8cae520e44831478a41852082902),(57,p 0x4309ad60d6accae520e44731458a41852082902),(513,p 0x2135ad2a89083863182108)] ?_
  decide +kernel

theorem step73038 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,11,10,0,12,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step73039 : Forces 17 181 14 [1,6,9,13,8,0,4,0,0,11,10,0,12,0,3,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step73040 : Forces 17 181 14 [1,6,9,0,8,13,4,0,0,11,10,0,12,0,3,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step73041 : Forces 17 181 14 [1,6,9,0,8,0,4,13,0,11,10,0,12,0,3,2] [] Required := by
  refine priced 10000 [(244,p 0x42839a85062c83146cc4a0624e5ca31489041872083902),(175,p 0x42839a84d62c6b145cb4a05a4e4c831478c41852082902),(279,p 0x42839a84d62c6b145cb4a0524e44831458a41852082902),(175,p 0x42839a6cd62c63145ca4a0524e44831458a41842082102),(401,p 0x839c318c1294863182108)] ?_
  decide +kernel

theorem step73042 : Forces 17 181 14 [1,6,9,0,8,0,4,0,13,11,10,0,12,0,3,2] [] Required := by
  refine priced 122 [(1,p 0x42839a85062c83143589325a0e54a31488e41872083902),(1,p 0x42839a85062c731435892e5a0e54931478e41872083902),(7,p 0x42839a84e62c6b1431892e5a0e4c831478c41852082902),(4,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step73043 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,11,10,13,12,0,3,2] [] Required := by
  refine priced 10003 [(135,p 0x42839a41cc20e590728db2620e5c931488e41872083902),(62,p 0x42839a41cc20e58f728db2620e54931478e41872083902),(37,p 0x2141cd20e61072ccae5a0e4c931478e41852082902),(160,p 0x2141cd20e60f72ccae5a0e4c831478c41852082902),(258,p 0x10a0e690730caa520e4c831478a41852082902),(123,p 0x850734baa4a0e44731458a41842082102),(111,p 0x850734baa4a0e44731458841842082102),(61,p 0x850734ba64a0e44731458841842082102),(62,p 0x850734ba64a0e3c731458841842082102),(24,p 0x41ce2a89083873182108),(123,p 0x20e71344841c398c)] ?_
  decide +kernel

theorem step73044 : Forces 17 181 14 [1,6,9,0,8,0,4,0,0,11,10,0,12,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54967 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,11,10,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step73038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73039⟩, True.intro⟩, step73040⟩, True.intro⟩, step73041⟩, step73042⟩, True.intro⟩, True.intro⟩, step73043⟩, True.intro⟩, step73044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54968 : Forces 17 181 13 [1,6,9,0,8,0,4,0,0,11,10,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29742 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,11,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54962⟩, True.intro⟩, step54963⟩, True.intro⟩, step54964⟩, step54965⟩, True.intro⟩, True.intro⟩, step54966⟩, step54967⟩, step54968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29743 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,0,10,11,0,0,3,2] [] Required := by
  refine priced 10003 [(379,p 0x10c2835841ab3edb2620e54931488e41872083902),(151,p 0x10c2835841ab36cae5a0e4c831478c41852082902),(76,p 0x10c283583dab36cae5a0e4c831478c41852082902),(76,p 0x10c2835835ab32caa520e44831468a41852082902),(379,p 0x84d6b4aa689083863182108),(75,p 0x10738aa64210)] ?_
  decide +kernel

theorem step29744 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,0,10,0,11,0,3,2] [] Required := by
  refine priced 9998 [(156,p 0x10a0e6a1418b42db25a0e5ca31488e41872083902),(62,p 0x10a0e6a1418b36cae5a0e54931478e41862083102),(249,p 0x10a0e6a1418b36cae5a0e4c931478c41852082902),(405,p 0x10a0e69b358b32baa4a0e44731458a41842082102),(187,p 0x10a0e69b358b32ba64a0e44731458a41842082102),(62,p 0x42839a6cc62cbaa990838f1cc5162106)] ?_
  decide +kernel

theorem step29745 : Forces 17 181 12 [1,6,9,0,8,0,4,0,0,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step12860 : Forces 17 181 11 [1,6,9,0,8,0,4,0,0,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step29737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29738⟩, True.intro⟩, step29739⟩, True.intro⟩, step29740⟩, step29741⟩, step29742⟩, True.intro⟩, step29743⟩, step29744⟩, step29745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12861 : Forces 17 181 11 [1,6,9,0,8,0,4,0,0,0,0,10,0,0,3,2] [] Required := by
  refine priced 10004 [(233,p 0x218506b10c2db2620e54a31488e41872083902),(174,p 0x218506b10b6cae5a0e4c931478e41852082902),(58,p 0x218506b0eb6cae5a0e4c831478a41852082902),(291,p 0x218506b0db2caa520e4c831478a41852082902),(58,p 0x218506b0db2caa520e44831458a41852082902),(233,p 0x41ce2eaa64210)] ?_
  decide +kernel

theorem step12862 : Forces 17 181 11 [1,6,9,0,8,0,4,0,0,0,0,0,10,0,3,2] [] Required := by
  refine priced 10001 [(118,p 0x2141cd430c2db25a0e54a31488e41872083902),(27,p 0x2141cd430badae5a0e54931478e41872083902),(54,p 0x2141cd430b6dae5a0e54931478e41862083102),(9,p 0x2141cd430b6cae5a0e4c931478e41852082902),(235,p 0x2141cd42fb6cae5a0e4c831478c41852082902),(335,p 0x2141cd42db6bae520e4c831478a41852082902),(254,p 0x850734db2bae992838f1cc5162106),(81,p 0x2e5294)] ?_
  decide +kernel

theorem step12863 : Forces 17 181 11 [1,6,9,0,8,0,4,0,0,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step4469 : Forces 17 181 10 [1,6,9,0,8,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step12854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12855⟩, True.intro⟩, step12856⟩, True.intro⟩, step12857⟩, step12858⟩, step12859⟩, step12860⟩, step12861⟩, step12862⟩, step12863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4470 : Forces 17 181 10 [1,6,0,9,8,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x430c2eb6cae520e4c8314398834518828c2),(167,p 0x430b6cb2bae520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step4471 : Forces 17 181 10 [1,6,0,0,8,9,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x430c30b6dae5a0e2d061482913c718838c2),(1,p 0x430c30b6cae5a0e290610828f34618830c2),(1,p 0x10c2db2baa990838b1c318818c2),(1,p 0x10b6caebaa89083891c318818c2)] ?_
  decide +kernel

theorem step4472 : Forces 17 181 10 [1,6,0,0,8,0,4,9,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(129,p 0x430c30c2d98940c49cb9462913c718838c2),(65,p 0x430c30b6c98940b49ca9462913c618830c2),(65,p 0x430c30b6c98940b49ca92628f34618830c2),(65,p 0x430c30b6c96940b49ca92628f34618830c2),(129,p 0x430c30b6c96940b49c992628f34518828c2),(291,p 0x430c2db2b96940a49c890628d2c518828c2),(97,p 0x430badb2b96940a49c890628d2c518828c2),(65,p 0x85b6575c94a468c62891c318818c2),(162,p 0x216d95d525290c63091c318818c2),(65,p 0x85b6575494a4318c1c318818c2)] ?_
  decide +kernel

end Pure17L181
