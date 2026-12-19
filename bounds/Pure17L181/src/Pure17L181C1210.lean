import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12374 : Forces 17 181 11 [1,6,9,0,4,0,8,0,0,0,0,0,0,0,3,2] [10] Required := by
  refine priced 282 [(4,p 0x430c30b6cb25a0e54931478c41862083102),(4,p 0x430c30b6cae5a0e54831478c41862083102),(12,p 0x430c2eb6cae520e4c831478c41852082902),(8,p 0x430b6cb2baa4a0e44731458841842082102),(4,p 0x42db2caeaa2420e3c63142108),(2,p 0x42db2baa99084063182108)] ?_
  decide +kernel

theorem step12375 : Forces 17 181 11 [1,6,9,10,4,0,8,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x2186185b6592d072a498a1cc40c61863083182),(4,p 0x2186185b6572d072a418a1cc40c61863083182),(12,p 0x86185d6d95ca41c99062873103186),(8,p 0x2185b6595d5250722398a),(4,p 0x216d965755121071e318a),(2,p 0x216d95d54c8420318c)] ?_
  decide +kernel

theorem step12376 : Forces 17 181 11 [1,6,9,0,4,10,8,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(177,p 0x2186185b6d92d0716830a41488e41872083902),(177,p 0x218617db6572d0714830941478c41862083102),(354,p 0x2186175b657290712830841478c41852082902),(354,p 0x85b6595d544841c2108),(442,p 0x216d95d54c84202108)] ?_
  decide +kernel

theorem step12377 : Forces 17 181 11 [1,6,9,0,4,0,8,10,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(120,p 0x218618616cc4a0624e54a31489041872083902),(60,p 0x2186185b64c4a05a4e54931488e41862083102),(60,p 0x2186185b64c4a05a4e54931478c41862083102),(119,p 0x2186175b64b4a0524e4c831478c41852082902),(180,p 0x218616d964b4a0524e4c831468a41852082902),(180,p 0x218616d95cb4a0524e4c831468a41852082902),(179,p 0x218616d95cb4a0524e44831468a41852082902),(240,p 0x216d95d725291a318a)] ?_
  decide +kernel

theorem step28995 : Forces 17 181 12 [1,6,9,0,4,0,8,0,10,0,0,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x2186185b3149325a0e54931478c41862083102),(4,p 0x2186185b31492e5a0e54831478c41862083102),(12,p 0x2186175b31492e520e4c831478c41852082902),(8,p 0x2185b6592d492a4a0e44731458841842082102),(4,p 0x216d9657294922420e3c63142108),(2,p 0x85b657294a1084063182108)] ?_
  decide +kernel

theorem step28996 : Forces 17 181 12 [1,6,9,11,4,0,8,0,10,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step28997 : Forces 17 181 12 [1,6,9,0,4,11,8,0,10,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step28998 : Forces 17 181 12 [1,6,9,0,4,0,8,11,10,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(60,p 0x10c30c2d98a48c5205a8e54931478c41862083102),(299,p 0x10c30bed98a48b5205a8e4c931478c41852082902),(240,p 0x10c30b6c98a48b5205a8e4c931468a41852082902),(179,p 0x10c30b6c96a48b520528e4c931468a41852082902),(240,p 0x10c2eb6c96a48b520528e4c831468a41852082902),(180,p 0x216d95ca528318c)] ?_
  decide +kernel

theorem step54223 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,11,0,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step54224 : Forces 17 181 13 [1,6,9,12,4,0,8,0,10,11,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step54225 : Forces 17 181 13 [1,6,9,0,4,12,8,0,10,11,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step54226 : Forces 17 181 13 [1,6,9,0,4,0,8,12,10,11,0,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x430c2d98b50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step72609 : Forces 17 181 14 [1,6,9,0,4,0,8,0,10,11,12,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72610 : Forces 17 181 14 [1,6,9,13,4,0,8,0,10,11,12,0,0,0,3,2] [] Required := by
  refine collision 0 5 8 11 33 ?_
  decide +kernel

theorem step72611 : Forces 17 181 14 [1,6,9,0,4,13,8,0,10,11,12,0,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step72612 : Forces 17 181 14 [1,6,9,0,4,0,8,13,10,11,12,0,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step72613 : Forces 17 181 14 [1,6,9,0,4,0,8,0,10,11,12,13,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(1,p 0x10c27b5835ab2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step72614 : Forces 17 181 14 [1,6,9,0,4,0,8,0,10,11,12,0,13,0,3,2] [] Required := by
  refine priced 9997 [(441,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(147,p 0x42839a84d62c6b1431892e520e4c831468a41852082902),(147,p 0x42839a84d62c6b1431892e520e44831468a41852082902),(294,p 0x42839a6cc62ca92838f1cc5162906),(295,p 0x739c)] ?_
  decide +kernel

theorem step72615 : Forces 17 181 14 [1,6,9,0,4,0,8,0,10,11,12,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54227 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,11,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72610⟩, True.intro⟩, step72611⟩, True.intro⟩, step72612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72613⟩, step72614⟩, step72615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54228 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,11,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(294,p 0x86141ac426ad43569325a0e54931478e41862083102),(294,p 0x86141ac366ad431692e520e4c831478c41852082902),(294,p 0x86141ac3662d431692e520e44831468a41852082902),(294,p 0x84d6b45ad621081a318a),(295,p 0xe7385ad6)] ?_
  decide +kernel

theorem step54229 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,11,0,0,12,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x8507350c26ad435692e5a0e54931478e41862083102),(371,p 0x8507350b66ad431692e520e4c831468a41852082902),(370,p 0x2141cd36c96b50b5a4992838f1cc5162906)] ?_
  decide +kernel

theorem step54230 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,11,0,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step28999 : Forces 17 181 12 [1,6,9,0,4,0,8,0,10,11,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54224⟩, True.intro⟩, step54225⟩, True.intro⟩, step54226⟩, True.intro⟩, True.intro⟩, step54227⟩, step54228⟩, step54229⟩, step54230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54231 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,0,11,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step54232 : Forces 17 181 13 [1,6,9,12,4,0,8,0,10,0,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step54233 : Forces 17 181 13 [1,6,9,0,4,12,8,0,10,0,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step54234 : Forces 17 181 13 [1,6,9,0,4,0,8,12,10,0,11,0,0,0,3,2] [] Required := by
  refine priced 9997 [(377,p 0x86185062cd98a48c5205a8e54931478c41862083102),(189,p 0x86184d62cc98a48b5205a8e4c831468a41852082902),(189,p 0x86184d62cc96a48b520528e4c831468a41852082902),(188,p 0x8617cd62cc96a48b520528e4c831468a41852082902),(189,p 0x42d98c60a528318c)] ?_
  decide +kernel

theorem step72616 : Forces 17 181 14 [1,6,9,0,4,0,8,0,10,12,11,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72617 : Forces 17 181 14 [1,6,9,13,4,0,8,0,10,12,11,0,0,0,3,2] [] Required := by
  refine collision 0 5 8 11 33 ?_
  decide +kernel

theorem step72618 : Forces 17 181 14 [1,6,9,0,4,13,8,0,10,12,11,0,0,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x430c28316358a1ac4992d0714830941478e41862083102),(454,p 0x10c2d9ac58c628a92838841858a41852082902),(909,p 0x1f6cc6304210)] ?_
  decide +kernel

theorem step72619 : Forces 17 181 14 [1,6,9,0,4,0,8,13,10,12,11,0,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step72620 : Forces 17 181 14 [1,6,9,0,4,0,8,0,10,12,11,13,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(1,p 0x10c27b5835ab2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step72621 : Forces 17 181 14 [1,6,9,0,4,0,8,0,10,12,11,0,13,0,3,2] [] Required := by
  refine priced 9997 [(441,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(147,p 0x42839a84d62c6b1431892e520e4c831468a41852082902),(147,p 0x42839a84d62c6b1431892e520e44831468a41852082902),(294,p 0x42839a6cc62ca92838f1cc5162906),(295,p 0x739c)] ?_
  decide +kernel

theorem step72622 : Forces 17 181 14 [1,6,9,0,4,0,8,0,10,12,11,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54235 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,12,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72617⟩, True.intro⟩, step72618⟩, True.intro⟩, step72619⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72620⟩, step72621⟩, step72622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54236 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,0,11,12,0,0,3,2] [] Required := by
  refine priced 10004 [(93,p 0x86141ac20d5a1354932620e54a31488e41872083902),(370,p 0x86141ac20d59b3549325a0e4c931478e41862083102),(123,p 0x86141ac20d59b3149325a0e4c931478e41862083102),(62,p 0x86141ac20d59b3149325a0e4c931478c41852082902),(93,p 0x86141ac1ad59931492e520e44831468a41852082902),(370,p 0x20e70a5284210)] ?_
  decide +kernel

theorem step54237 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,0,11,0,12,0,3,2] [] Required := by
  refine priced 10002 [(157,p 0x8507350a0c59b31492e5a0e54931478e41862083102),(314,p 0x85073509ec59b31492e5a0e4c931478c41852082902),(288,p 0x85073509cc59b31492e520e4c831478c41852082902),(53,p 0x850734e9ac5992d492a4a0e44831468a41852082902),(235,p 0x2141cd3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step54238 : Forces 17 181 13 [1,6,9,0,4,0,8,0,10,0,11,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29000 : Forces 17 181 12 [1,6,9,0,4,0,8,0,10,0,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54232⟩, True.intro⟩, step54233⟩, True.intro⟩, step54234⟩, True.intro⟩, step54235⟩, True.intro⟩, step54236⟩, step54237⟩, step54238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29001 : Forces 17 181 12 [1,6,9,0,4,0,8,0,10,0,0,11,0,0,3,2] [] Required := by
  refine priced 9999 [(351,p 0x10c2835885b3549325a0e54931478e41862083102),(58,p 0x10c2835885b31492e520e4c931478c41862083102),(59,p 0x10c283586d931492e520e4c931478c41852082902),(58,p 0x10c283586d931492e520e4c831468a41852082902),(293,p 0x10c283586d931492a520e4c831468a41852082902),(58,p 0x10c283586d931492a520e44831468a41852082902),(117,p 0x84d6b4b94a508420318c),(526,p 0x39ce2e5294)] ?_
  decide +kernel

theorem step29002 : Forces 17 181 12 [1,6,9,0,4,0,8,0,10,0,0,0,11,0,3,2] [] Required := by
  refine priced 10001 [(217,p 0x10a0e6a185b35492e5a0e54931478e41862083102),(25,p 0x10a0e6a175b31492e5a0e4c931478c41852082902),(483,p 0x10a0e6a175b31492e520e4c831478c41852082902),(24,p 0x10a0e6a16db31492e520e4c831468a41852082902),(24,p 0x10a0e6a16d92d492e520e4c831468a41852082902),(314,p 0x42839a6d95cb524a92838f1cc5162106),(72,p 0x2e5294)] ?_
  decide +kernel

theorem step29003 : Forces 17 181 12 [1,6,9,0,4,0,8,0,10,0,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step12378 : Forces 17 181 11 [1,6,9,0,4,0,8,0,10,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step28995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28996⟩, True.intro⟩, step28997⟩, True.intro⟩, step28998⟩, True.intro⟩, step28999⟩, step29000⟩, step29001⟩, step29002⟩, step29003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29004 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,10,0,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a8cb25a0e54931478c41862083102),(4,p 0x2186184d5a8cae5a0e54831478c41862083102),(12,p 0x2186174d5a8cae520e4c831478c41852082902),(8,p 0x2185b64c5a8baa4a0e44731458841842082102),(4,p 0x216d964b5a8aa2420e3c63142108),(2,p 0x85b64b5ac99084063182108)] ?_
  decide +kernel

theorem step29005 : Forces 17 181 12 [1,6,9,11,4,0,8,0,0,10,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step29006 : Forces 17 181 12 [1,6,9,0,4,11,8,0,0,10,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step29007 : Forces 17 181 12 [1,6,9,0,4,0,8,11,0,10,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(25,p 0x10c30c27ad46cc4a05a4e54a31488e41872083902),(125,p 0x10c30c26ad464c4a05a4e54a31488e41862083102),(74,p 0x10c30ba6ad464b4a05a4e4c931478c41852082902),(225,p 0x10c30ba6ad464b4a0524e4c831478c41852082902),(75,p 0x10c30b66ad464b4a0524e4c831478c41852082902),(249,p 0x10c30b66ad464b4a0524e44831468a41852082902),(150,p 0x10c2eb662d45cb4a0524e44831468a41852082902),(399,p 0x10b6cae5ad425291a318a)] ?_
  decide +kernel

theorem step54239 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,10,0,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step54240 : Forces 17 181 13 [1,6,9,12,4,0,8,0,11,10,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step54241 : Forces 17 181 13 [1,6,9,0,4,12,8,0,11,10,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step54242 : Forces 17 181 13 [1,6,9,0,4,0,8,12,11,10,0,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x430c2d98b50c5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step72623 : Forces 17 181 14 [1,6,9,0,4,0,8,0,11,10,12,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72624 : Forces 17 181 14 [1,6,9,13,4,0,8,0,11,10,12,0,0,0,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step72625 : Forces 17 181 14 [1,6,9,0,4,13,8,0,11,10,12,0,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step72626 : Forces 17 181 14 [1,6,9,0,4,0,8,13,11,10,12,0,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step72627 : Forces 17 181 14 [1,6,9,0,4,0,8,0,11,10,12,13,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(1,p 0x10c27b5835ab2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step72628 : Forces 17 181 14 [1,6,9,0,4,0,8,0,11,10,12,0,13,0,3,2] [] Required := by
  refine priced 9999 [(415,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(38,p 0x42839a84e62c6b1431892e5a0e4c931478c41852082902),(264,p 0x42839a84d62c6b1431892e520e44831468a41852082902),(264,p 0x42839a6cc62ca92838f1cc5162906),(113,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step72629 : Forces 17 181 14 [1,6,9,0,4,0,8,0,11,10,12,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54243 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,10,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72624⟩, True.intro⟩, step72625⟩, True.intro⟩, step72626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72627⟩, step72628⟩, step72629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54244 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,10,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(294,p 0x86141ac426ad43569325a0e54931478e41862083102),(294,p 0x86141ac366ad431692e520e4c831478c41852082902),(294,p 0x86141ac3662d431692e520e44831468a41852082902),(294,p 0x84d6b45ad621081a318a),(295,p 0xe7385ad6)] ?_
  decide +kernel

theorem step54245 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,10,0,0,12,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x8507350c26ad435692e5a0e54931478e41862083102),(371,p 0x8507350b66ad431692e520e4c831468a41852082902),(370,p 0x2141cd36c96b50b5a4992838f1cc5162906)] ?_
  decide +kernel

theorem step54246 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,10,0,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29008 : Forces 17 181 12 [1,6,9,0,4,0,8,0,11,10,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54240⟩, True.intro⟩, step54241⟩, True.intro⟩, step54242⟩, True.intro⟩, True.intro⟩, step54243⟩, step54244⟩, step54245⟩, step54246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54247 : Forces 17 181 13 [1,6,9,0,4,0,8,0,0,10,11,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step54248 : Forces 17 181 13 [1,6,9,12,4,0,8,0,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step54249 : Forces 17 181 13 [1,6,9,0,4,12,8,0,0,10,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step54250 : Forces 17 181 13 [1,6,9,0,4,0,8,12,0,10,11,0,0,0,3,2] [] Required := by
  refine priced 10002 [(229,p 0x86185062c83146cc4a0624e54a31488e41872083902),(21,p 0x86185062c6b1464b4a05a4e4c931478e41862083102),(271,p 0x86184d62c6b1464b4a0524e44831468a41852082902),(375,p 0x86174d62c63145cb4a0524e44831468a41852082902),(417,p 0x10b6631825291a318a)] ?_
  decide +kernel

theorem step72630 : Forces 17 181 14 [1,6,9,0,4,0,8,0,12,10,11,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72631 : Forces 17 181 14 [1,6,9,13,4,0,8,0,12,10,11,0,0,0,3,2] [] Required := by
  refine collision 0 5 8 11 33 ?_
  decide +kernel

theorem step72632 : Forces 17 181 14 [1,6,9,0,4,13,8,0,12,10,11,0,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step72633 : Forces 17 181 14 [1,6,9,0,4,0,8,13,12,10,11,0,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step72634 : Forces 17 181 14 [1,6,9,0,4,0,8,0,12,10,11,13,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x430a0d6106ac835435a932620e54a31478e41872083902),(1,p 0x10c27b5835ab2e520e44831468a41852082902)] ?_
  decide +kernel

theorem step92504 : Forces 17 181 15 [1,6,9,0,4,0,8,0,12,10,11,0,13,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step92505 : Forces 17 181 15 [1,6,9,14,4,0,8,0,12,10,11,0,13,0,3,2] [] Required := by
  refine collision 1 5 8 11 33 ?_
  decide +kernel

theorem step92506 : Forces 17 181 15 [1,6,9,0,4,14,8,0,12,10,11,0,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step92507 : Forces 17 181 15 [1,6,9,0,4,0,8,14,12,10,11,0,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step92508 : Forces 17 181 15 [1,6,9,0,4,0,8,0,12,10,11,14,13,0,3,2] [] Required := by
  refine priced 10001 [(175,p 0x850734839841cb325a0e54931478e41862083102),(264,p 0x850734839841cb325a0e4c931478e41862083102),(175,p 0x42839a41cc2e520e4c831468c41852082902),(263,p 0x42839a41cc2a4a0e44731458a41852082902),(790,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step92509 : Forces 17 181 15 [1,6,9,0,4,0,8,0,12,10,11,0,13,14,3,2] [] Required := by
  refine priced 10000 [(147,p 0x84e62c6b1431892e5a0e4c831478c41852082902),(294,p 0x84e62c6b1431892e520e4c831478c41852082902),(147,p 0x84d62c6b1431892e520e4c831468a41852082902),(147,p 0x3e6b16318a2e520e44831458a41852082902),(883,p 0x6cc62c990838f1cc5162106)] ?_
  decide +kernel

theorem step72635 : Forces 17 181 14 [1,6,9,0,4,0,8,0,12,10,11,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step92504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92505⟩, True.intro⟩, step92506⟩, True.intro⟩, step92507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92508⟩, True.intro⟩, step92509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72636 : Forces 17 181 14 [1,6,9,0,4,0,8,0,12,10,11,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54251 : Forces 17 181 13 [1,6,9,0,4,0,8,0,12,10,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72631⟩, True.intro⟩, step72632⟩, True.intro⟩, step72633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72634⟩, step72635⟩, step72636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54252 : Forces 17 181 13 [1,6,9,0,4,0,8,0,0,10,11,12,0,0,3,2] [] Required := by
  refine priced 10003 [(299,p 0x86141ac20d58f6a8db2620e54a31488e41872083902),(91,p 0x86141ac20d58d6a8cae520e4c831478c41852082902),(253,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(92,p 0x86141ac1cd58d6a8cae520e44831468a41852082902),(34,p 0x4309cd60d6accae520e44831468a41852082902),(345,p 0x41ce264210)] ?_
  decide +kernel

theorem step54253 : Forces 17 181 13 [1,6,9,0,4,0,8,0,0,10,11,0,12,0,3,2] [] Required := by
  refine priced 9997 [(195,p 0x8507350a0c590628db25a0e54a31488e41872083902),(195,p 0x85073509ec58d628cae5a0e4c931478c41852082902),(147,p 0x85073509cc58d628cae5a0e4c831478c41852082902),(48,p 0x85073509ac58d628bae520e44831468a41852082902),(195,p 0x850734f9ac58c628bae520e44831468a41852082902),(244,p 0x10a0e69b318b2e990838f1cc5162106)] ?_
  decide +kernel

theorem step54254 : Forces 17 181 13 [1,6,9,0,4,0,8,0,0,10,11,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29009 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,10,11,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54248⟩, True.intro⟩, step54249⟩, True.intro⟩, step54250⟩, step54251⟩, True.intro⟩, True.intro⟩, step54252⟩, step54253⟩, step54254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29010 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,10,0,11,0,0,3,2] [] Required := by
  refine priced 10001 [(270,p 0x10c283588505a8db2620e54a31488e41872083902),(271,p 0x10c2835874d5a8cae520e4c831478c41852082902),(270,p 0x10c283586cc5a8caa520e4c831468a41852082902),(270,p 0x839c2d6b264210)] ?_
  decide +kernel

theorem step29011 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,10,0,0,11,0,3,2] [] Required := by
  refine priced 10000 [(103,p 0x10a0e6a18505a8db25a0e54a31488e41872083902),(77,p 0x10a0e6a184d5a8dae5a0e54931478e41862083102),(103,p 0x10a0e6a184d5a8cae5a0e54931478e41862083102),(205,p 0x10a0e6a174d5a8cae5a0e4c931478c41852082902),(309,p 0x10a0e6a16cd5a8bae520e44831468a41852082902),(231,p 0x42839a6d92d6a2e990838f1cc5162106),(77,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step29012 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,10,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step12379 : Forces 17 181 11 [1,6,9,0,4,0,8,0,0,10,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step29004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29005⟩, True.intro⟩, step29006⟩, True.intro⟩, step29007⟩, step29008⟩, True.intro⟩, step29009⟩, step29010⟩, step29011⟩, step29012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29013 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,0,10,0,0,0,3,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b36cb25a0e54931478c41862083102),(4,p 0x21861418b36cae5a0e54831478c41862083102),(12,p 0x21861398b36cae520e4c831478c41852082902),(8,p 0x2185b318b32baa4a0e44731458841842082102),(4,p 0x216d9318b2eaa2420e3c63142108),(2,p 0x85b318c2a99084063182108)] ?_
  decide +kernel

theorem step29014 : Forces 17 181 12 [1,6,9,11,4,0,8,0,0,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step29015 : Forces 17 181 12 [1,6,9,0,4,11,8,0,0,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step29016 : Forces 17 181 12 [1,6,9,0,4,0,8,11,0,0,10,0,0,0,3,2] [] Required := by
  refine priced 10001 [(192,p 0x10c30a0c59b64c4a05a4e4c931488e41862083102),(421,p 0x10c309ec59b64b4a05a4e4c931478c41852082902),(268,p 0x10c2f9ac5995cb4a0524e44831468a41852082902),(77,p 0x216d9318b2e4a523463142108),(230,p 0x42d98c61725291a318a)] ?_
  decide +kernel

theorem step54255 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,0,10,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step54256 : Forces 17 181 13 [1,6,9,12,4,0,8,0,11,0,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step54257 : Forces 17 181 13 [1,6,9,0,4,12,8,0,11,0,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step54258 : Forces 17 181 13 [1,6,9,0,4,0,8,12,11,0,10,0,0,0,3,2] [] Required := by
  refine priced 9997 [(377,p 0x86185062cd98a48c5205a8e54931478c41862083102),(189,p 0x86184d62cc98a48b5205a8e4c831468a41852082902),(189,p 0x86184d62cc96a48b520528e4c831468a41852082902),(188,p 0x8617cd62cc96a48b520528e4c831468a41852082902),(189,p 0x42d98c60a528318c)] ?_
  decide +kernel

theorem step72637 : Forces 17 181 14 [1,6,9,0,4,0,8,0,11,12,10,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72638 : Forces 17 181 14 [1,6,9,13,4,0,8,0,11,12,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step72639 : Forces 17 181 14 [1,6,9,0,4,13,8,0,11,12,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x430c28316358a1ac4992d0714830941478e41862083102),(454,p 0x10c2d9ac58c628a92838841858a41852082902),(909,p 0x1f6cc6304210)] ?_
  decide +kernel

theorem step72640 : Forces 17 181 14 [1,6,9,0,4,0,8,13,11,12,10,0,0,0,3,2] [] Required := by
  refine priced 9999 [(100,p 0x430c28316418a1ac48c620630e5ca31489041872083902),(200,p 0x10c30a0c58d628631254931478e41862083102),(99,p 0x10c309cc58d62863124c831478c41852082902),(214,p 0x10c309cc58d62863124c831468c41852082902),(271,p 0x86174d62c631444831458a41852082902),(357,p 0x216cc630318c)] ?_
  decide +kernel

theorem step72641 : Forces 17 181 14 [1,6,9,0,4,0,8,0,11,12,10,13,0,0,3,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step72642 : Forces 17 181 14 [1,6,9,0,4,0,8,0,11,12,10,0,13,0,3,2] [] Required := by
  refine priced 9999 [(287,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(345,p 0x42839a84f62c6b1431892e5a0e4c931478c41852082902),(58,p 0x2141cd366b16318a2a4a0e44731458a41852082902),(172,p 0x2141cd366b16318a2a4a0e3c731458a41842082102),(230,p 0x42839a6cc62c992838f1cc5162106)] ?_
  decide +kernel

theorem step72643 : Forces 17 181 14 [1,6,9,0,4,0,8,0,11,12,10,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54259 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,12,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72638⟩, True.intro⟩, step72639⟩, True.intro⟩, step72640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72641⟩, step72642⟩, step72643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54260 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,0,10,12,0,0,3,2] [] Required := by
  refine priced 10004 [(93,p 0x86141ac20d5a1354932620e54a31488e41872083902),(370,p 0x86141ac20d59b3549325a0e4c931478e41862083102),(123,p 0x86141ac20d59b3149325a0e4c931478e41862083102),(62,p 0x86141ac20d59b3149325a0e4c931478c41852082902),(93,p 0x86141ac1ad59931492e520e44831468a41852082902),(370,p 0x20e70a5284210)] ?_
  decide +kernel

theorem step54261 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,0,10,0,12,0,3,2] [] Required := by
  refine priced 10002 [(157,p 0x8507350a0c59b31492e5a0e54931478e41862083102),(314,p 0x85073509ec59b31492e5a0e4c931478c41852082902),(288,p 0x85073509cc59b31492e520e4c831478c41852082902),(53,p 0x850734e9ac5992d492a4a0e44831468a41852082902),(235,p 0x2141cd3663165cb524992838f1cc5162106)] ?_
  decide +kernel

theorem step54262 : Forces 17 181 13 [1,6,9,0,4,0,8,0,11,0,10,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29017 : Forces 17 181 12 [1,6,9,0,4,0,8,0,11,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54256⟩, True.intro⟩, step54257⟩, True.intro⟩, step54258⟩, True.intro⟩, step54259⟩, True.intro⟩, step54260⟩, step54261⟩, step54262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54263 : Forces 17 181 13 [1,6,9,0,4,0,8,0,0,11,10,0,0,0,3,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step54264 : Forces 17 181 13 [1,6,9,12,4,0,8,0,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step54265 : Forces 17 181 13 [1,6,9,0,4,12,8,0,0,11,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step54266 : Forces 17 181 13 [1,6,9,0,4,0,8,12,0,11,10,0,0,0,3,2] [] Required := by
  refine priced 10002 [(229,p 0x86185062c83146cc4a0624e54a31488e41872083902),(21,p 0x86185062c6b1464b4a05a4e4c931478e41862083102),(271,p 0x86184d62c6b1464b4a0524e44831468a41852082902),(375,p 0x86174d62c63145cb4a0524e44831468a41852082902),(417,p 0x10b6631825291a318a)] ?_
  decide +kernel

theorem step72644 : Forces 17 181 14 [1,6,9,0,4,0,8,0,12,11,10,0,0,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step72645 : Forces 17 181 14 [1,6,9,13,4,0,8,0,12,11,10,0,0,0,3,2] [] Required := by
  refine collision 0 5 8 11 33 ?_
  decide +kernel

theorem step72646 : Forces 17 181 14 [1,6,9,0,4,13,8,0,12,11,10,0,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step72647 : Forces 17 181 14 [1,6,9,0,4,0,8,13,12,11,10,0,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step72648 : Forces 17 181 14 [1,6,9,0,4,0,8,0,12,11,10,13,0,0,3,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step72649 : Forces 17 181 14 [1,6,9,0,4,0,8,0,12,11,10,0,13,0,3,2] [] Required := by
  refine priced 10000 [(156,p 0x42839a85062c6b1435892e5a0e54931478e41862083102),(156,p 0x42839a84e62c6b1431892e5a0e4c931478c41852082902),(469,p 0x42839a84e62c6b1431892e5a0e4c831478c41852082902),(313,p 0x42839a6cc62c990838f1cc5162106)] ?_
  decide +kernel

theorem step72650 : Forces 17 181 14 [1,6,9,0,4,0,8,0,12,11,10,0,0,13,3,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step54267 : Forces 17 181 13 [1,6,9,0,4,0,8,0,12,11,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72645⟩, True.intro⟩, step72646⟩, True.intro⟩, step72647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72648⟩, step72649⟩, step72650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54268 : Forces 17 181 13 [1,6,9,0,4,0,8,0,0,11,10,12,0,0,3,2] [] Required := by
  refine priced 10003 [(299,p 0x86141ac20d58f6a8db2620e54a31488e41872083902),(91,p 0x86141ac20d58d6a8cae520e4c831478c41852082902),(253,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(92,p 0x86141ac1cd58d6a8cae520e44831468a41852082902),(34,p 0x4309cd60d6accae520e44831468a41852082902),(345,p 0x41ce264210)] ?_
  decide +kernel

theorem step54269 : Forces 17 181 13 [1,6,9,0,4,0,8,0,0,11,10,0,12,0,3,2] [] Required := by
  refine priced 9997 [(195,p 0x8507350a0c590628db25a0e54a31488e41872083902),(195,p 0x85073509ec58d628cae5a0e4c931478c41852082902),(147,p 0x85073509cc58d628cae5a0e4c831478c41852082902),(48,p 0x85073509ac58d628bae520e44831468a41852082902),(195,p 0x850734f9ac58c628bae520e44831468a41852082902),(244,p 0x10a0e69b318b2e990838f1cc5162106)] ?_
  decide +kernel

theorem step54270 : Forces 17 181 13 [1,6,9,0,4,0,8,0,0,11,10,0,0,12,3,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step29018 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,11,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step54263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step54264⟩, True.intro⟩, step54265⟩, True.intro⟩, step54266⟩, step54267⟩, True.intro⟩, True.intro⟩, step54268⟩, step54269⟩, step54270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29019 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,0,10,11,0,0,3,2] [] Required := by
  refine priced 10001 [(130,p 0x10c2835841ab42db2620e54931478e41862083102),(543,p 0x10c2835841ab36cb25a0e4c931478e41862083102),(47,p 0x10c2835841ab36cae520e44831468a41852082902),(17,p 0x10c2735835ab32cae520e44831468a41852082902),(284,p 0x10738aa64210)] ?_
  decide +kernel

theorem step29020 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,0,10,0,11,0,3,2] [] Required := by
  refine priced 10003 [(360,p 0x10a0e6a1418b36cae5a0e54931478e41862083102),(181,p 0x10a0e6a1418b36cae5a0e4c931478c41852082902),(270,p 0x10a0e6a1358b36bae520e44831468a41852082902),(180,p 0x42839a6cc62cbae992838f1cc5162106)] ?_
  decide +kernel

theorem step29021 : Forces 17 181 12 [1,6,9,0,4,0,8,0,0,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 13 16 16 ?_
  decide +kernel

theorem step12380 : Forces 17 181 11 [1,6,9,0,4,0,8,0,0,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step29013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29014⟩, True.intro⟩, step29015⟩, True.intro⟩, step29016⟩, step29017⟩, step29018⟩, True.intro⟩, step29019⟩, step29020⟩, step29021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12381 : Forces 17 181 11 [1,6,9,0,4,0,8,0,0,0,0,10,0,0,3,2] [] Required := by
  refine priced 10002 [(138,p 0x218506b10c2db2620e54a31488e41872083902),(105,p 0x218506b10b6cb25a0e54931478c41862083102),(66,p 0x218506b0eb6cae520e4c931478c41852082902),(408,p 0x218506b0eb6cae520e4c831478c41852082902),(65,p 0x218506b0db2cae520e4c831478c41852082902),(40,p 0x218506b0db2cae520e4c831468a41852082902),(131,p 0x426b5a5d54c8420318c),(198,p 0x41ce2eaa64210)] ?_
  decide +kernel

theorem step12382 : Forces 17 181 11 [1,6,9,0,4,0,8,0,0,0,0,0,10,0,3,2] [] Required := by
  refine priced 10003 [(385,p 0x2141cd430b6dae5a0e54931478e41862083102),(55,p 0x2141cd42db6bae520e4c831468a41852082902),(384,p 0x2141cd42db6bae520e44831468a41852082902),(28,p 0x2141cd3adb2bae520e44831468a41852082902),(82,p 0x850734db2bae990838f1cc5162106),(82,p 0x2141cd36caeaa6420e3c73142908),(248,p 0x739c5d54c8420318c)] ?_
  decide +kernel

theorem step12383 : Forces 17 181 11 [1,6,9,0,4,0,8,0,0,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step4293 : Forces 17 181 10 [1,6,9,0,4,0,8,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step12374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12375⟩, True.intro⟩, step12376⟩, True.intro⟩, step12377⟩, step12378⟩, step12379⟩, step12380⟩, step12381⟩, step12382⟩, step12383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4294 : Forces 17 181 10 [1,6,0,9,4,0,8,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(120,p 0x430c2eb6cae5a0e4c8314398834518828c2),(723,p 0x430c2eb6cae520e4c8314398834518828c2),(121,p 0x430b6cb2bae520e4c8314398834518828c2),(120,p 0x216d965755121071e318a1c318818c2),(121,p 0xe738baa4a52)] ?_
  decide +kernel

theorem step4295 : Forces 17 181 10 [1,6,0,0,4,9,8,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(129,p 0x430c30c2db25a0e29061482913c718838c2),(23,p 0x430c30b6cae5a0e250612828f3c618830c2),(251,p 0x430c2fb6cae5a0e250612828f34618830c2),(106,p 0x430c2fb6cae5a0e250612828f34518828c2),(8,p 0x430c2db2cae520e250610828d2c518828c2),(288,p 0x430c2db2cae520e210610828d2c518828c2),(8,p 0x430c2db2bae520e210610828d2c518828c2),(23,p 0x10c2cb2baa990838b1c318818c2),(76,p 0x10bacb2baa990838b1c318818c2),(23,p 0x10bacaebaa990838b1c318818c2),(68,p 0x10b6caebaa89083891c318818c2),(8,p 0x42db2baea9084091c318818c2),(53,p 0x10b6caeba642101c318818c2),(15,p 0x10b6caeaa642101c318818c2),(53,p 0x2135ad2eaa642101c318818c2)] ?_
  decide +kernel

theorem step4296 : Forces 17 181 10 [1,6,0,0,4,0,8,9,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(129,p 0x430c30c2d98940c49cb9462913c718838c2),(65,p 0x430c30b6c98940b49ca9462913c618830c2),(65,p 0x430c30b6c98940b49ca92628f34618830c2),(65,p 0x430c30b6c96940b49ca92628f34618830c2),(129,p 0x430c30b6c96940b49c992628f34518828c2),(291,p 0x430c2db2b96940a49c890628d2c518828c2),(97,p 0x430badb2b96940a49c890628d2c518828c2),(65,p 0x85b6575c94a468c62891c318818c2),(162,p 0x216d95d525290c63091c318818c2),(65,p 0x85b6575494a4318c1c318818c2)] ?_
  decide +kernel

end Pure17L181
