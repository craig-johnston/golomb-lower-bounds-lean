import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78847 : Forces 17 181 15 [1,3,8,0,0,0,6,13,10,0,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b314918a40b51caa678c41862083102),(4,p 0x10c30a0c59b314916a40b51caa278c41862083102),(12,p 0x10c309cc59b314916a40a51c9a278c41852082902),(8,p 0x8616cc62cc96a48a52089e58841842082102),(4,p 0x42db263165ca52479a2108),(2,p 0x42d98c60a5286962108)] ?_
  decide +kernel

theorem step78848 : Forces 17 181 15 [1,3,8,14,0,0,6,13,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x86184e62cd98a48b520528e4d11ca40c51852882942),(1,p 0x10b6c98c59729491e314a)] ?_
  decide +kernel

theorem step98756 : Forces 17 181 16 [1,3,8,0,14,0,6,13,10,0,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a48c5205a8e54931478c41862083102),(4,p 0x86185062cd98a48b5205a8e54831478c41862083102),(12,p 0x86184e62cd98a48b520528e4c831478c41852082902),(8,p 0x430b6631664b524529044731458841842082102),(4,p 0x216d9318b2e52923c63142108),(2,p 0x85b318c14a5063182108)] ?_
  decide +kernel

theorem step98757 : Forces 17 181 16 [1,3,8,15,14,0,6,13,10,0,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step98758 : Forces 17 181 16 [1,3,8,0,14,15,6,13,10,0,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 29 ?_
  decide +kernel

theorem step98759 : Forces 17 181 16 [1,3,8,0,14,0,6,13,10,15,9,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x8616cd62c631444831458a41852082902),(2,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step124356 : Forces 17 181 17 [1,3,8,0,14,0,6,13,10,0,9,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step124357 : Forces 17 181 17 [1,3,8,16,14,0,6,13,10,0,9,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124358 : Forces 17 181 17 [1,3,8,0,14,16,6,13,10,0,9,15,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10c2835841ab366292314816a38a51888e41872083902),(2353,p 0x74d6b45294)] ?_
  decide +kernel

theorem step124359 : Forces 17 181 17 [1,3,8,0,14,0,6,13,10,16,9,15,0,0,5,2] [] Required := by
  refine priced 10002 [(268,p 0x86141ac20d58e6a86b525c931478e41872083902),(297,p 0x430a0d60e6ac6b544c831468a41852082902),(328,p 0x2184e6b06b564c731458a41852082902),(417,p 0x109ad6873182108)] ?_
  decide +kernel

theorem step152725 : Forces 17 181 18 [1,3,8,0,14,0,6,13,10,0,9,15,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cd98a48c5205a8e54931478c41862083102),(4,p 0x2141cd20e61072cd98a48b5205a8e54831478c41862083102),(12,p 0x2141cd20e60e72cd98a48b520528e4c831478c41852082902),(8,p 0x42839a64b524529044731458841842082102),(4,p 0x41ce2e52923c63142108),(2,p 0x41ce14a5063182108)] ?_
  decide +kernel

theorem step152726 : Forces 17 181 18 [1,3,8,17,14,0,6,13,10,0,9,15,16,0,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step152727 : Forces 17 181 18 [1,3,8,0,14,17,6,13,10,0,9,15,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 31 ?_
  decide +kernel

theorem step152728 : Forces 17 181 18 [1,3,8,0,14,0,6,13,10,17,9,15,16,0,5,2] [] Required := by
  refine collision 7 10 10 13 40 ?_
  decide +kernel

theorem step152729 : Forces 17 181 18 [1,3,8,0,14,0,6,13,10,0,9,15,16,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step124360 : Forces 17 181 17 [1,3,8,0,14,0,6,13,10,0,9,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step152725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152726⟩, True.intro⟩, step152727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124361 : Forces 17 181 17 [1,3,8,0,14,0,6,13,10,0,9,15,0,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step98760 : Forces 17 181 16 [1,3,8,0,14,0,6,13,10,0,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step124356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124357⟩, True.intro⟩, step124358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124359⟩, True.intro⟩, True.intro⟩, step124360⟩, step124361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98761 : Forces 17 181 16 [1,3,8,0,14,0,6,13,10,0,9,0,15,0,5,2] [] Required := by
  refine priced 10003 [(132,p 0x42839a85062cd9aa48c520628e5c931488e41872083902),(394,p 0x42839a74d62cc96a48b520528e4c831458a41852082902),(921,p 0x2141cd366b165cb524529044731458841842082102),(132,p 0x39ce18c60a528318c)] ?_
  decide +kernel

theorem step98762 : Forces 17 181 16 [1,3,8,0,14,0,6,13,10,0,9,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5063182108)] ?_
  decide +kernel

theorem step78849 : Forces 17 181 15 [1,3,8,0,14,0,6,13,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98757⟩, True.intro⟩, step98758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98759⟩, True.intro⟩, step98760⟩, step98761⟩, step98762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78850 : Forces 17 181 15 [1,3,8,0,0,14,6,13,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10001 [(351,p 0x86185062cd9aa48c520628e2d462688e41872083902),(526,p 0x2185b358b325a9229481e58a41842082102),(176,p 0x10b6c98c59729491a2108),(701,p 0x10b66318294a162108)] ?_
  decide +kernel

theorem step78851 : Forces 17 181 15 [1,3,8,0,0,0,6,13,10,14,9,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step78852 : Forces 17 181 15 [1,3,8,0,0,0,6,13,10,0,9,14,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step78853 : Forces 17 181 15 [1,3,8,0,0,0,6,13,10,0,9,0,14,0,5,2] [] Required := by
  refine priced 10005 [(168,p 0x8507350a0c59b354918a40c51cba688e41872083902),(223,p 0x85073509cc59b314916a40b51c9a278a41852082902),(56,p 0x850734e9ac5992d4914a40a51c99e58a41852082902),(894,p 0x42839a6cd62cb96a48a52089e58841842082102),(782,p 0xc630294a)] ?_
  decide +kernel

theorem step78854 : Forces 17 181 15 [1,3,8,0,0,0,6,13,10,0,9,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step61933 : Forces 17 181 14 [1,3,8,0,0,0,6,13,10,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78848⟩, step78849⟩, step78850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78851⟩, True.intro⟩, step78852⟩, step78853⟩, step78854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78855 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,13,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631264b41caa678c41862083102),(4,p 0x10c30a0c58d62863125cb41caa278c41862083102),(12,p 0x10c309cc58d62863125ca41c9a278c41852082902),(8,p 0x8616cc62c631454941c89e58841842082102),(4,p 0x42db2631644841c79a2108),(2,p 0x42d98c6084206962108)] ?_
  decide +kernel

theorem step78856 : Forces 17 181 15 [1,3,8,14,0,0,6,0,10,13,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step98763 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,13,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step98764 : Forces 17 181 16 [1,3,8,15,14,0,6,0,10,13,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step98765 : Forces 17 181 16 [1,3,8,0,14,15,6,0,10,13,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(465,p 0x430c28316398a1ac4992d0716830941478e41872083902),(465,p 0x10c2d98c58c628a92838841858841842082102),(233,p 0x42d98c6084202108),(465,p 0xeb66318)] ?_
  decide +kernel

theorem step98766 : Forces 17 181 16 [1,3,8,0,14,0,6,15,10,13,9,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac58c62863124c831468a41852082902),(1,p 0x1d6cc630318c),(1,p 0xeb66318)] ?_
  decide +kernel

theorem step124362 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,13,9,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124363 : Forces 17 181 17 [1,3,8,16,14,0,6,0,10,13,9,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124364 : Forces 17 181 17 [1,3,8,0,14,16,6,0,10,13,9,15,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step124365 : Forces 17 181 17 [1,3,8,0,14,0,6,16,10,13,9,15,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step152730 : Forces 17 181 18 [1,3,8,0,14,0,6,0,10,13,9,15,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152731 : Forces 17 181 18 [1,3,8,17,14,0,6,0,10,13,9,15,16,0,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step152732 : Forces 17 181 18 [1,3,8,0,14,17,6,0,10,13,9,15,16,0,5,2] [] Required := by
  refine collision 4 6 11 13 31 ?_
  decide +kernel

theorem step152733 : Forces 17 181 18 [1,3,8,0,14,0,6,17,10,13,9,15,16,0,5,2] [] Required := by
  refine collision 7 10 10 13 40 ?_
  decide +kernel

theorem step152734 : Forces 17 181 18 [1,3,8,0,14,0,6,0,10,13,9,15,16,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step124366 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,13,9,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step152730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152731⟩, True.intro⟩, step152732⟩, True.intro⟩, step152733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124367 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,13,9,15,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98767 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,13,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step124362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124363⟩, True.intro⟩, step124364⟩, True.intro⟩, step124365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124366⟩, step124367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98768 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,13,9,0,15,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x42839a85062c73143589325a0e54931478e41872083902),(526,p 0x2141cd366b16318a2a4a0e44731458a41842082102),(527,p 0x2141cd366b16318a2a4a0e44731458841842082102),(263,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step98769 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,13,9,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step78857 : Forces 17 181 15 [1,3,8,0,14,0,6,0,10,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98764⟩, True.intro⟩, step98765⟩, True.intro⟩, step98766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98767⟩, step98768⟩, step98769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78858 : Forces 17 181 15 [1,3,8,0,0,14,6,0,10,13,9,0,0,0,5,2] [] Required := by
  refine priced 10006 [(143,p 0x86185062c7314358932620e2d062678e41872083902),(286,p 0x86185062c73143589325a0e29062678e41872083902),(285,p 0x430b66b16318a2a4a0e21061e58841842082102),(286,p 0x430b66316318a2a4a0e21061e58841842082102),(286,p 0x10b663182108162108),(143,p 0x1d6cc630294a)] ?_
  decide +kernel

theorem step78859 : Forces 17 181 15 [1,3,8,0,0,0,6,14,10,13,9,0,0,0,5,2] [] Required := by
  refine priced 5 [(1,p 0x10bed9ac58c62889e58841842082102)] ?_
  decide +kernel

theorem step78860 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,13,9,14,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step78861 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,13,9,0,14,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42839a6cd62c631454941c89e58a41842082102),(1666,p 0x318c1a294a)] ?_
  decide +kernel

theorem step78862 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,13,9,0,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step61934 : Forces 17 181 14 [1,3,8,0,0,0,6,0,10,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78856⟩, step78857⟩, step78858⟩, True.intro⟩, step78859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78860⟩, step78861⟩, step78862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78863 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,0,9,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step78864 : Forces 17 181 15 [1,3,8,14,0,0,6,0,10,0,9,13,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 22 ?_
  decide +kernel

theorem step98770 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,0,9,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step98771 : Forces 17 181 16 [1,3,8,15,14,0,6,0,10,0,9,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835839ab3662925ca41c99062873103186),(769,p 0x216cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step98772 : Forces 17 181 16 [1,3,8,0,14,15,6,0,10,0,9,13,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step124368 : Forces 17 181 17 [1,3,8,0,14,0,6,15,10,0,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step124369 : Forces 17 181 17 [1,3,8,16,14,0,6,15,10,0,9,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac1cd59b314916a40a51c99062873103186),(769,p 0x42d9ad61729491e318a)] ?_
  decide +kernel

theorem step124370 : Forces 17 181 17 [1,3,8,0,14,16,6,15,10,0,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124371 : Forces 17 181 17 [1,3,8,0,14,0,6,15,10,16,9,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step152735 : Forces 17 181 18 [1,3,8,0,14,0,6,15,10,0,9,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cd98a48c5205a8e54931478c41862083102),(4,p 0x2141cd20e61072cd98a48b5205a8e54831478c41862083102),(12,p 0x2141cd20e60e72cd98a48b520528e4c831478c41852082902),(8,p 0x42839a64b524529044731458841842082102),(4,p 0x41ce2e52923c63142108),(2,p 0x41ce14a5063182108)] ?_
  decide +kernel

theorem step152736 : Forces 17 181 18 [1,3,8,17,14,0,6,15,10,0,9,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step152737 : Forces 17 181 18 [1,3,8,0,14,17,6,15,10,0,9,13,16,0,5,2] [] Required := by
  refine collision 5 8 10 13 38 ?_
  decide +kernel

theorem step152738 : Forces 17 181 18 [1,3,8,0,14,0,6,15,10,17,9,13,16,0,5,2] [] Required := by
  refine priced 10000 [(161,p 0x2141cd20e61072c83945ca31488e41872083902),(807,p 0x85073483984c831468a41852082902),(322,p 0xe738318c)] ?_
  decide +kernel

theorem step152739 : Forces 17 181 18 [1,3,8,0,14,0,6,15,10,0,9,13,16,17,5,2] [] Required := by
  refine collision 10 12 13 15 22 ?_
  decide +kernel

theorem step124372 : Forces 17 181 17 [1,3,8,0,14,0,6,15,10,0,9,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step152735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152736⟩, True.intro⟩, step152737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124373 : Forces 17 181 17 [1,3,8,0,14,0,6,15,10,0,9,13,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step98773 : Forces 17 181 16 [1,3,8,0,14,0,6,15,10,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124369⟩, True.intro⟩, step124370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124371⟩, True.intro⟩, True.intro⟩, step124372⟩, step124373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124374 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,15,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124375 : Forces 17 181 17 [1,3,8,16,14,0,6,0,10,15,9,13,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step124376 : Forces 17 181 17 [1,3,8,0,14,16,6,0,10,15,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124377 : Forces 17 181 17 [1,3,8,0,14,0,6,16,10,15,9,13,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step124378 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,15,9,13,16,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e690730839639ca32620e54931478e41872083902),(1,p 0x850734839839cb2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step152740 : Forces 17 181 18 [1,3,8,0,14,0,6,0,10,15,9,13,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152741 : Forces 17 181 18 [1,3,8,17,14,0,6,0,10,15,9,13,0,16,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step152742 : Forces 17 181 18 [1,3,8,0,14,17,6,0,10,15,9,13,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152743 : Forces 17 181 18 [1,3,8,0,14,0,6,17,10,15,9,13,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step171115 : Forces 17 181 19 [1,3,8,0,14,0,6,0,10,15,9,13,17,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171116 : Forces 17 181 19 [1,3,8,18,14,0,6,0,10,15,9,13,17,16,5,2] [] Required := by
  refine collision 2 5 12 16 40 ?_
  decide +kernel

theorem step171117 : Forces 17 181 19 [1,3,8,0,14,18,6,0,10,15,9,13,17,16,5,2] [] Required := by
  refine collision 4 7 12 15 38 ?_
  decide +kernel

theorem step171118 : Forces 17 181 19 [1,3,8,0,14,0,6,18,10,15,9,13,17,16,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step152744 : Forces 17 181 18 [1,3,8,0,14,0,6,0,10,15,9,13,17,16,5,2] [] Required := by
  refine splitGap ?_ step171115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171116⟩, True.intro⟩, step171117⟩, True.intro⟩, step171118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124379 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,15,9,13,0,16,5,2] [] Required := by
  refine splitGap ?_ step152740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152741⟩, True.intro⟩, step152742⟩, True.intro⟩, step152743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98774 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,15,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124375⟩, True.intro⟩, step124376⟩, True.intro⟩, step124377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124378⟩, step124379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124380 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,0,9,13,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59b3149325a0e54931478c41862083102),(4,p 0x42839a41cc20e59b31492e5a0e54831478c41862083102),(12,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(8,p 0x10a0e6992d492a4a0e44731458841842082102),(4,p 0x20e717294922420e3c63142108),(2,p 0x839c294a1084063182108)] ?_
  decide +kernel

theorem step124381 : Forces 17 181 17 [1,3,8,16,14,0,6,0,10,0,9,13,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 28 ?_
  decide +kernel

theorem step124382 : Forces 17 181 17 [1,3,8,0,14,16,6,0,10,0,9,13,15,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124383 : Forces 17 181 17 [1,3,8,0,14,0,6,16,10,0,9,13,15,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step124384 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,16,9,13,15,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e690730839639ca32620e54931478e41872083902),(1,p 0x850734839839cb2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step124385 : Forces 17 181 17 [1,3,8,0,14,0,6,0,10,0,9,13,15,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step98775 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,0,9,13,15,0,5,2] [] Required := by
  refine splitGap ?_ step124380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124381⟩, True.intro⟩, step124382⟩, True.intro⟩, step124383⟩, True.intro⟩, step124384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98776 : Forces 17 181 16 [1,3,8,0,14,0,6,0,10,0,9,13,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step78865 : Forces 17 181 15 [1,3,8,0,14,0,6,0,10,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98771⟩, True.intro⟩, step98772⟩, True.intro⟩, step98773⟩, True.intro⟩, step98774⟩, True.intro⟩, True.intro⟩, step98775⟩, step98776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78866 : Forces 17 181 15 [1,3,8,0,0,14,6,0,10,0,9,13,0,0,5,2] [] Required := by
  refine priced 10004 [(261,p 0x86141ac20d59d354932620e2d062678e41872083902),(174,p 0x86141ac20d59b3549325a0e29062678e41872083902),(522,p 0x86135ac1ad5992d49264a0e21061e58841842082102),(260,p 0x2135ad14a5112107162108),(174,p 0x84d6b452942108162108),(87,p 0x1d35ad14a508420294a)] ?_
  decide +kernel

theorem step98777 : Forces 17 181 16 [1,3,8,0,0,0,6,14,10,0,9,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b314918a40b51caa678c41862083102),(4,p 0x86141ac20d59b314916a40b51caa278c41862083102),(12,p 0x86141ac1cd59b314916a40a51c9a278c41852082902),(8,p 0x2184d6b0c96a48a52089e58841842082102),(4,p 0x426b5a5ca52479a2108),(2,p 0x109ad68a5286962108)] ?_
  decide +kernel

theorem step98778 : Forces 17 181 16 [1,3,8,15,0,0,6,14,10,0,9,13,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d60e6acd98a48b520528e4d11ca40c51852882942),(769,p 0x42d9ad61729491e314a)] ?_
  decide +kernel

theorem step124386 : Forces 17 181 17 [1,3,8,0,15,0,6,14,10,0,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step124387 : Forces 17 181 17 [1,3,8,16,15,0,6,14,10,0,9,13,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step124388 : Forces 17 181 17 [1,3,8,0,15,16,6,14,10,0,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124389 : Forces 17 181 17 [1,3,8,0,15,0,6,14,10,16,9,13,0,0,5,2] [] Required := by
  refine priced 10002 [(268,p 0x86141ac20d58e6a86b525c931478e41872083902),(297,p 0x430a0d60e6ac6b544c831468a41852082902),(328,p 0x2184e6b06b564c731458a41852082902),(417,p 0x109ad6873182108)] ?_
  decide +kernel

theorem step152745 : Forces 17 181 18 [1,3,8,0,15,0,6,14,10,0,9,13,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cd98a48c5205a8e54931478c41862083102),(4,p 0x2141cd20e61072cd98a48b5205a8e54831478c41862083102),(12,p 0x2141cd20e60e72cd98a48b520528e4c831478c41852082902),(8,p 0x42839a64b524529044731458841842082102),(4,p 0x41ce2e52923c63142108),(2,p 0x41ce14a5063182108)] ?_
  decide +kernel

theorem step152746 : Forces 17 181 18 [1,3,8,17,15,0,6,14,10,0,9,13,16,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step152747 : Forces 17 181 18 [1,3,8,0,15,17,6,14,10,0,9,13,16,0,5,2] [] Required := by
  refine collision 4 7 10 13 38 ?_
  decide +kernel

theorem step152748 : Forces 17 181 18 [1,3,8,0,15,0,6,14,10,17,9,13,16,0,5,2] [] Required := by
  refine priced 10000 [(161,p 0x2141cd20e61072c83945ca31488e41872083902),(807,p 0x85073483984c831468a41852082902),(322,p 0xe738318c)] ?_
  decide +kernel

theorem step152749 : Forces 17 181 18 [1,3,8,0,15,0,6,14,10,0,9,13,16,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step124390 : Forces 17 181 17 [1,3,8,0,15,0,6,14,10,0,9,13,16,0,5,2] [] Required := by
  refine splitGap ?_ step152745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152746⟩, True.intro⟩, step152747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124391 : Forces 17 181 17 [1,3,8,0,15,0,6,14,10,0,9,13,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step98779 : Forces 17 181 16 [1,3,8,0,15,0,6,14,10,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124387⟩, True.intro⟩, step124388⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124389⟩, True.intro⟩, True.intro⟩, step124390⟩, step124391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98780 : Forces 17 181 16 [1,3,8,0,0,15,6,14,10,0,9,13,0,0,5,2] [] Required := by
  refine priced 9999 [(444,p 0x430a0d6106acd9aa48c520628e2d462678e41872083902),(223,p 0x10c26b5835ab325a9229481e58841842082102),(222,p 0x86135ac1ad5972d491e58841842082102),(667,p 0x426b5a294a162108)] ?_
  decide +kernel

theorem step98781 : Forces 17 181 16 [1,3,8,0,0,0,6,14,10,15,9,13,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step98782 : Forces 17 181 16 [1,3,8,0,0,0,6,14,10,0,9,13,15,0,5,2] [] Required := by
  refine priced 9997 [(357,p 0x42839a41cc20e59b354918a40b51caa678e41862083102),(357,p 0x42839a41cc1ce599314916a40a51c9a268a41852082902),(179,p 0x850734c96a48a52089e58841842082102),(178,p 0x42839a5cb52489e58841842082102)] ?_
  decide +kernel

theorem step98783 : Forces 17 181 16 [1,3,8,0,0,0,6,14,10,0,9,13,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step78867 : Forces 17 181 15 [1,3,8,0,0,0,6,14,10,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98778⟩, step98779⟩, step98780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98781⟩, True.intro⟩, True.intro⟩, step98782⟩, step98783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98784 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,14,9,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464b41caa678c41862083102),(4,p 0x430a0d6106ac6b545cb41caa278c41862083102),(12,p 0x430a0d60e6ac6b545ca41c9a278c41852082902),(8,p 0x10c26b5854941c89e58841842082102),(4,p 0x426b5a44841c79a2108),(2,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step98785 : Forces 17 181 16 [1,3,8,15,0,0,6,0,10,14,9,13,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step124392 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,14,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124393 : Forces 17 181 17 [1,3,8,16,15,0,6,0,10,14,9,13,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step124394 : Forces 17 181 17 [1,3,8,0,15,16,6,0,10,14,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124395 : Forces 17 181 17 [1,3,8,0,15,0,6,16,10,14,9,13,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step124396 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,14,9,13,16,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e690730839639ca32620e54931478e41872083902),(1,p 0x850734839839cb2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step124397 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,14,9,13,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98786 : Forces 17 181 16 [1,3,8,0,15,0,6,0,10,14,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124393⟩, True.intro⟩, step124394⟩, True.intro⟩, step124395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124396⟩, step124397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98787 : Forces 17 181 16 [1,3,8,0,0,15,6,0,10,14,9,13,0,0,5,2] [] Required := by
  refine priced 10006 [(227,p 0x430a0d6106ac735435a932620e2d062678e41872083902),(228,p 0x430a0d6106ac735435a9325a0e29062678e41872083902),(454,p 0x10c26b5835ab2a4a0e21061e58841842082102),(455,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step98788 : Forces 17 181 16 [1,3,8,0,0,0,6,15,10,14,9,13,0,0,5,2] [] Required := by
  refine priced 10005 [(314,p 0x10c2835841ab1cd50d6a4aa678e41872083902),(26,p 0x86141ac20d58e6a8aa678e41872083902),(213,p 0x430a0d60d6ac9a258a41852082902),(89,p 0x4309cd60d6ac89e58a41852082902),(138,p 0x4309cd60d6ac89e58a41842082102),(88,p 0x4309ad60d6ac89e58a41842082102),(126,p 0x2184d6b089e58841842082102),(163,p 0x84d6b47962108),(101,p 0x2135ad1e294a)] ?_
  decide +kernel

theorem step98789 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,14,9,13,15,0,5,2] [] Required := by
  refine priced 10004 [(288,p 0x2141cd20e61072c7b9464b41caa678e41872083902),(97,p 0x10a0e690730839664b41caa678c41862083102),(192,p 0x10a0e69073073965ca41c99e68a41852082902),(481,p 0x42839a54941c89e58841842082102)] ?_
  decide +kernel

theorem step98790 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,14,9,13,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step78868 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,14,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98785⟩, step98786⟩, step98787⟩, True.intro⟩, step98788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98789⟩, step98790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78869 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,0,9,13,14,0,5,2] [] Required := by
  refine priced 68 [(1,p 0x850734839841cb366a9264b41caa678e41872083902),(1,p 0x850734839841cb366a9264b41caa678e41862083102),(2,p 0x850734839839cb3662925ca41c9a268a41852082902),(4,p 0x2141cd325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step98791 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,0,9,13,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41caa678c41862083102),(4,p 0x42835841ab3662925cb41caa278c41862083102),(12,p 0x42835839ab3662925ca41c9a278c41852082902),(8,p 0x2135ac325a9254941c89e58841842082102),(4,p 0x35ad2e529244841c79a2108),(2,p 0x35ad14a5084206962108)] ?_
  decide +kernel

theorem step98792 : Forces 17 181 16 [1,3,8,15,0,0,6,0,10,0,9,13,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4529421081a294a)] ?_
  decide +kernel

theorem step124398 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,0,9,13,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step124399 : Forces 17 181 17 [1,3,8,16,15,0,6,0,10,0,9,13,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step124400 : Forces 17 181 17 [1,3,8,0,15,16,6,0,10,0,9,13,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124401 : Forces 17 181 17 [1,3,8,0,15,0,6,16,10,0,9,13,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step124402 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,16,9,13,0,14,5,2] [] Required := by
  refine priced 8 [(1,p 0x426b5835ab264a0e3c731458841842082102),(1,p 0x35ad22420e1cc6122106),(1,p 0xd6b489083873182108)] ?_
  decide +kernel

theorem step124403 : Forces 17 181 17 [1,3,8,0,15,0,6,0,10,0,9,13,16,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step98793 : Forces 17 181 16 [1,3,8,0,15,0,6,0,10,0,9,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step124398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124399⟩, True.intro⟩, step124400⟩, True.intro⟩, step124401⟩, True.intro⟩, step124402⟩, True.intro⟩, True.intro⟩, step124403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98794 : Forces 17 181 16 [1,3,8,0,0,15,6,0,10,0,9,13,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step98795 : Forces 17 181 16 [1,3,8,0,0,0,6,15,10,0,9,13,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step98796 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,15,9,13,0,14,5,2] [] Required := by
  refine priced 8 [(1,p 0x84d6b06b564c941c79e58841842082102),(1,p 0x1ad69321071e5922106),(1,p 0x1ad6884207962108)] ?_
  decide +kernel

theorem step98797 : Forces 17 181 16 [1,3,8,0,0,0,6,0,10,0,9,13,15,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x3662925ca41c9a278c41852082902),(1,p 0x325a9254941c89e58841842082102)] ?_
  decide +kernel

theorem step78870 : Forces 17 181 15 [1,3,8,0,0,0,6,0,10,0,9,13,0,14,5,2] [] Required := by
  refine splitGap ?_ step98791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98792⟩, step98793⟩, step98794⟩, True.intro⟩, step98795⟩, True.intro⟩, step98796⟩, True.intro⟩, True.intro⟩, step98797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61935 : Forces 17 181 14 [1,3,8,0,0,0,6,0,10,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step78863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78864⟩, step78865⟩, step78866⟩, True.intro⟩, step78867⟩, True.intro⟩, step78868⟩, True.intro⟩, True.intro⟩, step78869⟩, step78870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61936 : Forces 17 181 14 [1,3,8,0,0,0,6,0,10,0,9,0,13,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0e6a1418b366a9264b41caa678e41862083102),(334,p 0x10a0e69b358b325a9254941c89e58a41842082102),(666,p 0x10a0e69b358b325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step61937 : Forces 17 181 14 [1,3,8,0,0,0,6,0,10,0,9,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

theorem step61938 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,10,9,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51964b41caa678c41862083102),(4,p 0x21861418b1ac5195cb41caa278c41862083102),(12,p 0x21861398b1ac5195ca41c9a278c41852082902),(8,p 0x2185b318b18c51754941c89e58841842082102),(4,p 0x10b6c98c59544841c79a2108),(2,p 0x10b663184c84206962108)] ?_
  decide +kernel

theorem step61939 : Forces 17 181 14 [1,3,8,13,0,0,6,0,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10c2d9ac58c628bae520e44f18a40a51852882942),(1667,p 0x42db2631655121071e314a)] ?_
  decide +kernel

theorem step78871 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,10,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step78872 : Forces 17 181 15 [1,3,8,14,13,0,6,0,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b146592d072a498a1cc40c61863083182),(4,p 0x86185062c6b146572d072a418a1cc40c61863083182),(12,p 0x21861398b1ac5195ca41c99062873103186),(8,p 0x8616cc62c63145d5250722398a),(4,p 0x42db2631655121071e318a),(2,p 0x10b663184c8420318c)] ?_
  decide +kernel

theorem step78873 : Forces 17 181 15 [1,3,8,0,13,14,6,0,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(344,p 0x86185062c83146d9310716830a41488e41872083902),(57,p 0x86184f62c6b14657290712830841478e41872083902),(459,p 0x430b66b16318a2ea92838841858a41842082102),(487,p 0x10b663184c84202108)] ?_
  decide +kernel

theorem step78874 : Forces 17 181 15 [1,3,8,0,13,0,6,14,0,10,9,0,0,0,5,2] [] Required := by
  refine priced 10007 [(323,p 0x86185062c83146cc4a0624e5c931488e41872083902),(645,p 0x8616cd62c63145ca4a04a4e44731458a41842082102),(645,p 0x7db318c1294863182108)] ?_
  decide +kernel

theorem step78875 : Forces 17 181 15 [1,3,8,0,13,0,6,0,14,10,9,0,0,0,5,2] [] Required := by
  refine priced 4998 [(78,p 0x86185062c8314358932620e5c931478e41872083902),(78,p 0x86185062c73143589325a0e54931478e41872083902),(391,p 0x430b66b16318a2a4a0e44731458a41842082102),(156,p 0x85b64c62c89083873182108)] ?_
  decide +kernel

theorem step78876 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,10,9,14,0,0,5,2] [] Required := by
  refine priced 9999 [(377,p 0x86141ac20d5906a8db2620e54931488e41872083902),(189,p 0x8613dac1ad58d6a8cae520e44831458a41852082902),(189,p 0x4309ad60d6acbaa4a0e44731458a41852082902),(566,p 0x2135ad2a89083873182108)] ?_
  decide +kernel

theorem step78877 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,10,9,0,14,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0x8507350a0c590628db2620e5c931488e41872083902),(488,p 0x850734d9ac58c628baa4a0e44731458a41842082102),(488,p 0x850734d9ac58c628ba64a0e44731458a41842082102),(487,p 0xe73863184c8420318c)] ?_
  decide +kernel

theorem step78878 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,10,9,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step61940 : Forces 17 181 14 [1,3,8,0,13,0,6,0,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78872⟩, True.intro⟩, step78873⟩, True.intro⟩, step78874⟩, step78875⟩, True.intro⟩, True.intro⟩, step78876⟩, step78877⟩, step78878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61941 : Forces 17 181 14 [1,3,8,0,0,13,6,0,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step61942 : Forces 17 181 14 [1,3,8,0,0,0,6,13,0,10,9,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step61943 : Forces 17 181 14 [1,3,8,0,0,0,6,0,13,10,9,0,0,0,5,2] [] Required := by
  refine priced 4998 [(78,p 0x10c30a0c5906286b1264c41cba678e41872083902),(78,p 0x10c30a0c58e6286b1264b41caa678e41872083902),(391,p 0x8616cd62c631454941c89e58a41842082102),(156,p 0x42db2631644841c7962108)] ?_
  decide +kernel

theorem step61944 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,10,9,13,0,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x10c2835841ab20d51b64c41caa688e41872083902),(41,p 0x10c2835839ab1ad5195cb41c9a268a41852082902),(40,p 0x10c2835835ab1ad5195cb41c9a268a41852082902),(41,p 0x10c2835835ab1ad5195ca41c9a268a41852082902),(202,p 0x10c2835835ab1ad5195ca41c8a268a41852082902),(365,p 0x426b5a55121071e5922106),(162,p 0x109ad69544841c7962108)] ?_
  decide +kernel

theorem step61945 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,10,9,0,13,0,5,2] [] Required := by
  refine priced 99 [(3,p 0x10a0e6a1418b20c51b64b41caa688e41872083902),(1,p 0x10a0e69b358b18c51754941c89e58a41852082902),(8,p 0x10a0e69b358b18c51754941c89e58841842082102)] ?_
  decide +kernel

theorem step61946 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,10,9,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c84206962108)] ?_
  decide +kernel

theorem step39443 : Forces 17 181 13 [1,3,8,0,0,0,6,0,0,10,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step61938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61939⟩, step61940⟩, step61941⟩, True.intro⟩, step61942⟩, step61943⟩, True.intro⟩, True.intro⟩, step61944⟩, step61945⟩, step61946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20232 : Forces 17 181 12 [1,3,8,0,0,0,6,0,0,10,9,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39443
  decide +kernel

theorem step8399 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,10,9,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20232
  decide +kernel

theorem step61947 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,0,9,10,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b083566d964b41caa678c41862083102),(4,p 0x218506b083566d95cb41caa278c41862083102),(12,p 0x218506b073566d95ca41c9a278c41852082902),(8,p 0x10c26b5865754941c89e58841842082102),(4,p 0x426b5a5d544841c79a2108),(2,p 0x109ad6954c84206962108)] ?_
  decide +kernel

theorem step61948 : Forces 17 181 14 [1,3,8,13,0,0,6,0,0,0,9,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835839ab36cae520e4d11ca40c51852882942),(769,p 0x42d9ad61755321071e314a)] ?_
  decide +kernel

theorem step61949 : Forces 17 181 14 [1,3,8,0,13,0,6,0,0,0,9,10,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0x10c2835841ab3adb2620e54931478e41872083902),(3,p 0x10c2835841ab36cb25a0e4c831478c41862083102),(1,p 0x10c2835839ab36cae520e4c831468a41852082902),(2,p 0x84d6b4ba689083873182108),(2,p 0x84d6b4aa689083863182108)] ?_
  decide +kernel

theorem step61950 : Forces 17 181 14 [1,3,8,0,0,13,6,0,0,0,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step61951 : Forces 17 181 14 [1,3,8,0,0,0,6,13,0,0,9,10,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step78879 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,0,9,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step78880 : Forces 17 181 15 [1,3,8,14,0,0,6,0,13,0,9,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac1cd59b31492e520e4d11ca40c51852882942),(769,p 0x216cd6b0b94a49321071e314a)] ?_
  decide +kernel

theorem step78881 : Forces 17 181 15 [1,3,8,0,14,0,6,0,13,0,9,10,0,0,5,2] [] Required := by
  refine priced 10000 [(399,p 0x86141ac20d59d354932620e54931478e41872083902),(211,p 0x86141ac20d59b31492e5a0e4c831478c41852082902),(24,p 0x86141ac1cd59b31492e520e4c831468a41852082902),(70,p 0x86139ac1ad59931492a4a0e44731458a41852082902),(47,p 0x109ad68b52889083873182108),(470,p 0x109ad68a52889083863182108)] ?_
  decide +kernel

theorem step78882 : Forces 17 181 15 [1,3,8,0,0,14,6,0,13,0,9,10,0,0,5,2] [] Required := by
  refine priced 10004 [(261,p 0x86141ac20d59d354932620e2d062678e41872083902),(174,p 0x86141ac20d59b3549325a0e29062678e41872083902),(522,p 0x86135ac1ad5992d49264a0e21061e58841842082102),(260,p 0x2135ad14a5112107162108),(174,p 0x84d6b452942108162108),(87,p 0x1d35ad14a508420294a)] ?_
  decide +kernel

theorem step78883 : Forces 17 181 15 [1,3,8,0,0,0,6,14,13,0,9,10,0,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0x86141ac20d59d354918a40c51caa688e41872083902),(334,p 0x86141ac1cd59b314916a40a51c9a268a41852082902),(333,p 0x10b66b582d4a1e5922106),(667,p 0xf9ad68a5286962108)] ?_
  decide +kernel

theorem step78884 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,14,9,10,0,0,5,2] [] Required := by
  refine priced 10003 [(128,p 0x86141ac20d5906a86b5264c41caa678e41872083902),(257,p 0x86141ac20d58e6a86b5264c41caa678e41872083902),(256,p 0x430a0d60d6ac6b545ca41c99e68a41852082902),(128,p 0x2184e6b06b5654a41c89e58a41852082902),(513,p 0x426b5a44841c7962108)] ?_
  decide +kernel

theorem step78885 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,0,9,10,14,0,5,2] [] Required := by
  refine priced 68 [(1,p 0x850734839841cb366a9264b41caa678e41872083902),(1,p 0x850734839841cb366a9264b41caa678e41862083102),(2,p 0x850734839839cb3662925ca41c9a268a41852082902),(4,p 0x2141cd325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step78886 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,0,9,10,0,14,5,2] [] Required := by
  refine collision 10 12 13 15 19 ?_
  decide +kernel

theorem step61952 : Forces 17 181 14 [1,3,8,0,0,0,6,0,13,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step78879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78880⟩, step78881⟩, step78882⟩, True.intro⟩, step78883⟩, True.intro⟩, step78884⟩, True.intro⟩, True.intro⟩, step78885⟩, step78886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61953 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,13,9,10,0,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x10c2835841ab20d51b64c41caa688e41872083902),(41,p 0x10c2835839ab1ad5195cb41c9a268a41852082902),(40,p 0x10c2835835ab1ad5195cb41c9a268a41852082902),(41,p 0x10c2835835ab1ad5195ca41c9a268a41852082902),(202,p 0x10c2835835ab1ad5195ca41c8a268a41852082902),(365,p 0x426b5a55121071e5922106),(162,p 0x109ad69544841c7962108)] ?_
  decide +kernel

theorem step61954 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,0,9,10,13,0,5,2] [] Required := by
  refine priced 10005 [(75,p 0x10a0e690730839685b64c41caa688e41872083902),(74,p 0x10a0e690730839675b64c41caa688e41872083902),(75,p 0x10a0e690730839675b64c41caa678e41872083902),(448,p 0x10a0e69073083966d95cb41c9a278c41852082902),(224,p 0x42839a6574c941c89e58841842082102),(223,p 0x739c55344841c7962108)] ?_
  decide +kernel

theorem step61955 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,0,9,10,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6954c84206962108)] ?_
  decide +kernel

theorem step39444 : Forces 17 181 13 [1,3,8,0,0,0,6,0,0,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step61947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61948⟩, step61949⟩, step61950⟩, True.intro⟩, step61951⟩, step61952⟩, step61953⟩, True.intro⟩, True.intro⟩, step61954⟩, step61955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20233 : Forces 17 181 12 [1,3,8,0,0,0,6,0,0,0,9,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39444
  decide +kernel

theorem step8400 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,0,9,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20233
  decide +kernel

theorem step8401 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,0,9,0,10,0,5,2] [] Required := by
  refine priced 125 [(3,p 0x2141cd42831675b64b41caa688e41872083902),(2,p 0x2141cd4273166d95cb41c9a268a41852082902),(1,p 0x2141cd366b1665754941c89e58a41842082102),(2,p 0x2141cd366b1665754941c89e58841842082102),(8,p 0x2141cd366b166574c941c89e58841842082102),(8,p 0x294a)] ?_
  decide +kernel

theorem step8402 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,0,9,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6154c84206962108)] ?_
  decide +kernel

theorem step8403 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,0,0,9,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d6216d964b41caa678c41862083102),(4,p 0x430a0d6216d95cb41caa278c41862083102),(12,p 0x430a0d61d6d95ca41c9a278c41852082902),(8,p 0x4309ad61965754941c89e58841842082102),(4,p 0x109ad6995d544841c79a2108),(2,p 0x426b5a5d54c84206962108)] ?_
  decide +kernel

theorem step8404 : Forces 17 181 11 [1,3,8,10,0,0,6,0,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x218506b0eb6cae520e4d11ca40c51852882942),(769,p 0x10b66b5865755321071e314a)] ?_
  decide +kernel

end Pure17L181
