import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4570 : Forces 15 137 11 [1,3,0,6,0,9,0,0,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7595d524e622394834518828c2),(2,p 0x1d5d755320e61e314824418820c2),(2,p 0x5d5553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4571 : Forces 15 137 11 [1,3,10,6,0,9,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step4572 : Forces 15 137 11 [1,3,0,6,10,9,0,0,0,0,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0xebacaea92730939441c834618830c2),(2,p 0xebacaea92730839439c834518828c2),(1,p 0xebabaaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step4573 : Forces 15 137 11 [1,3,0,6,0,9,10,0,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(270,p 0xebacaa520e250622394834518828c2),(271,p 0xebabaa520e25062239482c518828c2),(810,p 0xeb2aaa4a0e21061e314824418820c2),(271,p 0x154c8420294a),(540,p 0x2a4a52)] ?_
  decide +kernel

theorem step10043 : Forces 15 137 12 [1,3,0,6,0,9,0,10,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10044 : Forces 15 137 12 [1,3,11,6,0,9,0,10,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10045 : Forces 15 137 12 [1,3,0,6,11,9,0,10,0,0,0,8,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d64b4a0a92730939441c834618830c2),(2,p 0x75d64b4a0a92730839439c834518828c2),(1,p 0x75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10046 : Forces 15 137 12 [1,3,0,6,0,9,11,10,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x3acaa525025271e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step19186 : Forces 15 137 13 [1,3,0,6,0,9,0,10,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step19187 : Forces 15 137 13 [1,3,12,6,0,9,0,10,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19188 : Forces 15 137 13 [1,3,0,6,12,9,0,10,11,0,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19189 : Forces 15 137 13 [1,3,0,6,0,9,12,10,11,0,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step35842 : Forces 15 137 15 [1,3,0,6,0,9,0,10,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35843 : Forces 15 137 15 [1,3,14,6,0,9,0,10,11,12,0,8,5,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step35844 : Forces 15 137 15 [1,3,0,6,14,9,0,10,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step35845 : Forces 15 137 15 [1,3,0,6,0,9,14,10,11,12,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step35846 : Forces 15 137 15 [1,3,0,6,0,9,0,10,11,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step29727 : Forces 15 137 14 [1,3,0,6,0,9,0,10,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step35842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35843⟩, True.intro⟩, step35844⟩, True.intro⟩, step35845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19190 : Forces 15 137 13 [1,3,0,6,0,9,0,10,11,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29727
  decide +kernel

theorem step19191 : Forces 15 137 13 [1,3,0,6,0,9,0,10,11,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step10047 : Forces 15 137 12 [1,3,0,6,0,9,0,10,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step19186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19187⟩, True.intro⟩, step19188⟩, True.intro⟩, step19189⟩, True.intro⟩, True.intro⟩, step19190⟩, step19191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19192 : Forces 15 137 13 [1,3,0,6,0,9,0,10,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step19193 : Forces 15 137 13 [1,3,12,6,0,9,0,10,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19194 : Forces 15 137 13 [1,3,0,6,12,9,0,10,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step19195 : Forces 15 137 13 [1,3,0,6,0,9,12,10,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(208,p 0x3a72d474b4a0524e292622414834618830c2),(209,p 0x3a72d464b4a0524e292622414834618830c2),(833,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step35847 : Forces 15 137 15 [1,3,0,6,0,9,0,10,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35848 : Forces 15 137 15 [1,3,14,6,0,9,0,10,12,11,0,8,5,2] [] Required := by
  refine collision 1 4 8 10 23 ?_
  decide +kernel

theorem step35849 : Forces 15 137 15 [1,3,0,6,14,9,0,10,12,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step35850 : Forces 15 137 15 [1,3,0,6,0,9,14,10,12,11,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step35851 : Forces 15 137 15 [1,3,0,6,0,9,0,10,12,11,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step29728 : Forces 15 137 14 [1,3,0,6,0,9,0,10,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step35847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35848⟩, True.intro⟩, step35849⟩, True.intro⟩, step35850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19196 : Forces 15 137 13 [1,3,0,6,0,9,0,10,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29728
  decide +kernel

theorem step19197 : Forces 15 137 13 [1,3,0,6,0,9,0,10,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10048 : Forces 15 137 12 [1,3,0,6,0,9,0,10,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step19192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19193⟩, True.intro⟩, step19194⟩, True.intro⟩, step19195⟩, True.intro⟩, step19196⟩, True.intro⟩, step19197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10049 : Forces 15 137 12 [1,3,0,6,0,9,0,10,0,0,11,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step4574 : Forces 15 137 11 [1,3,0,6,0,9,0,10,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step10043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10044⟩, True.intro⟩, step10045⟩, True.intro⟩, step10046⟩, True.intro⟩, step10047⟩, step10048⟩, step10049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10050 : Forces 15 137 12 [1,3,0,6,0,9,0,0,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step10051 : Forces 15 137 12 [1,3,11,6,0,9,0,0,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10052 : Forces 15 137 12 [1,3,0,6,11,9,0,0,10,0,0,8,5,2] [] Required := by
  refine priced 10006 [(313,p 0x75d31492ea92730939441c834618830c2),(312,p 0x75d31492ea92730839439c834518828c2),(313,p 0x75d31492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step19198 : Forces 15 137 13 [1,3,0,6,0,9,11,0,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step19199 : Forces 15 137 13 [1,3,12,6,0,9,11,0,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19200 : Forces 15 137 13 [1,3,0,6,12,9,11,0,10,0,0,8,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step19201 : Forces 15 137 13 [1,3,0,6,0,9,11,12,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a),(1667,p 0x5294)] ?_
  decide +kernel

theorem step35852 : Forces 15 137 15 [1,3,0,6,0,9,11,0,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35853 : Forces 15 137 15 [1,3,14,6,0,9,11,0,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step35854 : Forces 15 137 15 [1,3,0,6,14,9,11,0,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step40562 : Forces 15 137 17 [1,3,0,6,0,9,11,14,10,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40563 : Forces 15 137 17 [1,3,16,6,0,9,11,14,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step40564 : Forces 15 137 17 [1,3,0,6,16,9,11,14,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step40565 : Forces 15 137 17 [1,3,0,6,0,9,11,14,10,12,16,8,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step38751 : Forces 15 137 16 [1,3,0,6,0,9,11,14,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step40562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40563⟩, True.intro⟩, step40564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35855 : Forces 15 137 15 [1,3,0,6,0,9,11,14,10,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step38751
  decide +kernel

theorem step35856 : Forces 15 137 15 [1,3,0,6,0,9,11,0,10,12,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step29729 : Forces 15 137 14 [1,3,0,6,0,9,11,0,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step35852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35853⟩, True.intro⟩, step35854⟩, True.intro⟩, True.intro⟩, step35855⟩, True.intro⟩, True.intro⟩, step35856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19202 : Forces 15 137 13 [1,3,0,6,0,9,11,0,10,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29729
  decide +kernel

theorem step19203 : Forces 15 137 13 [1,3,0,6,0,9,11,0,10,0,12,8,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step10053 : Forces 15 137 12 [1,3,0,6,0,9,11,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step19198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19199⟩, True.intro⟩, step19200⟩, True.intro⟩, True.intro⟩, step19201⟩, True.intro⟩, step19202⟩, step19203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19204 : Forces 15 137 13 [1,3,0,6,0,9,0,11,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step19205 : Forces 15 137 13 [1,3,12,6,0,9,0,11,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19206 : Forces 15 137 13 [1,3,0,6,12,9,0,11,10,0,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step19207 : Forces 15 137 13 [1,3,0,6,0,9,12,11,10,0,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step35857 : Forces 15 137 15 [1,3,0,6,0,9,0,11,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35858 : Forces 15 137 15 [1,3,14,6,0,9,0,11,10,12,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step35859 : Forces 15 137 15 [1,3,0,6,14,9,0,11,10,12,0,8,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d396a1cb48b5a0a94730839441c834618830c2),(277,p 0xe9cb50c5a4a92730839439c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step40566 : Forces 15 137 17 [1,3,0,6,0,9,14,11,10,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40567 : Forces 15 137 17 [1,3,16,6,0,9,14,11,10,12,0,8,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step40568 : Forces 15 137 17 [1,3,0,6,16,9,14,11,10,12,0,8,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step40569 : Forces 15 137 17 [1,3,0,6,0,9,14,11,10,12,16,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step38752 : Forces 15 137 16 [1,3,0,6,0,9,14,11,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step40566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40567⟩, True.intro⟩, step40568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35860 : Forces 15 137 15 [1,3,0,6,0,9,14,11,10,12,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step38752
  decide +kernel

theorem step35861 : Forces 15 137 15 [1,3,0,6,0,9,0,11,10,12,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step29730 : Forces 15 137 14 [1,3,0,6,0,9,0,11,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step35857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35858⟩, True.intro⟩, step35859⟩, True.intro⟩, step35860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19208 : Forces 15 137 13 [1,3,0,6,0,9,0,11,10,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29730
  decide +kernel

theorem step19209 : Forces 15 137 13 [1,3,0,6,0,9,0,11,10,0,12,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step10054 : Forces 15 137 12 [1,3,0,6,0,9,0,11,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step19204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19205⟩, True.intro⟩, step19206⟩, True.intro⟩, step19207⟩, True.intro⟩, True.intro⟩, step19208⟩, step19209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19210 : Forces 15 137 13 [1,3,0,6,0,9,0,0,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step19211 : Forces 15 137 13 [1,3,12,6,0,9,0,0,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19212 : Forces 15 137 13 [1,3,0,6,12,9,0,0,10,11,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step19213 : Forces 15 137 13 [1,3,0,6,0,9,12,0,10,11,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step35862 : Forces 15 137 15 [1,3,0,6,0,9,0,12,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35863 : Forces 15 137 15 [1,3,14,6,0,9,0,12,10,11,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step35864 : Forces 15 137 15 [1,3,0,6,14,9,0,12,10,11,0,8,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d396a1cb48b5a0a94730839441c834618830c2),(277,p 0xe9cb50c5a4a92730839439c834618830c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step40570 : Forces 15 137 17 [1,3,0,6,0,9,14,12,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40571 : Forces 15 137 17 [1,3,16,6,0,9,14,12,10,11,0,8,5,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step40572 : Forces 15 137 17 [1,3,0,6,16,9,14,12,10,11,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step40573 : Forces 15 137 17 [1,3,0,6,0,9,14,12,10,11,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step38753 : Forces 15 137 16 [1,3,0,6,0,9,14,12,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step40570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40571⟩, True.intro⟩, step40572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35865 : Forces 15 137 15 [1,3,0,6,0,9,14,12,10,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step38753
  decide +kernel

theorem step35866 : Forces 15 137 15 [1,3,0,6,0,9,0,12,10,11,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step29731 : Forces 15 137 14 [1,3,0,6,0,9,0,12,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step35862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35863⟩, True.intro⟩, step35864⟩, True.intro⟩, step35865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19214 : Forces 15 137 13 [1,3,0,6,0,9,0,12,10,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29731
  decide +kernel

theorem step19215 : Forces 15 137 13 [1,3,0,6,0,9,0,0,10,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10055 : Forces 15 137 12 [1,3,0,6,0,9,0,0,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step19210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19211⟩, True.intro⟩, step19212⟩, True.intro⟩, step19213⟩, step19214⟩, True.intro⟩, True.intro⟩, step19215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10056 : Forces 15 137 12 [1,3,0,6,0,9,0,0,10,0,11,8,5,2] [] Required := by
  refine priced 9997 [(222,p 0x3a72925d524e626394834618830c2),(222,p 0x3a72925d324e62239482c518828c2),(889,p 0x2e5a9255320e61e314824418820c2),(223,p 0x44739c294a)] ?_
  decide +kernel

theorem step4575 : Forces 15 137 11 [1,3,0,6,0,9,0,0,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step10050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10051⟩, True.intro⟩, step10052⟩, True.intro⟩, step10053⟩, step10054⟩, True.intro⟩, step10055⟩, step10056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10057 : Forces 15 137 12 [1,3,0,6,0,9,0,0,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step10058 : Forces 15 137 12 [1,3,11,6,0,9,0,0,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step10059 : Forces 15 137 12 [1,3,0,6,11,9,0,0,0,10,0,8,5,2] [] Required := by
  refine priced 10006 [(149,p 0x74e5a8daea94730939441c83c618830c2),(150,p 0x74e5a8daea94730939441c834618830c2),(149,p 0x74e5a8caea92730839439c834618830c2),(298,p 0x74e5a8caea92730839439c834518828c2),(150,p 0x74e5a8caaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step10060 : Forces 15 137 12 [1,3,0,6,0,9,11,0,0,10,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e5a8baa520e25061e39482c518828c2),(1,p 0x264210)] ?_
  decide +kernel

theorem step19216 : Forces 15 137 13 [1,3,0,6,0,9,0,11,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step19217 : Forces 15 137 13 [1,3,12,6,0,9,0,11,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19218 : Forces 15 137 13 [1,3,0,6,12,9,0,11,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step19219 : Forces 15 137 13 [1,3,0,6,0,9,12,11,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3a72d45ca4a0524e25262239482c518828c2),(666,p 0x1d316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step35867 : Forces 15 137 15 [1,3,0,6,0,9,0,11,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35868 : Forces 15 137 15 [1,3,14,6,0,9,0,11,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step35869 : Forces 15 137 15 [1,3,0,6,14,9,0,11,12,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step35870 : Forces 15 137 15 [1,3,0,6,0,9,14,11,12,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step35871 : Forces 15 137 15 [1,3,0,6,0,9,0,11,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step29732 : Forces 15 137 14 [1,3,0,6,0,9,0,11,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step35867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35868⟩, True.intro⟩, step35869⟩, True.intro⟩, step35870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19220 : Forces 15 137 13 [1,3,0,6,0,9,0,11,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29732
  decide +kernel

theorem step19221 : Forces 15 137 13 [1,3,0,6,0,9,0,11,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step10061 : Forces 15 137 12 [1,3,0,6,0,9,0,11,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step19216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19217⟩, True.intro⟩, step19218⟩, True.intro⟩, step19219⟩, True.intro⟩, step19220⟩, True.intro⟩, step19221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19222 : Forces 15 137 13 [1,3,0,6,0,9,0,0,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step19223 : Forces 15 137 13 [1,3,12,6,0,9,0,0,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step19224 : Forces 15 137 13 [1,3,0,6,12,9,0,0,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step19225 : Forces 15 137 13 [1,3,0,6,0,9,12,0,11,10,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step35872 : Forces 15 137 15 [1,3,0,6,0,9,0,12,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step35873 : Forces 15 137 15 [1,3,14,6,0,9,0,12,11,10,0,8,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step35874 : Forces 15 137 15 [1,3,0,6,14,9,0,12,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step35875 : Forces 15 137 15 [1,3,0,6,0,9,14,12,11,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step35876 : Forces 15 137 15 [1,3,0,6,0,9,0,12,11,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step29733 : Forces 15 137 14 [1,3,0,6,0,9,0,12,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step35872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35873⟩, True.intro⟩, step35874⟩, True.intro⟩, step35875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19226 : Forces 15 137 13 [1,3,0,6,0,9,0,12,11,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step29733
  decide +kernel

theorem step19227 : Forces 15 137 13 [1,3,0,6,0,9,0,0,11,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step10062 : Forces 15 137 12 [1,3,0,6,0,9,0,0,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step19222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19223⟩, True.intro⟩, step19224⟩, True.intro⟩, step19225⟩, step19226⟩, True.intro⟩, True.intro⟩, step19227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10063 : Forces 15 137 12 [1,3,0,6,0,9,0,0,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4576 : Forces 15 137 11 [1,3,0,6,0,9,0,0,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step10057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10058⟩, True.intro⟩, step10059⟩, True.intro⟩, step10060⟩, step10061⟩, step10062⟩, True.intro⟩, step10063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4577 : Forces 15 137 11 [1,3,0,6,0,9,0,0,0,0,10,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x7595d524e622394834518828c2),(1,p 0x5d755320e61e314824418820c2)] ?_
  decide +kernel

theorem step2232 : Forces 15 137 10 [1,3,0,6,0,9,0,0,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step4570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4571⟩, True.intro⟩, step4572⟩, True.intro⟩, step4573⟩, step4574⟩, step4575⟩, step4576⟩, step4577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2233 : Forces 15 137 10 [1,3,0,6,0,0,9,0,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(417,p 0x1d75954a41c9a239482c518828c2),(416,p 0x1d75754a41c99e39482c518828c2),(417,p 0x1d5d554941c89e314824418820c2),(417,p 0x154c8420318c)] ?_
  decide +kernel

end Pure15L137
