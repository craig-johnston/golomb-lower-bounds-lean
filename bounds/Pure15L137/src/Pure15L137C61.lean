import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4418 : Forces 15 137 11 [1,3,0,6,0,8,0,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4419 : Forces 15 137 11 [1,3,10,6,0,8,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8caea9273111ca40c51852882942),(2,p 0x3ae96b51755320e61e3148),(2,p 0x3a5ad6553447398314a)] ?_
  decide +kernel

theorem step4420 : Forces 15 137 11 [1,3,0,6,10,8,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8caea92730839439c834518828c2),(434,p 0x1d2d6b2a9a239cc1c318818c2)] ?_
  decide +kernel

theorem step9630 : Forces 15 137 12 [1,3,0,6,0,8,10,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9631 : Forces 15 137 12 [1,3,11,6,0,8,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad455321071a2948)] ?_
  decide +kernel

theorem step9632 : Forces 15 137 12 [1,3,0,6,11,8,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0xeba72d47572907148309414420834618830c2),(164,p 0x75d396a32b948389418420a34518828c2),(164,p 0x3ae9cb5195ca41c4a0c34518828c2),(164,p 0x3ae9cb51754a41c4a0c2c518828c2),(109,p 0x3ae98b51754a41c4a0c2c518828c2),(55,p 0x3ae98b51754a41c4a0c24418820c2),(328,p 0x3ae96b51554941c420c24418820c2),(163,p 0x318c264210)] ?_
  decide +kernel

theorem step18508 : Forces 15 137 13 [1,3,0,6,0,8,10,11,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step18509 : Forces 15 137 13 [1,3,12,6,0,8,10,11,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step18510 : Forces 15 137 13 [1,3,0,6,12,8,10,11,0,9,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step18511 : Forces 15 137 13 [1,3,0,6,0,8,10,11,12,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step18512 : Forces 15 137 13 [1,3,0,6,0,8,10,11,0,9,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step29017 : Forces 15 137 14 [1,3,0,6,0,8,10,11,0,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29018 : Forces 15 137 14 [1,3,13,6,0,8,10,11,0,9,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29019 : Forces 15 137 14 [1,3,0,6,13,8,10,11,0,9,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35621 : Forces 15 137 15 [1,3,0,6,0,8,10,11,13,9,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35622 : Forces 15 137 15 [1,3,14,6,0,8,10,11,13,9,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35623 : Forces 15 137 15 [1,3,0,6,14,8,10,11,13,9,0,12,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step35624 : Forces 15 137 15 [1,3,0,6,0,8,10,11,13,9,14,12,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step29020 : Forces 15 137 14 [1,3,0,6,0,8,10,11,13,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step35621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35622⟩, True.intro⟩, step35623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29021 : Forces 15 137 14 [1,3,0,6,0,8,10,11,0,9,13,12,5,2] [] Required := by
  refine priced 9999 [(661,p 0x64b4a0524e252622394834518828c2),(23,p 0x5ca4a0524e25261e39482c418820c2),(392,p 0x2e525025271e314824418820c2),(23,p 0x2a525025271e314824418820c2),(44,p 0x2a525025271a314824418820c2),(57,p 0x1529281a314824418820c2),(22,p 0x15252816294824418820c2),(22,p 0x152528162948),(68,p 0x5252)] ?_
  decide +kernel

theorem step18513 : Forces 15 137 13 [1,3,0,6,0,8,10,11,0,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step29017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29018⟩, True.intro⟩, step29019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29020⟩, True.intro⟩, step29021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9633 : Forces 15 137 12 [1,3,0,6,0,8,10,11,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18509⟩, True.intro⟩, step18510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18511⟩, True.intro⟩, step18512⟩, step18513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18514 : Forces 15 137 13 [1,3,0,6,0,8,10,0,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18515 : Forces 15 137 13 [1,3,12,6,0,8,10,0,11,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step18516 : Forces 15 137 13 [1,3,0,6,12,8,10,0,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step29022 : Forces 15 137 14 [1,3,0,6,0,8,10,12,11,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step29023 : Forces 15 137 14 [1,3,13,6,0,8,10,12,11,9,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step29024 : Forces 15 137 14 [1,3,0,6,13,8,10,12,11,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad034518828c2),(2,p 0x1d74b5a85ad224418820c2),(2,p 0x3a5ad61c318818c2)] ?_
  decide +kernel

theorem step29025 : Forces 15 137 14 [1,3,0,6,0,8,10,12,11,9,13,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step29026 : Forces 15 137 14 [1,3,0,6,0,8,10,12,11,9,0,13,5,2] [] Required := by
  refine collision 8 10 11 14 20 ?_
  decide +kernel

theorem step18517 : Forces 15 137 13 [1,3,0,6,0,8,10,12,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29023⟩, True.intro⟩, step29024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29025⟩, step29026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18518 : Forces 15 137 13 [1,3,0,6,0,8,10,0,11,9,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step29027 : Forces 15 137 14 [1,3,0,6,0,8,10,0,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29028 : Forces 15 137 14 [1,3,13,6,0,8,10,0,11,9,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29029 : Forces 15 137 14 [1,3,0,6,13,8,10,0,11,9,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35625 : Forces 15 137 15 [1,3,0,6,0,8,10,13,11,9,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35626 : Forces 15 137 15 [1,3,14,6,0,8,10,13,11,9,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35627 : Forces 15 137 15 [1,3,0,6,14,8,10,13,11,9,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35628 : Forces 15 137 15 [1,3,0,6,0,8,10,13,11,9,14,12,5,2] [] Required := by
  refine collision 7 10 10 14 33 ?_
  decide +kernel

theorem step29030 : Forces 15 137 14 [1,3,0,6,0,8,10,13,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step35625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35626⟩, True.intro⟩, step35627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29031 : Forces 15 137 14 [1,3,0,6,0,8,10,0,11,9,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18519 : Forces 15 137 13 [1,3,0,6,0,8,10,0,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step29027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29028⟩, True.intro⟩, step29029⟩, True.intro⟩, True.intro⟩, step29030⟩, True.intro⟩, True.intro⟩, step29031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9634 : Forces 15 137 12 [1,3,0,6,0,8,10,0,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18515⟩, True.intro⟩, step18516⟩, True.intro⟩, True.intro⟩, step18517⟩, True.intro⟩, True.intro⟩, step18518⟩, step18519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9635 : Forces 15 137 12 [1,3,0,6,0,8,10,0,0,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628cae520e250622394834518828c2),(1,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9636 : Forces 15 137 12 [1,3,0,6,0,8,10,0,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step4421 : Forces 15 137 11 [1,3,0,6,0,8,10,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9631⟩, True.intro⟩, step9632⟩, True.intro⟩, True.intro⟩, step9633⟩, step9634⟩, True.intro⟩, step9635⟩, step9636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9637 : Forces 15 137 12 [1,3,0,6,0,8,0,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9638 : Forces 15 137 12 [1,3,11,6,0,8,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(811,p 0xeba72d464b4a0a9273111ca40c51852882942),(270,p 0x7592d6a2a5250448398314a),(270,p 0x1d2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step9639 : Forces 15 137 12 [1,3,0,6,11,8,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0xeba72d464b4a0a92730839441c834618830c2),(476,p 0xeba72d464b4a0a92730839439c834518828c2),(238,p 0xeba72d45ca4a0a92730839439c834518828c2),(715,p 0xc6304a52)] ?_
  decide +kernel

theorem step18520 : Forces 15 137 13 [1,3,0,6,0,8,11,10,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0524e252622394834518828c2),(2,p 0x75d2d6a2e525025271e314824418820c2),(2,p 0x3a5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step18521 : Forces 15 137 13 [1,3,12,6,0,8,11,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step18522 : Forces 15 137 13 [1,3,0,6,12,8,11,10,0,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96940a49c4a4c34518828c2),(2,p 0xeba5ad45ca4a04a4e24418820c2),(2,p 0x1d2d6b2a4a501c318818c2)] ?_
  decide +kernel

theorem step18523 : Forces 15 137 13 [1,3,0,6,0,8,11,10,12,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step18524 : Forces 15 137 13 [1,3,0,6,0,8,11,10,0,9,12,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step18525 : Forces 15 137 13 [1,3,0,6,0,8,11,10,0,9,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step9640 : Forces 15 137 12 [1,3,0,6,0,8,11,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18521⟩, True.intro⟩, step18522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18523⟩, True.intro⟩, step18524⟩, step18525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18526 : Forces 15 137 13 [1,3,0,6,0,8,0,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18527 : Forces 15 137 13 [1,3,12,6,0,8,0,10,11,9,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step18528 : Forces 15 137 13 [1,3,0,6,12,8,0,10,11,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step18529 : Forces 15 137 13 [1,3,0,6,0,8,12,10,11,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step18530 : Forces 15 137 13 [1,3,0,6,0,8,0,10,11,9,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step29032 : Forces 15 137 14 [1,3,0,6,0,8,0,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29033 : Forces 15 137 14 [1,3,13,6,0,8,0,10,11,9,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29034 : Forces 15 137 14 [1,3,0,6,13,8,0,10,11,9,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step29035 : Forces 15 137 14 [1,3,0,6,0,8,13,10,11,9,0,12,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29036 : Forces 15 137 14 [1,3,0,6,0,8,0,10,11,9,13,12,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step18531 : Forces 15 137 13 [1,3,0,6,0,8,0,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step29032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29033⟩, True.intro⟩, step29034⟩, True.intro⟩, step29035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9641 : Forces 15 137 12 [1,3,0,6,0,8,0,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18527⟩, True.intro⟩, step18528⟩, True.intro⟩, step18529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18530⟩, step18531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9642 : Forces 15 137 12 [1,3,0,6,0,8,0,10,0,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e628c96941524e622394834518828c2),(1,p 0x74e62cb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step18532 : Forces 15 137 13 [1,3,0,6,0,8,0,10,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18533 : Forces 15 137 13 [1,3,12,6,0,8,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18534 : Forces 15 137 13 [1,3,0,6,12,8,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29037 : Forces 15 137 14 [1,3,0,6,0,8,12,10,0,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29038 : Forces 15 137 14 [1,3,13,6,0,8,12,10,0,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29039 : Forces 15 137 14 [1,3,0,6,13,8,12,10,0,9,0,11,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step29040 : Forces 15 137 14 [1,3,0,6,0,8,12,10,13,9,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step29041 : Forces 15 137 14 [1,3,0,6,0,8,12,10,0,9,13,11,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step18535 : Forces 15 137 13 [1,3,0,6,0,8,12,10,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29038⟩, True.intro⟩, step29039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29040⟩, True.intro⟩, step29041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29042 : Forces 15 137 14 [1,3,0,6,0,8,0,10,12,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29043 : Forces 15 137 14 [1,3,13,6,0,8,0,10,12,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29044 : Forces 15 137 14 [1,3,0,6,13,8,0,10,12,9,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step29045 : Forces 15 137 14 [1,3,0,6,0,8,13,10,12,9,0,11,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29046 : Forces 15 137 14 [1,3,0,6,0,8,0,10,12,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step18536 : Forces 15 137 13 [1,3,0,6,0,8,0,10,12,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29043⟩, True.intro⟩, step29044⟩, True.intro⟩, step29045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18537 : Forces 15 137 13 [1,3,0,6,0,8,0,10,0,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9643 : Forces 15 137 12 [1,3,0,6,0,8,0,10,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step18532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18533⟩, True.intro⟩, step18534⟩, True.intro⟩, step18535⟩, True.intro⟩, step18536⟩, True.intro⟩, step18537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4422 : Forces 15 137 11 [1,3,0,6,0,8,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9638⟩, True.intro⟩, step9639⟩, True.intro⟩, step9640⟩, True.intro⟩, step9641⟩, True.intro⟩, step9642⟩, step9643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9644 : Forces 15 137 12 [1,3,0,6,0,8,0,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step9645 : Forces 15 137 12 [1,3,11,6,0,8,0,0,10,9,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad44d11ce61a2948)] ?_
  decide +kernel

theorem step9646 : Forces 15 137 12 [1,3,0,6,11,8,0,0,10,9,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step9647 : Forces 15 137 12 [1,3,0,6,0,8,11,0,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step18538 : Forces 15 137 13 [1,3,0,6,0,8,0,11,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18539 : Forces 15 137 13 [1,3,12,6,0,8,0,11,10,9,0,0,5,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step18540 : Forces 15 137 13 [1,3,0,6,12,8,0,11,10,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x75d396a18b48b5a0a94730939441c834618830c2),(2,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step29047 : Forces 15 137 14 [1,3,0,6,0,8,12,11,10,9,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step29048 : Forces 15 137 14 [1,3,13,6,0,8,12,11,10,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step29049 : Forces 15 137 14 [1,3,0,6,13,8,12,11,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step29050 : Forces 15 137 14 [1,3,0,6,0,8,12,11,10,9,13,0,5,2] [] Required := by
  refine priced 9998 [(107,p 0xe9cc58e628731231882641483c618830c2),(214,p 0x74e62c731439892239483c618830c2),(107,p 0x74e62c7314398922394834618830c2),(53,p 0x74e62c731435892239482c418820c2),(695,p 0x1d398b1e314824418820c2)] ?_
  decide +kernel

theorem step29051 : Forces 15 137 14 [1,3,0,6,0,8,12,11,10,9,0,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step18541 : Forces 15 137 13 [1,3,0,6,0,8,12,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step29047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29048⟩, True.intro⟩, step29049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29050⟩, step29051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18542 : Forces 15 137 13 [1,3,0,6,0,8,0,11,10,9,12,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step18543 : Forces 15 137 13 [1,3,0,6,0,8,0,11,10,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step9648 : Forces 15 137 12 [1,3,0,6,0,8,0,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step18538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18539⟩, True.intro⟩, step18540⟩, True.intro⟩, step18541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18542⟩, step18543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9649 : Forces 15 137 12 [1,3,0,6,0,8,0,0,10,9,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125d524e622394834518828c2),(1,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step18544 : Forces 15 137 13 [1,3,0,6,0,8,0,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18545 : Forces 15 137 13 [1,3,12,6,0,8,0,0,10,9,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18546 : Forces 15 137 13 [1,3,0,6,12,8,0,0,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step29052 : Forces 15 137 14 [1,3,0,6,0,8,12,0,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29053 : Forces 15 137 14 [1,3,13,6,0,8,12,0,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29054 : Forces 15 137 14 [1,3,0,6,13,8,12,0,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35629 : Forces 15 137 15 [1,3,0,6,0,8,12,13,10,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35630 : Forces 15 137 15 [1,3,14,6,0,8,12,13,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35631 : Forces 15 137 15 [1,3,0,6,14,8,12,13,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step35632 : Forces 15 137 15 [1,3,0,6,0,8,12,13,10,9,14,11,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step29055 : Forces 15 137 14 [1,3,0,6,0,8,12,13,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step35629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35630⟩, True.intro⟩, step35631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29056 : Forces 15 137 14 [1,3,0,6,0,8,12,0,10,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18547 : Forces 15 137 13 [1,3,0,6,0,8,12,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29053⟩, True.intro⟩, step29054⟩, True.intro⟩, True.intro⟩, step29055⟩, True.intro⟩, True.intro⟩, step29056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29057 : Forces 15 137 14 [1,3,0,6,0,8,0,12,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29058 : Forces 15 137 14 [1,3,13,6,0,8,0,12,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29059 : Forces 15 137 14 [1,3,0,6,13,8,0,12,10,9,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35633 : Forces 15 137 15 [1,3,0,6,0,8,13,12,10,9,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35634 : Forces 15 137 15 [1,3,14,6,0,8,13,12,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35635 : Forces 15 137 15 [1,3,0,6,14,8,13,12,10,9,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step35636 : Forces 15 137 15 [1,3,0,6,0,8,13,12,10,9,14,11,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step29060 : Forces 15 137 14 [1,3,0,6,0,8,13,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step35633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35634⟩, True.intro⟩, step35635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29061 : Forces 15 137 14 [1,3,0,6,0,8,0,12,10,9,13,11,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step18548 : Forces 15 137 13 [1,3,0,6,0,8,0,12,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step29057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29058⟩, True.intro⟩, step29059⟩, True.intro⟩, step29060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18549 : Forces 15 137 13 [1,3,0,6,0,8,0,0,10,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9650 : Forces 15 137 12 [1,3,0,6,0,8,0,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step18544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18545⟩, True.intro⟩, step18546⟩, True.intro⟩, step18547⟩, step18548⟩, True.intro⟩, True.intro⟩, step18549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4423 : Forces 15 137 11 [1,3,0,6,0,8,0,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step9644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9645⟩, True.intro⟩, step9646⟩, True.intro⟩, step9647⟩, step9648⟩, True.intro⟩, True.intro⟩, step9649⟩, step9650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4424 : Forces 15 137 11 [1,3,0,6,0,8,0,0,0,9,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5195d524e622394834518828c2),(1,p 0xe9cc59755320e61e314824418820c2)] ?_
  decide +kernel

theorem step9651 : Forces 15 137 12 [1,3,0,6,0,8,0,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step9652 : Forces 15 137 12 [1,3,11,6,0,8,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9653 : Forces 15 137 12 [1,3,0,6,11,8,0,0,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step18550 : Forces 15 137 13 [1,3,0,6,0,8,11,0,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18551 : Forces 15 137 13 [1,3,12,6,0,8,11,0,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18552 : Forces 15 137 13 [1,3,0,6,12,8,11,0,0,9,0,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x1d396a32a94838a418420a34518828c2)] ?_
  decide +kernel

theorem step29062 : Forces 15 137 14 [1,3,0,6,0,8,11,12,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29063 : Forces 15 137 14 [1,3,13,6,0,8,11,12,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29064 : Forces 15 137 14 [1,3,0,6,13,8,11,12,0,9,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step35637 : Forces 15 137 15 [1,3,0,6,0,8,11,12,13,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35638 : Forces 15 137 15 [1,3,14,6,0,8,11,12,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35639 : Forces 15 137 15 [1,3,0,6,14,8,11,12,13,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step35640 : Forces 15 137 15 [1,3,0,6,0,8,11,12,13,9,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step29065 : Forces 15 137 14 [1,3,0,6,0,8,11,12,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step35637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35638⟩, True.intro⟩, step35639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29066 : Forces 15 137 14 [1,3,0,6,0,8,11,12,0,9,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step18553 : Forces 15 137 13 [1,3,0,6,0,8,11,12,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29063⟩, True.intro⟩, step29064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29065⟩, True.intro⟩, step29066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29067 : Forces 15 137 14 [1,3,0,6,0,8,11,0,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29068 : Forces 15 137 14 [1,3,13,6,0,8,11,0,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29069 : Forces 15 137 14 [1,3,0,6,13,8,11,0,12,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step35641 : Forces 15 137 15 [1,3,0,6,0,8,11,13,12,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35642 : Forces 15 137 15 [1,3,14,6,0,8,11,13,12,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35643 : Forces 15 137 15 [1,3,0,6,14,8,11,13,12,9,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a45ad034618830c2),(370,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step35644 : Forces 15 137 15 [1,3,0,6,0,8,11,13,12,9,14,10,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step29070 : Forces 15 137 14 [1,3,0,6,0,8,11,13,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step35641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35642⟩, True.intro⟩, step35643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29071 : Forces 15 137 14 [1,3,0,6,0,8,11,0,12,9,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18554 : Forces 15 137 13 [1,3,0,6,0,8,11,0,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29068⟩, True.intro⟩, step29069⟩, True.intro⟩, True.intro⟩, step29070⟩, True.intro⟩, True.intro⟩, step29071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18555 : Forces 15 137 13 [1,3,0,6,0,8,11,0,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9654 : Forces 15 137 12 [1,3,0,6,0,8,11,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18551⟩, True.intro⟩, step18552⟩, True.intro⟩, True.intro⟩, step18553⟩, step18554⟩, True.intro⟩, step18555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18556 : Forces 15 137 13 [1,3,0,6,0,8,0,11,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step18557 : Forces 15 137 13 [1,3,12,6,0,8,0,11,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18558 : Forces 15 137 13 [1,3,0,6,12,8,0,11,0,9,0,10,5,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839439c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2),(455,p 0x94a439ce)] ?_
  decide +kernel

theorem step29072 : Forces 15 137 14 [1,3,0,6,0,8,12,11,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step29073 : Forces 15 137 14 [1,3,13,6,0,8,12,11,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29074 : Forces 15 137 14 [1,3,0,6,13,8,12,11,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(225,p 0xe9cb51d312814938a4984a4a34618830c2),(674,p 0x74e5a8b96940a49c4a4c34518828c2),(112,p 0x2d6b2a525024318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step35645 : Forces 15 137 15 [1,3,0,6,0,8,12,11,13,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35646 : Forces 15 137 15 [1,3,14,6,0,8,12,11,13,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35647 : Forces 15 137 15 [1,3,0,6,14,8,12,11,13,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step35648 : Forces 15 137 15 [1,3,0,6,0,8,12,11,13,9,14,10,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step29075 : Forces 15 137 14 [1,3,0,6,0,8,12,11,13,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step35645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35646⟩, True.intro⟩, step35647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29076 : Forces 15 137 14 [1,3,0,6,0,8,12,11,0,9,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step18559 : Forces 15 137 13 [1,3,0,6,0,8,12,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29073⟩, True.intro⟩, step29074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29075⟩, True.intro⟩, step29076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29077 : Forces 15 137 14 [1,3,0,6,0,8,0,11,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29078 : Forces 15 137 14 [1,3,13,6,0,8,0,11,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29079 : Forces 15 137 14 [1,3,0,6,13,8,0,11,12,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step29080 : Forces 15 137 14 [1,3,0,6,0,8,13,11,12,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29081 : Forces 15 137 14 [1,3,0,6,0,8,0,11,12,9,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step18560 : Forces 15 137 13 [1,3,0,6,0,8,0,11,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29078⟩, True.intro⟩, step29079⟩, True.intro⟩, step29080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18561 : Forces 15 137 13 [1,3,0,6,0,8,0,11,0,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step9655 : Forces 15 137 12 [1,3,0,6,0,8,0,11,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18557⟩, True.intro⟩, step18558⟩, True.intro⟩, step18559⟩, True.intro⟩, step18560⟩, True.intro⟩, step18561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18562 : Forces 15 137 13 [1,3,0,6,0,8,0,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18563 : Forces 15 137 13 [1,3,12,6,0,8,0,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18564 : Forces 15 137 13 [1,3,0,6,12,8,0,0,11,9,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step18565 : Forces 15 137 13 [1,3,0,6,0,8,12,0,11,9,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step29082 : Forces 15 137 14 [1,3,0,6,0,8,0,12,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29083 : Forces 15 137 14 [1,3,13,6,0,8,0,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29084 : Forces 15 137 14 [1,3,0,6,13,8,0,12,11,9,0,10,5,2] [] Required := by
  refine priced 9995 [(312,p 0x1d396a18b48b5a0a94730839441c834618830c2),(313,p 0x1d396a18b48b5a0a92730839439c834518828c2),(312,p 0xe9cb50c5a4a92730839439c834518828c2)] ?_
  decide +kernel

theorem step35649 : Forces 15 137 15 [1,3,0,6,0,8,13,12,11,9,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35650 : Forces 15 137 15 [1,3,14,6,0,8,13,12,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35651 : Forces 15 137 15 [1,3,0,6,14,8,13,12,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35652 : Forces 15 137 15 [1,3,0,6,0,8,13,12,11,9,14,10,5,2] [] Required := by
  refine collision 5 8 9 12 33 ?_
  decide +kernel

theorem step29085 : Forces 15 137 14 [1,3,0,6,0,8,13,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step35649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35650⟩, True.intro⟩, step35651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29086 : Forces 15 137 14 [1,3,0,6,0,8,0,12,11,9,13,10,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step18566 : Forces 15 137 13 [1,3,0,6,0,8,0,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step29082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29083⟩, True.intro⟩, step29084⟩, True.intro⟩, step29085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18567 : Forces 15 137 13 [1,3,0,6,0,8,0,0,11,9,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9656 : Forces 15 137 12 [1,3,0,6,0,8,0,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step18562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18563⟩, True.intro⟩, step18564⟩, True.intro⟩, step18565⟩, step18566⟩, True.intro⟩, True.intro⟩, step18567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9657 : Forces 15 137 12 [1,3,0,6,0,8,0,0,0,9,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x195d524e622394834518828c2),(2,p 0x1755320e61e314824418820c2),(2,p 0x553447398314a1c318818c2)] ?_
  decide +kernel

theorem step4425 : Forces 15 137 11 [1,3,0,6,0,8,0,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step9651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9652⟩, True.intro⟩, step9653⟩, True.intro⟩, step9654⟩, step9655⟩, step9656⟩, True.intro⟩, step9657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2190 : Forces 15 137 10 [1,3,0,6,0,8,0,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4419⟩, True.intro⟩, step4420⟩, True.intro⟩, step4421⟩, step4422⟩, step4423⟩, True.intro⟩, step4424⟩, step4425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2191 : Forces 15 137 10 [1,3,0,6,0,8,0,0,0,0,9,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595d524e622394834518828c2),(1,p 0x3a73165d755320e61e314824418820c2)] ?_
  decide +kernel

end Pure15L137
