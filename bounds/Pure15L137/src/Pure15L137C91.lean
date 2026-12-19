import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4786 : Forces 15 137 11 [1,3,0,0,6,0,0,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa990628f34518828c2),(2,p 0x1d2d6a2eaa688e628d24418820c2),(2,p 0x2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step4787 : Forces 15 137 11 [1,3,10,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step4788 : Forces 15 137 11 [1,3,0,10,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 3 5 11 14 16 ?_
  decide +kernel

theorem step4789 : Forces 15 137 11 [1,3,0,0,6,10,0,0,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step10631 : Forces 15 137 12 [1,3,0,0,6,0,10,0,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c990628f34518828c2),(2,p 0xe96b51754941c88e628d24418820c2),(2,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10632 : Forces 15 137 12 [1,3,11,0,6,0,10,0,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10633 : Forces 15 137 12 [1,3,0,11,6,0,10,0,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(870,p 0x74e5a8cae520e4c8314398834518828c2),(434,p 0x5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step10634 : Forces 15 137 12 [1,3,0,0,6,11,10,0,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(233,p 0x74e5a8eae520e290612829134618830c2),(232,p 0x74e5a8caa520e250610828f34518828c2),(233,p 0x74e5a8baa520e250610828f2c518828c2),(814,p 0x192d6a2a990838b1c318818c2),(116,p 0x2d6b2a990838b1c318818c2)] ?_
  decide +kernel

theorem step20044 : Forces 15 137 13 [1,3,0,0,6,0,10,11,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step20045 : Forces 15 137 13 [1,3,12,0,6,0,10,11,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20046 : Forces 15 137 13 [1,3,0,12,6,0,10,11,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a72d464b4a0524e4c8314398834518828c2),(434,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step20047 : Forces 15 137 13 [1,3,0,0,6,12,10,11,0,8,0,9,5,2] [] Required := by
  refine priced 9999 [(128,p 0x3a72d474c4a05a4e292614929134618830c2),(641,p 0x1d396a2e5250292712930f2c518828c2),(705,p 0x64b5a8a92940b1c318818c2),(193,p 0xb5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step20048 : Forces 15 137 13 [1,3,0,0,6,0,10,11,12,8,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20049 : Forces 15 137 13 [1,3,0,0,6,0,10,11,0,8,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step10635 : Forces 15 137 12 [1,3,0,0,6,0,10,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step20044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20045⟩, step20046⟩, True.intro⟩, step20047⟩, True.intro⟩, True.intro⟩, step20048⟩, True.intro⟩, step20049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20050 : Forces 15 137 13 [1,3,0,0,6,0,10,0,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step20051 : Forces 15 137 13 [1,3,12,0,6,0,10,0,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20052 : Forces 15 137 13 [1,3,0,12,6,0,10,0,11,8,0,9,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step20053 : Forces 15 137 13 [1,3,0,0,6,12,10,0,11,8,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step20054 : Forces 15 137 13 [1,3,0,0,6,0,10,12,11,8,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20055 : Forces 15 137 13 [1,3,0,0,6,0,10,0,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10636 : Forces 15 137 12 [1,3,0,0,6,0,10,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step20050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20051⟩, step20052⟩, True.intro⟩, step20053⟩, True.intro⟩, step20054⟩, True.intro⟩, True.intro⟩, step20055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10637 : Forces 15 137 12 [1,3,0,0,6,0,10,0,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x195ca41c990628f34518828c2),(2,p 0x1754941c88e628d24418820c2),(2,p 0x154c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step4790 : Forces 15 137 11 [1,3,0,0,6,0,10,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step10631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10632⟩, step10633⟩, True.intro⟩, step10634⟩, True.intro⟩, step10635⟩, step10636⟩, True.intro⟩, step10637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10638 : Forces 15 137 12 [1,3,0,0,6,0,0,10,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step10639 : Forces 15 137 12 [1,3,11,0,6,0,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10640 : Forces 15 137 12 [1,3,0,11,6,0,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x74e5a8c9694154c8314398834518828c2),(1,p 0x74e5a8b9494154c8314398834518828c2)] ?_
  decide +kernel

theorem step20056 : Forces 15 137 13 [1,3,0,0,6,11,0,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20057 : Forces 15 137 13 [1,3,12,0,6,11,0,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20058 : Forces 15 137 13 [1,3,0,12,6,11,0,10,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d464b4a0a94730939441c834618830c2),(2,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step30080 : Forces 15 137 14 [1,3,0,0,6,11,12,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step30081 : Forces 15 137 14 [1,3,13,0,6,11,12,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30082 : Forces 15 137 14 [1,3,0,13,6,11,12,10,0,8,0,9,5,2] [] Required := by
  refine priced 9994 [(312,p 0xe9cb51d312814938a4984a4a34618830c2),(625,p 0x3a72d45ca4a0524e2c518828c2),(625,p 0x94a418c6),(313,p 0x4a52)] ?_
  decide +kernel

theorem step30083 : Forces 15 137 14 [1,3,0,0,6,11,12,10,13,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step30084 : Forces 15 137 14 [1,3,0,0,6,11,12,10,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step20059 : Forces 15 137 13 [1,3,0,0,6,11,12,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30081⟩, step30082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30083⟩, True.intro⟩, step30084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20060 : Forces 15 137 13 [1,3,0,0,6,11,0,10,12,8,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(666,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step20061 : Forces 15 137 13 [1,3,0,0,6,11,0,10,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10641 : Forces 15 137 12 [1,3,0,0,6,11,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step20056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20057⟩, step20058⟩, True.intro⟩, True.intro⟩, step20059⟩, True.intro⟩, step20060⟩, True.intro⟩, step20061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20062 : Forces 15 137 13 [1,3,0,0,6,0,11,10,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96940a49c990628f34518828c2),(2,p 0x74b5a8b94940949c88e628d24418820c2),(2,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step20063 : Forces 15 137 13 [1,3,12,0,6,0,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20064 : Forces 15 137 13 [1,3,0,12,6,0,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 10004 [(870,p 0x3a72d464b4a0524e4c8314398834518828c2),(434,p 0x16b59525281e318a1c318818c2)] ?_
  decide +kernel

theorem step30085 : Forces 15 137 14 [1,3,0,0,6,12,11,10,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step30086 : Forces 15 137 14 [1,3,13,0,6,12,11,10,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step30087 : Forces 15 137 14 [1,3,0,13,6,12,11,10,0,8,0,9,5,2] [] Required := by
  refine priced 33 [(1,p 0x74e5a8c96940a49c4a4c2c518828c2),(2,p 0x74e5a8b94940a49c4a4c2c518828c2),(2,p 0x316b2a4a501c318818c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step30088 : Forces 15 137 14 [1,3,0,0,6,12,11,10,13,8,0,9,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30089 : Forces 15 137 14 [1,3,0,0,6,12,11,10,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 10 14 29 ?_
  decide +kernel

theorem step20065 : Forces 15 137 13 [1,3,0,0,6,12,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step30085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30086⟩, step30087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30088⟩, True.intro⟩, step30089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20066 : Forces 15 137 13 [1,3,0,0,6,0,11,10,12,8,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20067 : Forces 15 137 13 [1,3,0,0,6,0,11,10,0,8,12,9,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step10642 : Forces 15 137 12 [1,3,0,0,6,0,11,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step20062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20063⟩, step20064⟩, True.intro⟩, step20065⟩, True.intro⟩, True.intro⟩, step20066⟩, True.intro⟩, step20067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10643 : Forces 15 137 12 [1,3,0,0,6,0,0,10,11,8,0,9,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10644 : Forces 15 137 12 [1,3,0,0,6,0,0,10,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step4791 : Forces 15 137 11 [1,3,0,0,6,0,0,10,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step10638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10639⟩, step10640⟩, True.intro⟩, step10641⟩, step10642⟩, True.intro⟩, step10643⟩, True.intro⟩, step10644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10645 : Forces 15 137 12 [1,3,0,0,6,0,0,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa990628f34518828c2),(2,p 0xe96b50b5a4aa688e628d24418820c2),(2,p 0xb5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step10646 : Forces 15 137 12 [1,3,11,0,6,0,0,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step10647 : Forces 15 137 12 [1,3,0,11,6,0,0,0,10,8,0,9,5,2] [] Required := by
  refine priced 10001 [(141,p 0x74e5a872d25d5549314418834618830c2),(704,p 0x74e5a862d25d54c8314398834518828c2),(423,p 0x2d6b2679a318a1c318818c2)] ?_
  decide +kernel

theorem step10648 : Forces 15 137 12 [1,3,0,0,6,11,0,0,10,8,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step20068 : Forces 15 137 13 [1,3,0,0,6,0,11,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step20069 : Forces 15 137 13 [1,3,12,0,6,0,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step20070 : Forces 15 137 13 [1,3,0,12,6,0,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step20071 : Forces 15 137 13 [1,3,0,0,6,12,11,0,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step20072 : Forces 15 137 13 [1,3,0,0,6,0,11,12,10,8,0,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step20073 : Forces 15 137 13 [1,3,0,0,6,0,11,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10649 : Forces 15 137 12 [1,3,0,0,6,0,11,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step20068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20069⟩, step20070⟩, True.intro⟩, step20071⟩, True.intro⟩, step20072⟩, True.intro⟩, True.intro⟩, step20073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10650 : Forces 15 137 12 [1,3,0,0,6,0,0,11,10,8,0,9,5,2] [] Required := by
  refine priced 10004 [(145,p 0x74e5a872d235682ea94629134618830c2),(145,p 0x74e5a872d231682aa92629134618830c2),(290,p 0x74e5a862d22d682a990628f2c518828c2),(145,p 0x74e5a862d22d682a990628d2c518828c2),(869,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step10651 : Forces 15 137 12 [1,3,0,0,6,0,0,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step4792 : Forces 15 137 11 [1,3,0,0,6,0,0,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step10645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10646⟩, step10647⟩, True.intro⟩, step10648⟩, step10649⟩, step10650⟩, True.intro⟩, True.intro⟩, step10651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4793 : Forces 15 137 11 [1,3,0,0,6,0,0,0,0,8,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x32baa990628f34518828c2),(2,p 0x2eaa688e628d24418820c2),(2,p 0x2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2282 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step4786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4787⟩, step4788⟩, True.intro⟩, step4789⟩, step4790⟩, step4791⟩, step4792⟩, True.intro⟩, step4793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2283 : Forces 15 137 10 [1,3,0,0,6,0,0,0,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb2baa990628f34518828c2),(2,p 0x74e62cbaeaa688e628d24418820c2),(2,p 0xe630aaa9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2284 : Forces 15 137 10 [1,3,9,0,6,0,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x3a73167595d54c831478c41852082902),(1,p 0x3a731675755344831468a41852082902),(1,p 0xc630aa689e318c),(2,p 0x2689e318c)] ?_
  decide +kernel

theorem step2285 : Forces 15 137 10 [1,3,0,9,6,0,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595d54c8314398834518828c2),(1,p 0x3a73165d7553447314318824418820c2)] ?_
  decide +kernel

theorem step4794 : Forces 15 137 11 [1,3,0,0,6,9,0,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595d524e610728f34518828c2),(2,p 0x3a73165d755320e60e728d24418820c2),(2,p 0x398c2aaa688e73091c318818c2)] ?_
  decide +kernel

theorem step4795 : Forces 15 137 11 [1,3,10,0,6,9,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(270,p 0x1d398b3adaea92730939478c41862083102),(135,p 0x1d398b3acaea92730939478c41862083102),(271,p 0x1d398b3acae992730939478c41862083102),(135,p 0x1d398b36ba6990730839468a41852082902),(1757,p 0x318c2a9a239ce),(135,p 0xc6309a239ce)] ?_
  decide +kernel

theorem step4796 : Forces 15 137 11 [1,3,0,10,6,9,0,0,0,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acaea92730839439c834518828c2),(1,p 0xe9cc5975d54c839839ca24418820c2)] ?_
  decide +kernel

theorem step4797 : Forces 15 137 11 [1,3,0,0,6,9,10,0,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d398b3acae520e250612828f34618830c2),(238,p 0x1d398b3acae520e250612828f2c518828c2),(715,p 0x74c62cbaa990838b1c318818c2)] ?_
  decide +kernel

theorem step10652 : Forces 15 137 12 [1,3,0,0,6,9,0,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10653 : Forces 15 137 12 [1,3,11,0,6,9,0,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10654 : Forces 15 137 12 [1,3,0,11,6,9,0,10,0,0,8,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10655 : Forces 15 137 12 [1,3,0,0,6,9,11,10,0,0,8,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step20074 : Forces 15 137 13 [1,3,0,0,6,9,0,10,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20075 : Forces 15 137 13 [1,3,12,0,6,9,0,10,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step20076 : Forces 15 137 13 [1,3,0,12,6,9,0,10,11,0,8,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step20077 : Forces 15 137 13 [1,3,0,0,6,9,12,10,11,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step20078 : Forces 15 137 13 [1,3,0,0,6,9,0,10,11,12,8,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20079 : Forces 15 137 13 [1,3,0,0,6,9,0,10,11,0,8,12,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1d354916a41524e612728f34618830c2),(666,p 0xb94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step10656 : Forces 15 137 12 [1,3,0,0,6,9,0,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20075⟩, step20076⟩, True.intro⟩, True.intro⟩, step20077⟩, True.intro⟩, True.intro⟩, step20078⟩, True.intro⟩, step20079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10657 : Forces 15 137 12 [1,3,0,0,6,9,0,10,0,11,8,0,5,2] [] Required := by
  refine priced 10001 [(265,p 0xe9cc58e628e96941728e612728f34618830c2),(720,p 0xe9cc58e628b96941324e610728d2c518828c2),(76,p 0x74c62ca9294111ce60e72891c318818c2),(37,p 0x18c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step10658 : Forces 15 137 12 [1,3,0,0,6,9,0,10,0,0,8,11,5,2] [] Required := by
  refine priced 10005 [(226,p 0x3ae96941524e612729134618830c2),(75,p 0x3ac96941524e612729134618830c2),(225,p 0x3ac96941524e612728f34618830c2),(76,p 0x3ac96941524e610728f34518828c2),(75,p 0x2ea92941320e60e728d1c318818c2),(902,p 0x175494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step4798 : Forces 15 137 11 [1,3,0,0,6,9,0,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10653⟩, step10654⟩, True.intro⟩, True.intro⟩, step10655⟩, True.intro⟩, step10656⟩, step10657⟩, True.intro⟩, step10658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10659 : Forces 15 137 12 [1,3,0,0,6,9,0,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step10660 : Forces 15 137 12 [1,3,11,0,6,9,0,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step10661 : Forces 15 137 12 [1,3,0,11,6,9,0,0,10,0,8,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0xe9cc59d31492ea92730939441c834618830c2),(313,p 0xe9cc59d31492ea92730839439c834518828c2),(312,p 0xe9cc59d31492e992730839439c834518828c2),(313,p 0x318c2239ce)] ?_
  decide +kernel

theorem step10662 : Forces 15 137 12 [1,3,0,0,6,9,11,0,10,0,8,0,5,2] [] Required := by
  refine priced 10004 [(122,p 0xe9cc59d39492e5a0e290612828f34618830c2),(366,p 0xe9cc59d31492e520e250612828f34618830c2),(244,p 0xe9cc59d31492e520e250612828f34518828c2),(488,p 0x3a6b165ca524990838b1c318818c2),(243,p 0x842018c6)] ?_
  decide +kernel

theorem step20080 : Forces 15 137 13 [1,3,0,0,6,9,0,11,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20081 : Forces 15 137 13 [1,3,12,0,6,9,0,11,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step20082 : Forces 15 137 13 [1,3,0,12,6,9,0,11,10,0,8,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step20083 : Forces 15 137 13 [1,3,0,0,6,9,12,11,10,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step20084 : Forces 15 137 13 [1,3,0,0,6,9,0,11,10,12,8,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20085 : Forces 15 137 13 [1,3,0,0,6,9,0,11,10,0,8,12,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1d354916a41524e612728f34618830c2),(666,p 0xb94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step10663 : Forces 15 137 12 [1,3,0,0,6,9,0,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step20080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20081⟩, step20082⟩, True.intro⟩, True.intro⟩, step20083⟩, True.intro⟩, True.intro⟩, step20084⟩, True.intro⟩, step20085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10664 : Forces 15 137 12 [1,3,0,0,6,9,0,0,10,11,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cc58e62873125d524e612728f34618830c2),(370,p 0x398c2688e73091c318818c2)] ?_
  decide +kernel

theorem step10665 : Forces 15 137 12 [1,3,0,0,6,9,0,0,10,0,8,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a72925d524e612729134618830c2),(1,p 0x2e52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step4799 : Forces 15 137 11 [1,3,0,0,6,9,0,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step10659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10660⟩, step10661⟩, True.intro⟩, True.intro⟩, step10662⟩, step10663⟩, True.intro⟩, step10664⟩, True.intro⟩, step10665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4800 : Forces 15 137 11 [1,3,0,0,6,9,0,0,0,10,8,0,5,2] [] Required := by
  refine priced 9999 [(62,p 0x1d398b1cc51d5d728e612728f34618830c2),(61,p 0x1d398b1cc51d5d524e612728f34618830c2),(741,p 0x1d398b1cc5195d524e610728f34518828c2),(247,p 0xe98c5954d11ce60e72891c318818c2),(124,p 0xc6309a239ce1c318818c2)] ?_
  decide +kernel

theorem step4801 : Forces 15 137 11 [1,3,0,0,6,9,0,0,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 11 13 15 ?_
  decide +kernel

theorem step2286 : Forces 15 137 10 [1,3,0,0,6,9,0,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step4794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4795⟩, step4796⟩, True.intro⟩, True.intro⟩, step4797⟩, step4798⟩, step4799⟩, step4800⟩, True.intro⟩, step4801⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
