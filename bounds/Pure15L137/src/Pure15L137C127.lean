import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5202 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5203 : Forces 15 137 11 [1,3,10,0,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step11793 : Forces 15 137 12 [1,3,0,10,0,6,0,9,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11794 : Forces 15 137 12 [1,3,11,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step11795 : Forces 15 137 12 [1,3,0,10,11,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(172,p 0x75d74c4a0a94730939441c834618830c2),(173,p 0x75d64b4a0a94730939441c834618830c2),(172,p 0x75d64b4a0a92730939441c834618830c2),(345,p 0x75d64b4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step11796 : Forces 15 137 12 [1,3,0,10,0,6,11,9,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(833,p 0x75954a4a0524e252622394824418820c2),(834,p 0x3acaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step21797 : Forces 15 137 13 [1,3,0,10,0,6,0,9,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21798 : Forces 15 137 13 [1,3,12,10,0,6,0,9,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21799 : Forces 15 137 13 [1,3,0,10,12,6,0,9,11,0,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step21800 : Forces 15 137 13 [1,3,0,10,0,6,12,9,11,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36372 : Forces 15 137 15 [1,3,0,10,0,6,0,9,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36373 : Forces 15 137 15 [1,3,14,10,0,6,0,9,11,12,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36374 : Forces 15 137 15 [1,3,0,10,14,6,0,9,11,12,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36375 : Forces 15 137 15 [1,3,0,10,0,6,14,9,11,12,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step36376 : Forces 15 137 15 [1,3,0,10,0,6,0,9,11,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31065 : Forces 15 137 14 [1,3,0,10,0,6,0,9,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36373⟩, True.intro⟩, step36374⟩, True.intro⟩, step36375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21801 : Forces 15 137 13 [1,3,0,10,0,6,0,9,11,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31065
  decide +kernel

theorem step21802 : Forces 15 137 13 [1,3,0,10,0,6,0,9,11,0,12,8,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11797 : Forces 15 137 12 [1,3,0,10,0,6,0,9,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21798⟩, True.intro⟩, step21799⟩, True.intro⟩, step21800⟩, True.intro⟩, True.intro⟩, step21801⟩, step21802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21803 : Forces 15 137 13 [1,3,0,10,0,6,0,9,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21804 : Forces 15 137 13 [1,3,12,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21805 : Forces 15 137 13 [1,3,0,10,12,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step21806 : Forces 15 137 13 [1,3,0,10,0,6,12,9,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(132,p 0x3a72d45ca4a0524e252622394834518828c2),(394,p 0x3a72d45ca4a0524e252622394824418820c2),(1053,p 0x1d2d6a2a525025271e314824418820c2),(526,p 0x94a4294a)] ?_
  decide +kernel

theorem step36377 : Forces 15 137 15 [1,3,0,10,0,6,0,9,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36378 : Forces 15 137 15 [1,3,14,10,0,6,0,9,12,11,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step40918 : Forces 15 137 17 [1,3,0,10,14,6,0,9,12,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step40919 : Forces 15 137 17 [1,3,16,10,14,6,0,9,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step42184 : Forces 15 137 18 [1,3,0,10,14,6,16,9,12,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42185 : Forces 15 137 18 [1,3,17,10,14,6,16,9,12,11,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step42186 : Forces 15 137 18 [1,3,0,10,14,6,16,9,12,11,17,8,5,2] [] Required := by
  refine collision 7 10 10 14 32 ?_
  decide +kernel

theorem step40920 : Forces 15 137 17 [1,3,0,10,14,6,16,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40921 : Forces 15 137 17 [1,3,0,10,14,6,0,9,12,11,16,8,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step39156 : Forces 15 137 16 [1,3,0,10,14,6,0,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step40918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36379 : Forces 15 137 15 [1,3,0,10,14,6,0,9,12,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39156
  decide +kernel

theorem step36380 : Forces 15 137 15 [1,3,0,10,0,6,14,9,12,11,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step36381 : Forces 15 137 15 [1,3,0,10,0,6,0,9,12,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31066 : Forces 15 137 14 [1,3,0,10,0,6,0,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36378⟩, True.intro⟩, step36379⟩, True.intro⟩, step36380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21807 : Forces 15 137 13 [1,3,0,10,0,6,0,9,12,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31066
  decide +kernel

theorem step21808 : Forces 15 137 13 [1,3,0,10,0,6,0,9,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11798 : Forces 15 137 12 [1,3,0,10,0,6,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step21803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21804⟩, True.intro⟩, step21805⟩, True.intro⟩, step21806⟩, True.intro⟩, step21807⟩, True.intro⟩, step21808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11799 : Forces 15 137 12 [1,3,0,10,0,6,0,9,0,0,11,8,5,2] [] Required := by
  refine priced 9997 [(376,p 0x3ae98941528e626414834618830c2),(54,p 0x3ab94941324e61e314824418820c2),(269,p 0x32b94941320e61e314824418820c2),(215,p 0x32a94941320e61e314824418820c2),(108,p 0x32a92941320e61e314824418820c2),(53,p 0x2ea92941320e61e314824418820c2),(215,p 0x2ea92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step5204 : Forces 15 137 11 [1,3,0,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step11793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11794⟩, True.intro⟩, step11795⟩, True.intro⟩, step11796⟩, True.intro⟩, step11797⟩, step11798⟩, step11799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11800 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11801 : Forces 15 137 12 [1,3,11,0,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step11802 : Forces 15 137 12 [1,3,0,11,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(172,p 0x75d74c4a0a94730939441c834618830c2),(173,p 0x75d64b4a0a94730939441c834618830c2),(172,p 0x75d64b4a0a92730939441c834618830c2),(345,p 0x75d64b4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step11803 : Forces 15 137 12 [1,3,0,0,10,6,11,9,0,0,0,8,5,2] [] Required := by
  refine priced 10001 [(435,p 0x3aeae5250292712930f2c518828c2),(869,p 0x1d655292812938d24318818c2),(870,p 0xbaa992940b1c318818c2),(435,p 0x5494a42108)] ?_
  decide +kernel

theorem step21809 : Forces 15 137 13 [1,3,0,0,10,6,0,9,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step21810 : Forces 15 137 13 [1,3,12,0,10,6,0,9,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21811 : Forces 15 137 13 [1,3,0,12,10,6,0,9,11,0,0,8,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step21812 : Forces 15 137 13 [1,3,0,0,10,6,12,9,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(126,p 0x1d74e5246290294714a31134618830c2),(314,p 0x1d74e5245a90294714a31134618830c2),(95,p 0x75d294914a40d24418820c2),(471,p 0x759294914a40d24418820c2),(126,p 0x32a94a4891c318818c2),(126,p 0x2ea94a4891c318818c2),(189,p 0xb94a5091c318818c2)] ?_
  decide +kernel

theorem step21813 : Forces 15 137 13 [1,3,0,0,10,6,0,9,11,12,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21814 : Forces 15 137 13 [1,3,0,0,10,6,0,9,11,0,12,8,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11804 : Forces 15 137 12 [1,3,0,0,10,6,0,9,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21810⟩, step21811⟩, True.intro⟩, True.intro⟩, step21812⟩, True.intro⟩, True.intro⟩, step21813⟩, step21814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21815 : Forces 15 137 13 [1,3,0,0,10,6,0,9,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21816 : Forces 15 137 13 [1,3,12,0,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21817 : Forces 15 137 13 [1,3,0,12,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(172,p 0x3a72d474c4a0a94730939441c834618830c2),(345,p 0x3a72d464b4a0a94730939441c834618830c2),(173,p 0x3a72d464b4a0a92730839439c834618830c2),(172,p 0x3a72d464b4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step21818 : Forces 15 137 13 [1,3,0,0,10,6,12,9,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(429,p 0x3a72d464b4a0524e292612929134618830c2),(142,p 0x1d396a2e5250292712930f2c418820c2),(143,p 0xe9ab515292812938d24418820c2),(1000,p 0x64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step21819 : Forces 15 137 13 [1,3,0,0,10,6,0,9,12,11,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21820 : Forces 15 137 13 [1,3,0,0,10,6,0,9,0,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11805 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step21815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21816⟩, step21817⟩, True.intro⟩, True.intro⟩, step21818⟩, True.intro⟩, step21819⟩, True.intro⟩, step21820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11806 : Forces 15 137 12 [1,3,0,0,10,6,0,9,0,0,11,8,5,2] [] Required := by
  refine priced 10004 [(313,p 0x3ae98941728e612729134618830c2),(208,p 0x3ac96941324e610728f34618830c2),(416,p 0x2ea92941120e60e728d1c318818c2),(834,p 0x174c94a078e730b1c318818c2)] ?_
  decide +kernel

theorem step5205 : Forces 15 137 11 [1,3,0,0,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step11800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11801⟩, step11802⟩, True.intro⟩, True.intro⟩, step11803⟩, True.intro⟩, step11804⟩, step11805⟩, step11806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5206 : Forces 15 137 11 [1,3,0,0,0,6,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(392,p 0xebab94940a49c4a4c44f24418820c2),(981,p 0x75954a4a04a4e44d24418820c2),(588,p 0x2eaaa4a503491c318818c2),(196,p 0x152529162108),(196,p 0xa5282108)] ?_
  decide +kernel

theorem step11807 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a49cc44f34518828c2),(2,p 0xeae5a9229482641cc3cd24418820c2),(2,p 0x5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step11808 : Forces 15 137 12 [1,3,11,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step21821 : Forces 15 137 13 [1,3,0,11,0,6,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step21822 : Forces 15 137 13 [1,3,12,11,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21823 : Forces 15 137 13 [1,3,0,11,12,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca48c520a94730939441c834618830c2),(513,p 0x1d5ca52452904c839839ca24418820c2),(256,p 0x5ca52839ce1c318818c2)] ?_
  decide +kernel

theorem step21824 : Forces 15 137 13 [1,3,0,11,0,6,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step36382 : Forces 15 137 15 [1,3,0,11,0,6,0,9,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36383 : Forces 15 137 15 [1,3,14,11,0,6,0,9,10,12,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36384 : Forces 15 137 15 [1,3,0,11,14,6,0,9,10,12,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step36385 : Forces 15 137 15 [1,3,0,11,0,6,14,9,10,12,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step36386 : Forces 15 137 15 [1,3,0,11,0,6,0,9,10,12,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31067 : Forces 15 137 14 [1,3,0,11,0,6,0,9,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step36382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36383⟩, True.intro⟩, step36384⟩, True.intro⟩, step36385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21825 : Forces 15 137 13 [1,3,0,11,0,6,0,9,10,12,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31067
  decide +kernel

theorem step21826 : Forces 15 137 13 [1,3,0,11,0,6,0,9,10,0,12,8,5,2] [] Required := by
  refine priced 9998 [(217,p 0x1d394918a41528e626414834618830c2),(218,p 0x1d314916a41324e622394834518828c2),(217,p 0x192d4914a41320e61e314824418820c2),(652,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step11809 : Forces 15 137 12 [1,3,0,11,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21822⟩, True.intro⟩, step21823⟩, True.intro⟩, step21824⟩, True.intro⟩, True.intro⟩, step21825⟩, step21826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21827 : Forces 15 137 13 [1,3,0,0,11,6,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step21828 : Forces 15 137 13 [1,3,12,0,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21829 : Forces 15 137 13 [1,3,0,12,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca48c520a94730939441c834618830c2),(513,p 0x1d5ca52452904c839839ca24418820c2),(256,p 0x5ca52839ce1c318818c2)] ?_
  decide +kernel

theorem step21830 : Forces 15 137 13 [1,3,0,0,11,6,12,9,10,0,0,8,5,2] [] Required := by
  refine priced 9999 [(126,p 0x1d74e5246290294714a31134618830c2),(314,p 0x1d74e5245a90294714a31134618830c2),(95,p 0x75d294914a40d24418820c2),(471,p 0x759294914a40d24418820c2),(126,p 0x32a94a4891c318818c2),(126,p 0x2ea94a4891c318818c2),(189,p 0xb94a5091c318818c2)] ?_
  decide +kernel

theorem step21831 : Forces 15 137 13 [1,3,0,0,11,6,0,9,10,12,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21832 : Forces 15 137 13 [1,3,0,0,11,6,0,9,10,0,12,8,5,2] [] Required := by
  refine priced 10001 [(513,p 0x1d394918a41528e612729134618830c2),(256,p 0x17294914a41320e60e728d24418820c2),(513,p 0x54a52488e730b1c318818c2),(256,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step11810 : Forces 15 137 12 [1,3,0,0,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step21827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21828⟩, step21829⟩, True.intro⟩, True.intro⟩, step21830⟩, True.intro⟩, True.intro⟩, step21831⟩, step21832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11811 : Forces 15 137 12 [1,3,0,0,0,6,11,9,10,0,0,8,5,2] [] Required := by
  refine priced 10002 [(952,p 0x3ac96a48a520528e44f24418820c2),(477,p 0x1d5cb52452903cd24418820c2),(476,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step21833 : Forces 15 137 13 [1,3,0,0,0,6,0,9,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21834 : Forces 15 137 13 [1,3,12,0,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36387 : Forces 15 137 15 [1,3,0,12,0,6,0,9,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36388 : Forces 15 137 15 [1,3,14,12,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step36389 : Forces 15 137 15 [1,3,0,12,14,6,0,9,10,11,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step40922 : Forces 15 137 17 [1,3,0,12,0,6,14,9,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40923 : Forces 15 137 17 [1,3,16,12,0,6,14,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step42187 : Forces 15 137 18 [1,3,0,12,16,6,14,9,10,11,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42188 : Forces 15 137 18 [1,3,17,12,16,6,14,9,10,11,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step42189 : Forces 15 137 18 [1,3,0,12,16,6,14,9,10,11,17,8,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step40924 : Forces 15 137 17 [1,3,0,12,16,6,14,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step42187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40925 : Forces 15 137 17 [1,3,0,12,0,6,14,9,10,11,16,8,5,2] [] Required := by
  refine collision 5 8 10 13 29 ?_
  decide +kernel

theorem step39157 : Forces 15 137 16 [1,3,0,12,0,6,14,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step40922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40923⟩, True.intro⟩, step40924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36390 : Forces 15 137 15 [1,3,0,12,0,6,14,9,10,11,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39157
  decide +kernel

theorem step36391 : Forces 15 137 15 [1,3,0,12,0,6,0,9,10,11,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31068 : Forces 15 137 14 [1,3,0,12,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step36387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36388⟩, True.intro⟩, step36389⟩, True.intro⟩, step36390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21835 : Forces 15 137 13 [1,3,0,12,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31068
  decide +kernel

theorem step21836 : Forces 15 137 13 [1,3,0,0,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21837 : Forces 15 137 13 [1,3,0,0,0,6,12,9,10,11,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step21838 : Forces 15 137 13 [1,3,0,0,0,6,0,9,10,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step11812 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step21833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21834⟩, step21835⟩, step21836⟩, True.intro⟩, step21837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11813 : Forces 15 137 12 [1,3,0,0,0,6,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step5207 : Forces 15 137 11 [1,3,0,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step11807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11808⟩, step11809⟩, step11810⟩, True.intro⟩, step11811⟩, True.intro⟩, True.intro⟩, step11812⟩, step11813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11814 : Forces 15 137 12 [1,3,0,0,0,6,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step11815 : Forces 15 137 12 [1,3,11,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step21839 : Forces 15 137 13 [1,3,0,11,0,6,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step21840 : Forces 15 137 13 [1,3,12,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21841 : Forces 15 137 13 [1,3,0,11,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(614,p 0x3a72d46cb4a0a94730939441c834618830c2),(175,p 0x3a72d464b4a0992730839439c834618830c2),(88,p 0x1d356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step21842 : Forces 15 137 13 [1,3,0,11,0,6,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1d316a2a525025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step36392 : Forces 15 137 15 [1,3,0,11,0,6,0,9,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36393 : Forces 15 137 15 [1,3,14,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36394 : Forces 15 137 15 [1,3,0,11,14,6,0,9,12,10,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step40926 : Forces 15 137 17 [1,3,0,11,0,6,14,9,12,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40927 : Forces 15 137 17 [1,3,16,11,0,6,14,9,12,10,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step40928 : Forces 15 137 17 [1,3,0,11,16,6,14,9,12,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step40929 : Forces 15 137 17 [1,3,0,11,0,6,14,9,12,10,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39158 : Forces 15 137 16 [1,3,0,11,0,6,14,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step40926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40927⟩, True.intro⟩, step40928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36395 : Forces 15 137 15 [1,3,0,11,0,6,14,9,12,10,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39158
  decide +kernel

theorem step36396 : Forces 15 137 15 [1,3,0,11,0,6,0,9,12,10,14,8,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step31069 : Forces 15 137 14 [1,3,0,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36393⟩, True.intro⟩, step36394⟩, True.intro⟩, step36395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21843 : Forces 15 137 13 [1,3,0,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31069
  decide +kernel

theorem step21844 : Forces 15 137 13 [1,3,0,11,0,6,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step11816 : Forces 15 137 12 [1,3,0,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21840⟩, True.intro⟩, step21841⟩, True.intro⟩, step21842⟩, True.intro⟩, step21843⟩, True.intro⟩, step21844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21845 : Forces 15 137 13 [1,3,0,0,11,6,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step21846 : Forces 15 137 13 [1,3,12,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21847 : Forces 15 137 13 [1,3,0,12,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 9997 [(614,p 0x3a72d46cb4a0a94730939441c834618830c2),(175,p 0x3a72d464b4a0992730839439c834618830c2),(88,p 0x1d356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step21848 : Forces 15 137 13 [1,3,0,0,11,6,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10003 [(417,p 0x3a72d46cb4a0524e292612929134618830c2),(416,p 0xe98b515292812938d24418820c2),(834,p 0x64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step21849 : Forces 15 137 13 [1,3,0,0,11,6,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21850 : Forces 15 137 13 [1,3,0,0,11,6,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step11817 : Forces 15 137 12 [1,3,0,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21846⟩, step21847⟩, True.intro⟩, True.intro⟩, step21848⟩, True.intro⟩, step21849⟩, True.intro⟩, step21850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11818 : Forces 15 137 12 [1,3,0,0,0,6,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x74c5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step21851 : Forces 15 137 13 [1,3,0,0,0,6,0,9,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21852 : Forces 15 137 13 [1,3,12,0,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36397 : Forces 15 137 15 [1,3,0,12,0,6,0,9,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36398 : Forces 15 137 15 [1,3,14,12,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step36399 : Forces 15 137 15 [1,3,0,12,14,6,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step36400 : Forces 15 137 15 [1,3,0,12,0,6,14,9,11,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step36401 : Forces 15 137 15 [1,3,0,12,0,6,0,9,11,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31070 : Forces 15 137 14 [1,3,0,12,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step36397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36398⟩, True.intro⟩, step36399⟩, True.intro⟩, step36400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21853 : Forces 15 137 13 [1,3,0,12,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31070
  decide +kernel

theorem step21854 : Forces 15 137 13 [1,3,0,0,12,6,0,9,11,10,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21855 : Forces 15 137 13 [1,3,0,0,0,6,12,9,11,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step21856 : Forces 15 137 13 [1,3,0,0,0,6,0,9,11,10,12,8,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step11819 : Forces 15 137 12 [1,3,0,0,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step21851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21852⟩, step21853⟩, step21854⟩, True.intro⟩, step21855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step21856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11820 : Forces 15 137 12 [1,3,0,0,0,6,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5208 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step11814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11815⟩, step11816⟩, step11817⟩, True.intro⟩, step11818⟩, True.intro⟩, step11819⟩, True.intro⟩, step11820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5209 : Forces 15 137 11 [1,3,0,0,0,6,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 10003 [(95,p 0x75d35282e51cc4d134618830c2),(191,p 0x75d31282a49cc4cf34618830c2),(333,p 0x6d729282641cc3cd24418820c2),(333,p 0x5d729282641cc3cd24418820c2),(858,p 0x5d325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2369 : Forces 15 137 10 [1,3,0,0,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step5202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5203⟩, step5204⟩, step5205⟩, True.intro⟩, step5206⟩, True.intro⟩, step5207⟩, step5208⟩, step5209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5210 : Forces 15 137 11 [1,3,0,0,0,6,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa49cc44f34518828c2),(2,p 0x1d5cb524aa641cc3cd24418820c2),(2,p 0x1754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step5211 : Forces 15 137 11 [1,3,10,0,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

end Pure15L137
