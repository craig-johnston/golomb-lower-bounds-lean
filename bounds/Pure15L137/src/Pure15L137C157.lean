import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5594 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5595 : Forces 15 137 11 [1,3,10,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step12780 : Forces 15 137 12 [1,3,0,10,0,8,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e622394834518828c2),(2,p 0xeaeb94941320e61e314824418820c2),(2,p 0x2eaaa4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12781 : Forces 15 137 12 [1,3,11,10,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step12782 : Forces 15 137 12 [1,3,0,10,11,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 9997 [(278,p 0x75d74c4a0a92730939441c834618830c2),(555,p 0x75d64b4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step12783 : Forces 15 137 12 [1,3,0,10,0,8,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x75954a4a0524e252622394824418820c2),(834,p 0x3acaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step23070 : Forces 15 137 13 [1,3,0,10,0,8,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step23071 : Forces 15 137 13 [1,3,12,10,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23072 : Forces 15 137 13 [1,3,0,10,12,8,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10003 [(370,p 0x3ae9ca48c520a94730939441c834618830c2),(186,p 0x3ae98a48b520a94730939441c834618830c2),(555,p 0xeae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step23073 : Forces 15 137 13 [1,3,0,10,0,8,12,6,11,0,0,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a)] ?_
  decide +kernel

theorem step31629 : Forces 15 137 14 [1,3,0,10,0,8,0,6,11,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31630 : Forces 15 137 14 [1,3,13,10,0,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31631 : Forces 15 137 14 [1,3,0,10,13,8,0,6,11,12,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step31632 : Forces 15 137 14 [1,3,0,10,0,8,13,6,11,12,0,9,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a86ad22d6826414834618830c2),(1000,p 0x1d316a1e314824418820c2)] ?_
  decide +kernel

theorem step31633 : Forces 15 137 14 [1,3,0,10,0,8,0,6,11,12,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step23074 : Forces 15 137 13 [1,3,0,10,0,8,0,6,11,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step31629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31630⟩, True.intro⟩, step31631⟩, True.intro⟩, step31632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23075 : Forces 15 137 13 [1,3,0,10,0,8,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12784 : Forces 15 137 12 [1,3,0,10,0,8,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23071⟩, True.intro⟩, step23072⟩, True.intro⟩, step23073⟩, True.intro⟩, True.intro⟩, step23074⟩, step23075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23076 : Forces 15 137 13 [1,3,0,10,0,8,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23077 : Forces 15 137 13 [1,3,12,10,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23078 : Forces 15 137 13 [1,3,0,10,12,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23079 : Forces 15 137 13 [1,3,0,10,0,8,12,6,0,11,0,9,5,2] [] Required := by
  refine priced 10002 [(476,p 0x3a72d464b4a0524e29262241482c518828c2),(953,p 0x1d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step31634 : Forces 15 137 14 [1,3,0,10,0,8,0,6,12,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31635 : Forces 15 137 14 [1,3,13,10,0,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31636 : Forces 15 137 14 [1,3,0,10,13,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step39418 : Forces 15 137 16 [1,3,0,10,0,8,13,6,12,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39419 : Forces 15 137 16 [1,3,15,10,0,8,13,6,12,11,0,9,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step39420 : Forces 15 137 16 [1,3,0,10,15,8,13,6,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step39421 : Forces 15 137 16 [1,3,0,10,0,8,13,6,12,11,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step36691 : Forces 15 137 15 [1,3,0,10,0,8,13,6,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step39418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39419⟩, True.intro⟩, step39420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31637 : Forces 15 137 14 [1,3,0,10,0,8,13,6,12,11,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36691
  decide +kernel

theorem step31638 : Forces 15 137 14 [1,3,0,10,0,8,0,6,12,11,13,9,5,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step23080 : Forces 15 137 13 [1,3,0,10,0,8,0,6,12,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step31634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31635⟩, True.intro⟩, step31636⟩, True.intro⟩, step31637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23081 : Forces 15 137 13 [1,3,0,10,0,8,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12785 : Forces 15 137 12 [1,3,0,10,0,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step23076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23077⟩, True.intro⟩, step23078⟩, True.intro⟩, step23079⟩, True.intro⟩, step23080⟩, True.intro⟩, step23081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12786 : Forces 15 137 12 [1,3,0,10,0,8,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 16 [(1,p 0x3ac96941524e622394834518828c2),(1,p 0x32a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step5596 : Forces 15 137 11 [1,3,0,10,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12781⟩, True.intro⟩, step12782⟩, True.intro⟩, step12783⟩, True.intro⟩, step12784⟩, step12785⟩, step12786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12787 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12788 : Forces 15 137 12 [1,3,11,0,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step12789 : Forces 15 137 12 [1,3,0,11,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine priced 9997 [(278,p 0x75d74c4a0a92730939441c834618830c2),(555,p 0x75d64b4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step12790 : Forces 15 137 12 [1,3,0,0,10,8,11,6,0,0,0,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x3aeae5250292712930f2c518828c2),(2,p 0x1d5d5292812938d24318818c2),(1,p 0xbaa992940b1c318818c2)] ?_
  decide +kernel

theorem step23082 : Forces 15 137 13 [1,3,0,0,10,8,0,6,11,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e610728f34518828c2),(2,p 0x7572d4914a41320e60e728d24418820c2),(2,p 0x1754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23083 : Forces 15 137 13 [1,3,12,0,10,8,0,6,11,0,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23084 : Forces 15 137 13 [1,3,0,12,10,8,0,6,11,0,0,9,5,2] [] Required := by
  refine priced 10003 [(513,p 0x3ae9ca48c520a94730939441c834618830c2),(513,p 0x1d5ca52452904c839839ca24418820c2),(256,p 0x5ca52839ce1c318818c2)] ?_
  decide +kernel

theorem step23085 : Forces 15 137 13 [1,3,0,0,10,8,12,6,11,0,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step23086 : Forces 15 137 13 [1,3,0,0,10,8,0,6,11,12,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23087 : Forces 15 137 13 [1,3,0,0,10,8,0,6,11,0,12,9,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1d394918a41524e612729134618830c2),(1111,p 0x54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step12791 : Forces 15 137 12 [1,3,0,0,10,8,0,6,11,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step23082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23083⟩, step23084⟩, True.intro⟩, True.intro⟩, step23085⟩, True.intro⟩, True.intro⟩, step23086⟩, step23087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23088 : Forces 15 137 13 [1,3,0,0,10,8,0,6,0,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23089 : Forces 15 137 13 [1,3,12,0,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step23090 : Forces 15 137 13 [1,3,0,12,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine priced 82 [(2,p 0x3a72d474c4a0a94730939441c834618830c2),(3,p 0x3a72d464b4a0a94730839441c834618830c2),(1,p 0x3a72d464b4a0a92730839439c834618830c2),(1,p 0x3a72d45cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step23091 : Forces 15 137 13 [1,3,0,0,10,8,12,6,0,11,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step23092 : Forces 15 137 13 [1,3,0,0,10,8,0,6,12,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step23093 : Forces 15 137 13 [1,3,0,0,10,8,0,6,0,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12792 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step23088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23089⟩, step23090⟩, True.intro⟩, True.intro⟩, step23091⟩, True.intro⟩, step23092⟩, True.intro⟩, step23093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12793 : Forces 15 137 12 [1,3,0,0,10,8,0,6,0,0,11,9,5,2] [] Required := by
  refine priced 10006 [(556,p 0x3ae98941524e612729134618830c2),(1111,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step5597 : Forces 15 137 11 [1,3,0,0,10,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step12787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12788⟩, step12789⟩, True.intro⟩, True.intro⟩, step12790⟩, True.intro⟩, step12791⟩, step12792⟩, step12793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5598 : Forces 15 137 11 [1,3,0,0,0,8,10,6,0,0,0,9,5,2] [] Required := by
  refine collision 6 8 11 14 16 ?_
  decide +kernel

theorem step5599 : Forces 15 137 11 [1,3,0,0,0,8,0,6,10,0,0,9,5,2] [] Required := by
  refine collision 7 9 11 14 16 ?_
  decide +kernel

theorem step12794 : Forces 15 137 12 [1,3,0,0,0,8,0,6,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step12795 : Forces 15 137 12 [1,3,11,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 13 14 ?_
  decide +kernel

theorem step23094 : Forces 15 137 13 [1,3,0,11,0,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step23095 : Forces 15 137 13 [1,3,12,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31639 : Forces 15 137 14 [1,3,0,11,12,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31640 : Forces 15 137 14 [1,3,13,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31641 : Forces 15 137 14 [1,3,0,11,12,8,13,6,0,10,0,9,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cb5192d2814938a4984a4a34618830c2),(454,p 0x74e5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step31642 : Forces 15 137 14 [1,3,0,11,12,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step31643 : Forces 15 137 14 [1,3,0,11,12,8,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step23096 : Forces 15 137 13 [1,3,0,11,12,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31641⟩, True.intro⟩, step31642⟩, True.intro⟩, step31643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31644 : Forces 15 137 14 [1,3,0,11,0,8,12,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step31645 : Forces 15 137 14 [1,3,13,11,0,8,12,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31646 : Forces 15 137 14 [1,3,0,11,13,8,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cb5192d2814938a4984a4a34618830c2),(1,p 0xe9cb5192d2814938a4984a4a34518828c2),(2,p 0x3a62d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step31647 : Forces 15 137 14 [1,3,0,11,0,8,12,6,13,10,0,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1d316a22314824418820c2)] ?_
  decide +kernel

theorem step31648 : Forces 15 137 14 [1,3,0,11,0,8,12,6,0,10,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step23097 : Forces 15 137 13 [1,3,0,11,0,8,12,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31645⟩, True.intro⟩, step31646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31647⟩, True.intro⟩, step31648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31649 : Forces 15 137 14 [1,3,0,11,0,8,0,6,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31650 : Forces 15 137 14 [1,3,13,11,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step39422 : Forces 15 137 16 [1,3,0,11,13,8,0,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1d396a18b48b5a0a92730839439c834518828c2),(2,p 0x74b5a85ad24c839839ca24418820c2),(2,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step39423 : Forces 15 137 16 [1,3,15,11,13,8,0,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step39424 : Forces 15 137 16 [1,3,0,11,13,8,15,6,12,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step39425 : Forces 15 137 16 [1,3,0,11,13,8,0,6,12,10,15,9,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step36692 : Forces 15 137 15 [1,3,0,11,13,8,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31651 : Forces 15 137 14 [1,3,0,11,13,8,0,6,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36692
  decide +kernel

theorem step39426 : Forces 15 137 16 [1,3,0,11,0,8,13,6,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step39427 : Forces 15 137 16 [1,3,15,11,0,8,13,6,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step42258 : Forces 15 137 18 [1,3,0,11,15,8,13,6,12,10,0,9,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42259 : Forces 15 137 18 [1,3,17,11,15,8,13,6,12,10,0,9,5,2] [] Required := by
  refine collision 2 4 7 10 28 ?_
  decide +kernel

theorem step42260 : Forces 15 137 18 [1,3,0,11,15,8,13,6,12,10,17,9,5,2] [] Required := by
  refine collision 6 9 10 13 31 ?_
  decide +kernel

theorem step41187 : Forces 15 137 17 [1,3,0,11,15,8,13,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step42258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39428 : Forces 15 137 16 [1,3,0,11,15,8,13,6,12,10,0,9,5,2] [] Required := by
  refine advance 11 14 ?_ step41187
  decide +kernel

theorem step39429 : Forces 15 137 16 [1,3,0,11,0,8,13,6,12,10,15,9,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step36693 : Forces 15 137 15 [1,3,0,11,0,8,13,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step39426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39427⟩, True.intro⟩, step39428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31652 : Forces 15 137 14 [1,3,0,11,0,8,13,6,12,10,0,9,5,2] [] Required := by
  refine advance 11 13 ?_ step36693
  decide +kernel

theorem step31653 : Forces 15 137 14 [1,3,0,11,0,8,0,6,12,10,13,9,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step23098 : Forces 15 137 13 [1,3,0,11,0,8,0,6,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31650⟩, True.intro⟩, step31651⟩, True.intro⟩, step31652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23099 : Forces 15 137 13 [1,3,0,11,0,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step12796 : Forces 15 137 12 [1,3,0,11,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step23094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23095⟩, True.intro⟩, step23096⟩, True.intro⟩, step23097⟩, True.intro⟩, step23098⟩, True.intro⟩, step23099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23100 : Forces 15 137 13 [1,3,0,0,11,8,0,6,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step23101 : Forces 15 137 13 [1,3,12,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31654 : Forces 15 137 14 [1,3,0,12,11,8,0,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0a92730839439c834518828c2),(2,p 0x1d2d6a2e52504c839839ca24418820c2),(2,p 0x16b59525282239cc1c318818c2)] ?_
  decide +kernel

theorem step31655 : Forces 15 137 14 [1,3,13,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31656 : Forces 15 137 14 [1,3,0,12,11,8,13,6,0,10,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step31657 : Forces 15 137 14 [1,3,0,12,11,8,0,6,13,10,0,9,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step31658 : Forces 15 137 14 [1,3,0,12,11,8,0,6,0,10,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step23102 : Forces 15 137 13 [1,3,0,12,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31656⟩, True.intro⟩, step31657⟩, True.intro⟩, step31658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31659 : Forces 15 137 14 [1,3,0,0,11,8,12,6,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d396a325a50292712930f34518828c2),(2,p 0xe96b517292812938d24418820c2),(2,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step31660 : Forces 15 137 14 [1,3,13,0,11,8,12,6,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31661 : Forces 15 137 14 [1,3,0,13,11,8,12,6,0,10,0,9,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cb5192d2814938a4984a4a34618830c2),(1,p 0xe9cb5192d2814938a4984a4a34518828c2),(2,p 0x3a62d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step31662 : Forces 15 137 14 [1,3,0,0,11,8,12,6,13,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step31663 : Forces 15 137 14 [1,3,0,0,11,8,12,6,0,10,13,9,5,2] [] Required := by
  refine collision 4 8 9 13 37 ?_
  decide +kernel

theorem step23103 : Forces 15 137 13 [1,3,0,0,11,8,12,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31660⟩, step31661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31662⟩, True.intro⟩, step31663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23104 : Forces 15 137 13 [1,3,0,0,11,8,0,6,12,10,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23105 : Forces 15 137 13 [1,3,0,0,11,8,0,6,0,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step12797 : Forces 15 137 12 [1,3,0,0,11,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step23100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23101⟩, step23102⟩, True.intro⟩, True.intro⟩, step23103⟩, True.intro⟩, step23104⟩, True.intro⟩, step23105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12798 : Forces 15 137 12 [1,3,0,0,0,8,11,6,0,10,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x74c5a8a94940a49c4a4c44d24418820c2),(834,p 0x3a62d454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step23106 : Forces 15 137 13 [1,3,0,0,0,8,0,6,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23107 : Forces 15 137 13 [1,3,12,0,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step31664 : Forces 15 137 14 [1,3,0,12,0,8,0,6,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step31665 : Forces 15 137 14 [1,3,13,12,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step31666 : Forces 15 137 14 [1,3,0,12,13,8,0,6,11,10,0,9,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31667 : Forces 15 137 14 [1,3,0,12,0,8,13,6,11,10,0,9,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step31668 : Forces 15 137 14 [1,3,0,12,0,8,0,6,11,10,13,9,5,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step23108 : Forces 15 137 13 [1,3,0,12,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step31664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31665⟩, True.intro⟩, step31666⟩, True.intro⟩, step31667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23109 : Forces 15 137 13 [1,3,0,0,12,8,0,6,11,10,0,9,5,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e612729134618830c2),(333,p 0xb5ac88e73091c318818c2),(333,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23110 : Forces 15 137 13 [1,3,0,0,0,8,12,6,11,10,0,9,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step23111 : Forces 15 137 13 [1,3,0,0,0,8,0,6,11,10,12,9,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step12799 : Forces 15 137 12 [1,3,0,0,0,8,0,6,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step23106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23107⟩, step23108⟩, step23109⟩, True.intro⟩, step23110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12800 : Forces 15 137 12 [1,3,0,0,0,8,0,6,0,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step5600 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step12794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12795⟩, step12796⟩, step12797⟩, True.intro⟩, step12798⟩, True.intro⟩, step12799⟩, True.intro⟩, step12800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5601 : Forces 15 137 11 [1,3,0,0,0,8,0,6,0,0,10,9,5,2] [] Required := by
  refine priced 10003 [(95,p 0x75d35282e51cc4d134618830c2),(191,p 0x75d31282a49cc4cf34618830c2),(333,p 0x6d729282641cc3cd24418820c2),(333,p 0x5d729282641cc3cd24418820c2),(858,p 0x5d325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step2462 : Forces 15 137 10 [1,3,0,0,0,8,0,6,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step5594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5595⟩, step5596⟩, step5597⟩, True.intro⟩, step5598⟩, True.intro⟩, step5599⟩, step5600⟩, step5601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1494 : Forces 15 137 9 [1,3,0,0,0,0,8,6,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x75d7572d2814939344f2c518828c2),(357,p 0x75d657292814939344d2c418820c2),(358,p 0x3abaa992940f2c91c318818c2)] ?_
  decide +kernel

theorem step2463 : Forces 15 137 10 [1,3,0,0,0,0,0,6,8,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c5245a9055344f34518828c2),(2,p 0x75d5cb52452904d13cd24418820c2),(2,p 0x3abaa529244f3491c318818c2)] ?_
  decide +kernel

theorem step2464 : Forces 15 137 10 [1,3,9,0,0,0,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3aeb25a922d482699e68a41852082902),(1,p 0x3acae529229482689a58841842082102),(2,p 0x657294a226962108),(3,p 0x657294a1a294a)] ?_
  decide +kernel

theorem step5602 : Forces 15 137 11 [1,3,0,9,0,0,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a9a2394834518828c2),(2,p 0x3aeae5a9229482689e314824418820c2),(2,p 0x75754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step5603 : Forces 15 137 11 [1,3,10,9,0,0,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step12801 : Forces 15 137 12 [1,3,0,9,10,0,0,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c8314398834518828c2),(2,p 0x1d7572d4914a413447314318824418820c2),(2,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step12802 : Forces 15 137 12 [1,3,11,9,10,0,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step12803 : Forces 15 137 12 [1,3,0,9,10,11,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xebae98a48b520a92730939441c834618830c2),(454,p 0xebae98a48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step12804 : Forces 15 137 12 [1,3,0,9,10,0,11,6,8,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step12805 : Forces 15 137 12 [1,3,0,9,10,0,0,6,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step12806 : Forces 15 137 12 [1,3,0,9,10,0,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 10006 [(152,p 0xe9cc59d394918a4154c9314418834618830c2),(303,p 0xe9cc59d314916a4154c831439882c518828c2),(303,p 0xe9cc59b2d4916a4134c831439882c518828c2),(303,p 0xe9cc5992d4916a4134c831431882c518828c2)] ?_
  decide +kernel

theorem step23112 : Forces 15 137 13 [1,3,0,9,10,0,0,6,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23113 : Forces 15 137 13 [1,3,12,9,10,0,0,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23114 : Forces 15 137 13 [1,3,0,9,10,12,0,6,8,0,0,11,5,2] [] Required := by
  refine priced 12 [(1,p 0x3ae9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step23115 : Forces 15 137 13 [1,3,0,9,10,0,12,6,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step23116 : Forces 15 137 13 [1,3,0,9,10,0,0,6,8,12,0,11,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d439691ab417549314418834618830c2),(1,p 0x3a72d4396918b415549314418834618830c2),(3,p 0x2d6b22318c1c318818c2)] ?_
  decide +kernel

theorem step23117 : Forces 15 137 13 [1,3,0,9,10,0,0,6,8,0,12,11,5,2] [] Required := by
  refine priced 9996 [(222,p 0x1d39491ca417549314498834618830c2),(222,p 0x1d314916a4154c831439882c518828c2),(889,p 0x17294914a413446314318824418820c2)] ?_
  decide +kernel

theorem step12807 : Forces 15 137 12 [1,3,0,9,10,0,0,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step23112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23113⟩, True.intro⟩, True.intro⟩, step23114⟩, step23115⟩, True.intro⟩, True.intro⟩, step23116⟩, step23117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5604 : Forces 15 137 11 [1,3,0,9,10,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12802⟩, True.intro⟩, True.intro⟩, step12803⟩, step12804⟩, True.intro⟩, True.intro⟩, step12805⟩, step12806⟩, step12807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5605 : Forces 15 137 11 [1,3,0,9,0,10,0,6,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(238,p 0x1d75d394918a41728e626414834618830c2),(159,p 0x1d75d394918a41528e626414834618830c2),(79,p 0x1d75d314916a41528e626414834618830c2),(595,p 0x1d757294914a41320e61a314824418820c2),(119,p 0x1d657294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step5606 : Forces 15 137 11 [1,3,0,9,0,0,10,6,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(159,p 0x1d75d314916a40a51c9a239482c518828c2),(635,p 0x1d75b2d4916a40a51c9a239482c518828c2),(317,p 0x1d7572d4914a40a51c99e314824418820c2),(159,p 0xeb6b94a48a52089a294824418820c2)] ?_
  decide +kernel

theorem step5607 : Forces 15 137 11 [1,3,0,9,0,0,0,6,8,10,0,0,5,2] [] Required := by
  refine priced 10002 [(250,p 0x1d74e5a872d239682eaaa494834618830c2),(83,p 0x1d74e5a872d239682eaa6414834618830c2),(167,p 0x1d74e5a872d231682aaa6414834618830c2),(667,p 0x7592d6a2679a294824418820c2)] ?_
  decide +kernel

theorem step5608 : Forces 15 137 11 [1,3,0,9,0,0,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 9996 [(111,p 0x1d398b3a729239482eaa6414834618830c2),(111,p 0x1d398b3a729231482eaa6414834618830c2),(222,p 0x1d398b325a922d482a9a231482c518828c2),(445,p 0x1d398b2e5a9229482689e314824418820c2),(444,p 0x1d398b2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step12808 : Forces 15 137 12 [1,3,0,9,0,0,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a9a2394834518828c2),(2,p 0xeae5a9229482689e314824418820c2),(2,p 0x1754a52489e314a1c318818c2)] ?_
  decide +kernel

theorem step12809 : Forces 15 137 12 [1,3,11,9,0,0,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step23118 : Forces 15 137 13 [1,3,0,9,11,0,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step23119 : Forces 15 137 13 [1,3,12,9,11,0,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step31669 : Forces 15 137 14 [1,3,0,9,11,12,0,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520a92730839439c834518828c2),(2,p 0x1d5cb52452904c839839ca24418820c2),(2,p 0x5d529492239cc1c318818c2)] ?_
  decide +kernel

theorem step31670 : Forces 15 137 14 [1,3,13,9,11,12,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31671 : Forces 15 137 14 [1,3,0,9,11,12,13,6,8,0,0,10,5,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a40a51c528c34618830c2),(833,p 0x1d5ca524529024418820c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step31672 : Forces 15 137 14 [1,3,0,9,11,12,0,6,8,13,0,10,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step31673 : Forces 15 137 14 [1,3,0,9,11,12,0,6,8,0,13,10,5,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step23120 : Forces 15 137 13 [1,3,0,9,11,12,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step31669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31671⟩, True.intro⟩, True.intro⟩, step31672⟩, step31673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31674 : Forces 15 137 14 [1,3,0,9,11,0,12,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step31675 : Forces 15 137 14 [1,3,13,9,11,0,12,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31676 : Forces 15 137 14 [1,3,0,9,11,13,12,6,8,0,0,10,5,2] [] Required := by
  refine priced 10004 [(417,p 0x75d394918a40a51c528c34618830c2),(833,p 0x1d5ca524529024418820c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step31677 : Forces 15 137 14 [1,3,0,9,11,0,12,6,8,13,0,10,5,2] [] Required := by
  refine priced 9999 [(952,p 0xe9cb50b5a45ad04c831439882c518828c2),(477,p 0xb5ac318c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step31678 : Forces 15 137 14 [1,3,0,9,11,0,12,6,8,0,13,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0xe98a48b520528e4c831439882c518828c2),(953,p 0x5cb5245290447314318824418820c2)] ?_
  decide +kernel

theorem step23121 : Forces 15 137 13 [1,3,0,9,11,0,12,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step31674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31675⟩, True.intro⟩, True.intro⟩, step31676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31677⟩, step31678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23122 : Forces 15 137 13 [1,3,0,9,11,0,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step23123 : Forces 15 137 13 [1,3,0,9,11,0,0,6,8,0,12,10,5,2] [] Required := by
  refine priced 9996 [(222,p 0x1d39491ca417549314498834618830c2),(222,p 0x1d314916a4154c831439882c518828c2),(889,p 0x17294914a413446314318824418820c2)] ?_
  decide +kernel

theorem step12810 : Forces 15 137 12 [1,3,0,9,11,0,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23119⟩, True.intro⟩, True.intro⟩, step23120⟩, step23121⟩, True.intro⟩, True.intro⟩, step23122⟩, step23123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23124 : Forces 15 137 13 [1,3,0,9,0,11,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step23125 : Forces 15 137 13 [1,3,12,9,0,11,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23126 : Forces 15 137 13 [1,3,0,9,12,11,0,6,8,0,0,10,5,2] [] Required := by
  refine priced 84 [(4,p 0x3ae9ca48c520a94730939441c834618830c2),(1,p 0x1d5ca52452904c939839ca24418820c2),(3,p 0xeae529229482641cc24418820c2),(2,p 0xdae529229482641cc24418820c2)] ?_
  decide +kernel

theorem step23127 : Forces 15 137 13 [1,3,0,9,0,11,12,6,8,0,0,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a)] ?_
  decide +kernel

theorem step23128 : Forces 15 137 13 [1,3,0,9,0,11,0,6,8,12,0,10,5,2] [] Required := by
  refine priced 10002 [(185,p 0x3a72d439691cb41728e626414834618830c2),(278,p 0x3a72d4396918b41528e626414834618830c2),(741,p 0xd96b51320e61a314824418820c2),(92,p 0x739c294a)] ?_
  decide +kernel

theorem step23129 : Forces 15 137 13 [1,3,0,9,0,11,0,6,8,0,12,10,5,2] [] Required := by
  refine priced 10004 [(167,p 0x1d39491ca41728e626414834618830c2),(333,p 0x192d4914a41320e61e314824418820c2),(667,p 0x172d4914a41320e61e314824418820c2),(333,p 0x172d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step12811 : Forces 15 137 12 [1,3,0,9,0,11,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23125⟩, True.intro⟩, step23126⟩, True.intro⟩, step23127⟩, True.intro⟩, True.intro⟩, step23128⟩, step23129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12812 : Forces 15 137 12 [1,3,0,9,0,0,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step23130 : Forces 15 137 13 [1,3,0,9,0,0,0,6,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a9a2394834518828c2),(2,p 0x3a5ad42d692689e314824418820c2),(2,p 0xb5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step23131 : Forces 15 137 13 [1,3,12,9,0,0,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23132 : Forces 15 137 13 [1,3,0,9,12,0,0,6,8,11,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d439691ab417549314418834618830c2),(1,p 0x3a72d4396918b415549314418834618830c2),(3,p 0x2d6b22318c1c318818c2)] ?_
  decide +kernel

theorem step23133 : Forces 15 137 13 [1,3,0,9,0,12,0,6,8,11,0,10,5,2] [] Required := by
  refine priced 10002 [(185,p 0x3a72d439691cb41728e626414834618830c2),(278,p 0x3a72d4396918b41528e626414834618830c2),(741,p 0xd96b51320e61a314824418820c2),(92,p 0x739c294a)] ?_
  decide +kernel

theorem step23134 : Forces 15 137 13 [1,3,0,9,0,0,12,6,8,11,0,10,5,2] [] Required := by
  refine priced 9999 [(337,p 0x3a72d439691cb40b59caaa494834618830c2),(129,p 0x3a72d439691cb40b59caa6414834518828c2),(518,p 0x64b5a889a294824418820c2),(519,p 0xb5ac69629481c318818c2)] ?_
  decide +kernel

theorem step23135 : Forces 15 137 13 [1,3,0,9,0,0,0,6,8,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step12813 : Forces 15 137 12 [1,3,0,9,0,0,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step23130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23131⟩, True.intro⟩, step23132⟩, step23133⟩, step23134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12814 : Forces 15 137 12 [1,3,0,9,0,0,0,6,8,0,11,10,5,2] [] Required := by
  refine priced 9996 [(123,p 0x3a729239482eaa6414834618830c2),(124,p 0x3a62922d482a9a231482c518828c2),(247,p 0x325a9229482689e314824418820c2),(741,p 0x2e5a9229482689e314824418820c2),(246,p 0x2e5a9229482689a314824418820c2)] ?_
  decide +kernel

theorem step5609 : Forces 15 137 11 [1,3,0,9,0,0,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12809⟩, True.intro⟩, step12810⟩, step12811⟩, step12812⟩, True.intro⟩, True.intro⟩, step12813⟩, step12814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2465 : Forces 15 137 10 [1,3,0,9,0,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5603⟩, True.intro⟩, step5604⟩, step5605⟩, step5606⟩, True.intro⟩, True.intro⟩, step5607⟩, step5608⟩, step5609⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
