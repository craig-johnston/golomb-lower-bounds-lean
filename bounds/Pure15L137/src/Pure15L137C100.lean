import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2310 : Forces 15 137 10 [1,3,0,0,8,6,0,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595d524e610728f34518828c2),(2,p 0x75d5d755320e60e728d24418820c2),(2,p 0x3abaaaa688e73091c318818c2)] ?_
  decide +kernel

theorem step2311 : Forces 15 137 10 [1,3,9,0,8,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(253,p 0x3aebacaea92730939478c41862083102),(253,p 0x3aebacaa992730839478c41862083102),(253,p 0x3aebabaa992730839478c41862083102),(127,p 0x1d5d55534473982108),(2279,p 0x32baa9a239ce)] ?_
  decide +kernel

theorem step2312 : Forces 15 137 10 [1,3,0,9,8,6,0,0,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(189,p 0x3aebacaea92730939441c83c618830c2),(566,p 0x3aebacaea92730839439c834518828c2),(188,p 0x3aebabaaa92730839439c834518828c2)] ?_
  decide +kernel

theorem step2313 : Forces 15 137 10 [1,3,0,0,8,6,9,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(192,p 0x3aebaeae5a0e29061282913c718838c2),(193,p 0x3aebacae520e250612829134618830c2),(192,p 0x3aebacae520e250612828f34518828c2),(961,p 0xeb2baa990838b1c318818c2)] ?_
  decide +kernel

theorem step4890 : Forces 15 137 11 [1,3,0,0,8,6,0,9,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e610728f34518828c2),(2,p 0x3aeaeb94941320e60e728d24418820c2),(2,p 0x1d5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step4891 : Forces 15 137 11 [1,3,10,0,8,6,0,9,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step4892 : Forces 15 137 11 [1,3,0,10,8,6,0,9,0,0,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1d75d64b4a0a92730939441c834618830c2),(2,p 0x1d75d64b4a0a92730839439c834518828c2),(1,p 0x1d75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step4893 : Forces 15 137 11 [1,3,0,0,8,6,10,9,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1d75d64b4a0524e292612929134618830c2),(555,p 0x1d75d5cb4a0524e252612928f2c518828c2),(278,p 0x3acaea9294091c318818c2),(278,p 0xeb2a9294891c318818c2)] ?_
  decide +kernel

theorem step10911 : Forces 15 137 12 [1,3,0,0,8,6,0,9,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step10912 : Forces 15 137 12 [1,3,11,0,8,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step10913 : Forces 15 137 12 [1,3,0,11,8,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step10914 : Forces 15 137 12 [1,3,0,0,8,6,11,9,10,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step10915 : Forces 15 137 12 [1,3,0,0,8,6,0,9,10,11,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step20494 : Forces 15 137 13 [1,3,0,0,8,6,0,9,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20495 : Forces 15 137 13 [1,3,12,0,8,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62ce98a48b520a92730939478c41862083102),(370,p 0x398c14a50739c2108),(1482,p 0x18c60a52839ce)] ?_
  decide +kernel

theorem step20496 : Forces 15 137 13 [1,3,0,12,8,6,0,9,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step20497 : Forces 15 137 13 [1,3,0,0,8,6,12,9,10,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step20498 : Forces 15 137 13 [1,3,0,0,8,6,0,9,10,12,11,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20499 : Forces 15 137 13 [1,3,0,0,8,6,0,9,10,0,11,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10916 : Forces 15 137 12 [1,3,0,0,8,6,0,9,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step20494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20495⟩, step20496⟩, True.intro⟩, True.intro⟩, step20497⟩, True.intro⟩, True.intro⟩, step20498⟩, True.intro⟩, step20499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10917 : Forces 15 137 12 [1,3,0,0,8,6,0,9,10,0,0,11,5,2] [] Required := by
  refine priced 9997 [(347,p 0x75d394918a41528e612729134618830c2),(70,p 0x75d354916a41528e612729134618830c2),(277,p 0x75d354916a41524e612728f34618830c2),(417,p 0x64a52888e73091c318818c2),(139,p 0x5ca52878e73091c318818c2)] ?_
  decide +kernel

theorem step4894 : Forces 15 137 11 [1,3,0,0,8,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10912⟩, step10913⟩, True.intro⟩, True.intro⟩, step10914⟩, True.intro⟩, True.intro⟩, step10915⟩, step10916⟩, step10917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10918 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10919 : Forces 15 137 12 [1,3,11,0,8,6,0,9,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step10920 : Forces 15 137 12 [1,3,0,11,8,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10921 : Forces 15 137 12 [1,3,0,0,8,6,11,9,0,10,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step10922 : Forces 15 137 12 [1,3,0,0,8,6,0,9,11,10,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step20500 : Forces 15 137 13 [1,3,0,0,8,6,0,9,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20501 : Forces 15 137 13 [1,3,12,0,8,6,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x74e62c731464b4a0a92730939478c41862083102),(454,p 0x74e62c73145cb4a0992730839468a41852082902),(1364,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step20502 : Forces 15 137 13 [1,3,0,12,8,6,0,9,0,10,11,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0x74e62c731464b4a0a92730839439c834518828c2),(434,p 0x1cc61525282239cc1c318818c2)] ?_
  decide +kernel

theorem step20503 : Forces 15 137 13 [1,3,0,0,8,6,12,9,0,10,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step20504 : Forces 15 137 13 [1,3,0,0,8,6,0,9,12,10,11,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step20505 : Forces 15 137 13 [1,3,0,0,8,6,0,9,0,10,11,12,5,2] [] Required := by
  refine priced 9998 [(68,p 0xe9c941728e614729134618830c2),(205,p 0xe98941524e612728f34618830c2),(887,p 0xb94941320e610728d2c418820c2),(171,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10923 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step20500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20501⟩, step20502⟩, True.intro⟩, True.intro⟩, step20503⟩, True.intro⟩, step20504⟩, True.intro⟩, True.intro⟩, step20505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20506 : Forces 15 137 13 [1,3,0,0,8,6,0,9,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20507 : Forces 15 137 13 [1,3,12,0,8,6,0,9,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20508 : Forces 15 137 13 [1,3,0,12,8,6,0,9,0,10,0,11,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d464b4a0a94730939441c834618830c2),(2,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20509 : Forces 15 137 13 [1,3,0,0,8,6,12,9,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step20510 : Forces 15 137 13 [1,3,0,0,8,6,0,9,12,10,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20511 : Forces 15 137 13 [1,3,0,0,8,6,0,9,0,10,12,11,5,2] [] Required := by
  refine priced 9998 [(68,p 0xe9c941728e614729134618830c2),(205,p 0xe98941524e612728f34618830c2),(887,p 0xb94941320e610728d2c418820c2),(171,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10924 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20507⟩, step20508⟩, True.intro⟩, True.intro⟩, step20509⟩, True.intro⟩, step20510⟩, True.intro⟩, step20511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4895 : Forces 15 137 11 [1,3,0,0,8,6,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10919⟩, step10920⟩, True.intro⟩, True.intro⟩, step10921⟩, True.intro⟩, step10922⟩, True.intro⟩, step10923⟩, step10924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10925 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10926 : Forces 15 137 12 [1,3,11,0,8,6,0,9,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step10927 : Forces 15 137 12 [1,3,0,11,8,6,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10928 : Forces 15 137 12 [1,3,0,0,8,6,11,9,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step20512 : Forces 15 137 13 [1,3,0,0,8,6,0,9,11,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20513 : Forces 15 137 13 [1,3,12,0,8,6,0,9,11,0,10,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62ce98a48b520a92730939478c41862083102),(370,p 0x398c14a50739c2108),(1482,p 0x18c60a52839ce)] ?_
  decide +kernel

theorem step20514 : Forces 15 137 13 [1,3,0,12,8,6,0,9,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step20515 : Forces 15 137 13 [1,3,0,0,8,6,12,9,11,0,10,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3a731674c5245a90294714a30f34618830c2),(666,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step20516 : Forces 15 137 13 [1,3,0,0,8,6,0,9,11,12,10,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20517 : Forces 15 137 13 [1,3,0,0,8,6,0,9,11,0,10,12,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1d354916a41524e612728f34618830c2),(666,p 0xb94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step10929 : Forces 15 137 12 [1,3,0,0,8,6,0,9,11,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step20512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20513⟩, step20514⟩, True.intro⟩, True.intro⟩, step20515⟩, True.intro⟩, True.intro⟩, step20516⟩, True.intro⟩, step20517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20518 : Forces 15 137 13 [1,3,0,0,8,6,0,9,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20519 : Forces 15 137 13 [1,3,12,0,8,6,0,9,0,11,10,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x74e62c731464b4a0a92730939478c41862083102),(454,p 0x74e62c73145cb4a0992730839468a41852082902),(1364,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step20520 : Forces 15 137 13 [1,3,0,12,8,6,0,9,0,11,10,0,5,2] [] Required := by
  refine priced 10002 [(870,p 0x74e62c731464b4a0a92730839439c834518828c2),(434,p 0x1cc61525282239cc1c318818c2)] ?_
  decide +kernel

theorem step20521 : Forces 15 137 13 [1,3,0,0,8,6,12,9,0,11,10,0,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step20522 : Forces 15 137 13 [1,3,0,0,8,6,0,9,12,11,10,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step20523 : Forces 15 137 13 [1,3,0,0,8,6,0,9,0,11,10,12,5,2] [] Required := by
  refine priced 9998 [(68,p 0xe9c941728e614729134618830c2),(205,p 0xe98941524e612728f34618830c2),(887,p 0xb94941320e610728d2c418820c2),(171,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10930 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step20518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20519⟩, step20520⟩, True.intro⟩, True.intro⟩, step20521⟩, True.intro⟩, step20522⟩, True.intro⟩, True.intro⟩, step20523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10931 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,0,10,11,5,2] [] Required := by
  refine priced 10005 [(226,p 0x3ae96941524e612729134618830c2),(75,p 0x3ac96941524e612729134618830c2),(225,p 0x3ac96941524e612728f34618830c2),(76,p 0x3ac96941524e610728f34518828c2),(75,p 0x2ea92941320e60e728d1c318818c2),(902,p 0x175494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step4896 : Forces 15 137 11 [1,3,0,0,8,6,0,9,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step10925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10926⟩, step10927⟩, True.intro⟩, True.intro⟩, step10928⟩, True.intro⟩, step10929⟩, step10930⟩, True.intro⟩, step10931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10932 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10933 : Forces 15 137 12 [1,3,11,0,8,6,0,9,0,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10934 : Forces 15 137 12 [1,3,0,11,8,6,0,9,0,0,0,10,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d64b4a0a92730939441c834618830c2),(2,p 0x75d64b4a0a92730839439c834518828c2),(1,p 0x75d5ca4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10935 : Forces 15 137 12 [1,3,0,0,8,6,11,9,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step10936 : Forces 15 137 12 [1,3,0,0,8,6,0,9,11,0,0,10,5,2] [] Required := by
  refine priced 9997 [(347,p 0x75d394918a41528e612729134618830c2),(70,p 0x75d354916a41528e612729134618830c2),(277,p 0x75d354916a41524e612728f34618830c2),(417,p 0x64a52888e73091c318818c2),(139,p 0x5ca52878e73091c318818c2)] ?_
  decide +kernel

theorem step20524 : Forces 15 137 13 [1,3,0,0,8,6,0,9,0,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20525 : Forces 15 137 13 [1,3,12,0,8,6,0,9,0,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20526 : Forces 15 137 13 [1,3,0,12,8,6,0,9,0,11,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d464b4a0a94730939441c834618830c2),(2,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20527 : Forces 15 137 13 [1,3,0,0,8,6,12,9,0,11,0,10,5,2] [] Required := by
  refine priced 9999 [(238,p 0x3a72d474b4a0524e292612929134618830c2),(476,p 0x1d396a2e5250292712930f2c518828c2),(715,p 0x64b5a8a92940b1c318818c2),(238,p 0xc5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step20528 : Forces 15 137 13 [1,3,0,0,8,6,0,9,12,11,0,10,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20529 : Forces 15 137 13 [1,3,0,0,8,6,0,9,0,11,12,10,5,2] [] Required := by
  refine priced 9998 [(68,p 0xe9c941728e614729134618830c2),(205,p 0xe98941524e612728f34618830c2),(887,p 0xb94941320e610728d2c418820c2),(171,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10937 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step20524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20525⟩, step20526⟩, True.intro⟩, True.intro⟩, step20527⟩, True.intro⟩, step20528⟩, True.intro⟩, step20529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10938 : Forces 15 137 12 [1,3,0,0,8,6,0,9,0,0,11,10,5,2] [] Required := by
  refine priced 10005 [(226,p 0x3ae96941524e612729134618830c2),(75,p 0x3ac96941524e612729134618830c2),(225,p 0x3ac96941524e612728f34618830c2),(76,p 0x3ac96941524e610728f34518828c2),(75,p 0x2ea92941320e60e728d1c318818c2),(902,p 0x175494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step4897 : Forces 15 137 11 [1,3,0,0,8,6,0,9,0,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step10932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10933⟩, step10934⟩, True.intro⟩, True.intro⟩, step10935⟩, True.intro⟩, step10936⟩, step10937⟩, step10938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2314 : Forces 15 137 10 [1,3,0,0,8,6,0,9,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4891⟩, step4892⟩, True.intro⟩, True.intro⟩, step4893⟩, True.intro⟩, step4894⟩, step4895⟩, step4896⟩, step4897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2315 : Forces 15 137 10 [1,3,0,0,8,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 9999 [(312,p 0x3aeba72925d528e612728f34618830c2),(209,p 0x3aeba6a925d528e612728f34618830c2),(208,p 0x3aeba62925d524e612728f34618830c2),(104,p 0x3aeae52924d120e60e728b1c318818c2),(313,p 0x759294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step4898 : Forces 15 137 11 [1,3,0,0,8,6,0,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e610728f34518828c2),(2,p 0x3ae96b51755320e60e728d24418820c2),(2,p 0x74b5acaa688e73091c318818c2)] ?_
  decide +kernel

theorem step4899 : Forces 15 137 11 [1,3,10,0,8,6,0,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step4900 : Forces 15 137 11 [1,3,0,10,8,6,0,0,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1d74e5a8caea94730939441c83c618830c2),(606,p 0x1d74e5a8caea92730839439c834518828c2),(151,p 0x1d74e5a8caaa92730839439c834518828c2),(152,p 0x1d2d6b2a89e39cc1c318818c2)] ?_
  decide +kernel

theorem step4901 : Forces 15 137 11 [1,3,0,0,8,6,10,0,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(163,p 0x1d74e5a8eae5a0e29061482913c718838c2),(81,p 0x1d74e5a8cae520e29061282913c618830c2),(406,p 0x1d74e5a8cae520e250610828f34518828c2),(732,p 0x7592d6a2a990838b1c318818c2),(81,p 0x7572d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step10939 : Forces 15 137 12 [1,3,0,0,8,6,0,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e610728f34518828c2),(2,p 0x1d74b5a8b94941320e60e728d24418820c2),(2,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10940 : Forces 15 137 12 [1,3,11,0,8,6,0,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step10941 : Forces 15 137 12 [1,3,0,11,8,6,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10942 : Forces 15 137 12 [1,3,0,0,8,6,11,10,0,9,0,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0xeba72d464b4a0524e292612928f34618830c2),(371,p 0x75d396a2e5a50292712930f2c518828c2),(740,p 0x1d64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step10943 : Forces 15 137 12 [1,3,0,0,8,6,0,10,11,9,0,0,5,2] [] Required := by
  refine priced 10001 [(104,p 0xeba72d439691ab41728e614729134618830c2),(209,p 0xeba72d439691ab41528e612728f34618830c2),(104,p 0xeba72d4396916b41528e612728f34618830c2),(312,p 0xeba72d4316916b41524e612728f34618830c2),(417,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step10944 : Forces 15 137 12 [1,3,0,0,8,6,0,10,0,9,11,0,5,2] [] Required := by
  refine priced 10001 [(613,p 0xe9cc58e628d96941528e612728f34618830c2),(246,p 0xe9cc58e628b94941320e610728d2c418820c2),(123,p 0x3a63165494a088e73091c318818c2),(184,p 0x1cc6094a488e73091c318818c2)] ?_
  decide +kernel

theorem step20530 : Forces 15 137 13 [1,3,0,0,8,6,0,10,0,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20531 : Forces 15 137 13 [1,3,12,0,8,6,0,10,0,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20532 : Forces 15 137 13 [1,3,0,12,8,6,0,10,0,9,0,11,5,2] [] Required := by
  refine priced 33 [(1,p 0x3a72d464b4a0a94730939441c834618830c2),(2,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step20533 : Forces 15 137 13 [1,3,0,0,8,6,12,10,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step20534 : Forces 15 137 13 [1,3,0,0,8,6,0,10,12,9,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step20535 : Forces 15 137 13 [1,3,0,0,8,6,0,10,0,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10945 : Forces 15 137 12 [1,3,0,0,8,6,0,10,0,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step20530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20531⟩, step20532⟩, True.intro⟩, True.intro⟩, step20533⟩, True.intro⟩, step20534⟩, True.intro⟩, step20535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4902 : Forces 15 137 11 [1,3,0,0,8,6,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step10939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10940⟩, step10941⟩, True.intro⟩, True.intro⟩, step10942⟩, True.intro⟩, step10943⟩, True.intro⟩, step10944⟩, step10945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4903 : Forces 15 137 11 [1,3,0,0,8,6,0,0,10,9,0,0,5,2] [] Required := by
  refine priced 10006 [(240,p 0x1d74e5a872d25d528e614729134618830c2),(479,p 0x1d74e5a872d25d524e612728f34618830c2),(119,p 0xeb25ad44d11ce60e72891c318818c2),(300,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step4904 : Forces 15 137 11 [1,3,0,0,8,6,0,0,0,9,10,0,5,2] [] Required := by
  refine priced 9996 [(254,p 0x1d398b1cc51d5d528e612728f34618830c2),(593,p 0x1d398b1cc5195d524e610728f34518828c2),(170,p 0xe98c5954511ce60e72891c318818c2),(169,p 0x358c2689e39cc1c318818c2)] ?_
  decide +kernel

theorem step4905 : Forces 15 137 11 [1,3,0,0,8,6,0,0,0,9,0,10,5,2] [] Required := by
  refine priced 10002 [(476,p 0xe9cb51d5d528e612729134618830c2),(119,p 0xe9cb51d5d524e610728f34618830c2),(60,p 0xe9cb5195d524e610728f34618830c2),(297,p 0xd96b5154d11ce60e728b1c318818c2),(417,p 0xb5ac9a278e73091c318818c2)] ?_
  decide +kernel

theorem step2316 : Forces 15 137 10 [1,3,0,0,8,6,0,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step4898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4899⟩, step4900⟩, True.intro⟩, True.intro⟩, step4901⟩, step4902⟩, step4903⟩, True.intro⟩, step4904⟩, step4905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4906 : Forces 15 137 11 [1,3,0,0,8,6,0,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595d524e610728f34518828c2),(2,p 0x3a73165d755320e60e728d24418820c2),(2,p 0x398c2aaa688e73091c318818c2)] ?_
  decide +kernel

theorem step4907 : Forces 15 137 11 [1,3,10,0,8,6,0,0,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step4908 : Forces 15 137 11 [1,3,0,10,8,6,0,0,0,0,9,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x1d398b3acaea92730939441c834618830c2),(2,p 0x1d398b3acaea92730839439c834518828c2),(1,p 0x1d398b3acaa992730839439c834518828c2),(1,p 0xd6309a239ce)] ?_
  decide +kernel

theorem step4909 : Forces 15 137 11 [1,3,0,0,8,6,10,0,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d398b3acae520e250612828f34618830c2),(238,p 0x1d398b3acae520e250612828f2c518828c2),(715,p 0x74c62cbaa990838b1c318818c2)] ?_
  decide +kernel

theorem step10946 : Forces 15 137 12 [1,3,0,0,8,6,0,10,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e610728f34518828c2),(2,p 0x1d398b2eb94941320e60e728d24418820c2),(2,p 0x1cc6155494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10947 : Forces 15 137 12 [1,3,11,0,8,6,0,10,0,0,9,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step10948 : Forces 15 137 12 [1,3,0,11,8,6,0,10,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xe9cc59d64b4a0a92730939441c834618830c2),(454,p 0xe9cc59d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step10949 : Forces 15 137 12 [1,3,0,0,8,6,11,10,0,0,9,0,5,2] [] Required := by
  refine priced 10001 [(141,p 0xe9cc59d64b4a0524e252612928f34518828c2),(563,p 0xe9cc59d5cb4a0524e252612928f34518828c2),(141,p 0xe9cc59d5cb4a0524e252612928f2c518828c2),(423,p 0x1d358b2ea92940b1c318818c2),(140,p 0x318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step20536 : Forces 15 137 13 [1,3,0,0,8,6,0,10,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step20537 : Forces 15 137 13 [1,3,12,0,8,6,0,10,11,0,9,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62ce98a48b520a92730939478c41862083102),(370,p 0x398c14a50739c2108),(1482,p 0x18c60a52839ce)] ?_
  decide +kernel

theorem step20538 : Forces 15 137 13 [1,3,0,12,8,6,0,10,11,0,9,0,5,2] [] Required := by
  refine priced 10002 [(161,p 0x74e62ce98a48b520a92730939441c834618830c2),(645,p 0x74e62ce98a48b520a92730839439c834518828c2),(162,p 0x74e62cc96a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step20539 : Forces 15 137 13 [1,3,0,0,8,6,12,10,11,0,9,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0x3a731674c5245a90294714a30f34618830c2),(666,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step20540 : Forces 15 137 13 [1,3,0,0,8,6,0,10,11,12,9,0,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step20541 : Forces 15 137 13 [1,3,0,0,8,6,0,10,11,0,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step10950 : Forces 15 137 12 [1,3,0,0,8,6,0,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step20536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20537⟩, step20538⟩, True.intro⟩, True.intro⟩, step20539⟩, True.intro⟩, True.intro⟩, step20540⟩, True.intro⟩, step20541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20542 : Forces 15 137 13 [1,3,0,0,8,6,0,10,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e610728f34518828c2),(2,p 0x74e62cb94941320e60e728d24418820c2),(2,p 0x73185494a088e73091c318818c2)] ?_
  decide +kernel

theorem step20543 : Forces 15 137 13 [1,3,12,0,8,6,0,10,0,11,9,0,5,2] [] Required := by
  refine priced 10001 [(455,p 0x74e62c731464b4a0a92730939478c41862083102),(454,p 0x74e62c73145cb4a0992730839468a41852082902),(1364,p 0x18c6094a439ce)] ?_
  decide +kernel

theorem step20544 : Forces 15 137 13 [1,3,0,12,8,6,0,10,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step20545 : Forces 15 137 13 [1,3,0,0,8,6,12,10,0,11,9,0,5,2] [] Required := by
  refine priced 9999 [(169,p 0x74e62c731474b4a05a4e292612929134618830c2),(509,p 0x74e62c731464b4a0524e252612928f34618830c2),(395,p 0x74d62ca92940b1c318818c2),(226,p 0x74c62ca9294091c318818c2)] ?_
  decide +kernel

theorem step20546 : Forces 15 137 13 [1,3,0,0,8,6,0,10,12,11,9,0,5,2] [] Required := by
  refine priced 10003 [(317,p 0x74e62c731439891cc4172ce614729134618830c2),(159,p 0x74e62c7314398918c41524e612728f34618830c2),(318,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step20547 : Forces 15 137 13 [1,3,0,0,8,6,0,10,0,11,9,12,5,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step10951 : Forces 15 137 12 [1,3,0,0,8,6,0,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step20542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20543⟩, step20544⟩, True.intro⟩, True.intro⟩, step20545⟩, True.intro⟩, step20546⟩, True.intro⟩, True.intro⟩, step20547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10952 : Forces 15 137 12 [1,3,0,0,8,6,0,10,0,0,9,11,5,2] [] Required := by
  refine priced 10005 [(226,p 0x3ae96941524e612729134618830c2),(75,p 0x3ac96941524e612729134618830c2),(225,p 0x3ac96941524e612728f34618830c2),(76,p 0x3ac96941524e610728f34518828c2),(75,p 0x2ea92941320e60e728d1c318818c2),(902,p 0x175494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step4910 : Forces 15 137 11 [1,3,0,0,8,6,0,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step10946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10947⟩, step10948⟩, True.intro⟩, True.intro⟩, step10949⟩, True.intro⟩, step10950⟩, step10951⟩, True.intro⟩, step10952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4911 : Forces 15 137 11 [1,3,0,0,8,6,0,0,10,0,9,0,5,2] [] Required := by
  refine priced 10003 [(90,p 0x1d398b3a72925d528e612728f34618830c2),(180,p 0x1d398b3a72925d524e612728f34618830c2),(90,p 0x1d398b3a6a925d524e612728f34618830c2),(361,p 0x1d398b3a62925d524e612728f34618830c2),(180,p 0x1d398b2e52924d120e60e728b1c318818c2),(270,p 0x1d318b2e52924d11ce60e72891c318818c2)] ?_
  decide +kernel

theorem step4912 : Forces 15 137 11 [1,3,0,0,8,6,0,0,0,10,9,0,5,2] [] Required := by
  refine priced 10004 [(435,p 0x1d398b1cc51d5d528e612728f34618830c2),(145,p 0x1d398b1cc5195d528e612728f34618830c2),(145,p 0x1d398b1cc5195d524e610728f34618830c2),(145,p 0xe9ac5954d120e60e728b1c318818c2),(289,p 0x74c62c9a288e73091c318818c2)] ?_
  decide +kernel

theorem step4913 : Forces 15 137 11 [1,3,0,0,8,6,0,0,0,0,9,10,5,2] [] Required := by
  refine priced 9999 [(312,p 0x75d5d524e612728f34618830c2),(313,p 0x75b5d324e610728f34618830c2),(208,p 0x5d54d320e60e728d1c318818c2),(625,p 0x5d54d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step2317 : Forces 15 137 10 [1,3,0,0,8,6,0,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step4906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4907⟩, step4908⟩, True.intro⟩, True.intro⟩, step4909⟩, step4910⟩, step4911⟩, step4912⟩, True.intro⟩, step4913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2318 : Forces 15 137 10 [1,3,0,0,8,6,0,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 11 13 14 ?_
  decide +kernel

theorem step1472 : Forces 15 137 9 [1,3,0,0,8,6,0,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step2310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2311⟩, step2312⟩, True.intro⟩, True.intro⟩, step2313⟩, step2314⟩, step2315⟩, step2316⟩, step2317⟩, step2318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2319 : Forces 15 137 10 [1,3,0,0,0,6,8,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c4a0c44f34518828c2),(2,p 0x75d5d754941c420c3cd24418820c2),(2,p 0x3abaaaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step2320 : Forces 15 137 10 [1,3,9,0,0,6,8,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x6575532108162108)] ?_
  decide +kernel

end Pure15L137
