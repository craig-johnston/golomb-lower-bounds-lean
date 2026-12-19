import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1275 : Forces 15 137 9 [1,3,0,0,0,0,0,5,0,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0x3aeb25a5055344f34518828c2),(2,p 0x3abae52504d13cd24418820c2),(2,p 0x2eaaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1276 : Forces 15 137 9 [1,3,8,0,0,0,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 10000 [(148,p 0x1d75d39282aaa688c41862083102),(247,p 0x1d7572d282a9a268a41852082902),(321,p 0x1d7572928269a268a41842082102),(136,p 0x1d6552928268a268a41842082102),(222,p 0x1d5d529282689a68841842082102),(296,p 0x1755325282269a2908),(50,p 0x175532528226962108),(531,p 0x1525291e6962108)] ?_
  decide +kernel

theorem step1277 : Forces 15 137 9 [1,3,0,8,0,0,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 10001 [(172,p 0x1d75d31282aaa6414834618830c2),(173,p 0x1d7592d282a9a2394834518828c2),(345,p 0x1d7572d282a9a239482c518828c2),(172,p 0x1d5d529282689a314824418820c2),(345,p 0x1b5d529282689a314824418820c2)] ?_
  decide +kernel

theorem step3725 : Forces 15 137 11 [1,3,0,0,8,0,0,5,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3726 : Forces 15 137 11 [1,3,10,0,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step3727 : Forces 15 137 11 [1,3,0,10,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 10001 [(68,p 0xebac9694154c9314418834618830c2),(754,p 0xebac9694154c8314398834518828c2),(137,p 0xeb2a9494154c831439882c518828c2),(137,p 0x5d54c94a089a318a1c318818c2)] ?_
  decide +kernel

theorem step8502 : Forces 15 137 12 [1,3,0,0,8,10,0,5,0,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0xebac96941524e610728f34518828c2),(2,p 0xeaeb94941320e60e728d24418820c2),(2,p 0x5d55494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8503 : Forces 15 137 12 [1,3,11,0,8,10,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8504 : Forces 15 137 12 [1,3,0,11,8,10,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 10000 [(455,p 0x75d64b4a0a92730939441c834618830c2),(454,p 0x75d64b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step8505 : Forces 15 137 12 [1,3,0,0,8,10,11,5,0,0,0,6,7,2] [] Required := by
  refine priced 10004 [(167,p 0x75d64b4a0524e292612929134518828c2),(166,p 0x1d655292812938f2c518828c2),(1334,p 0x1d5d5292812938d24318818c2),(500,p 0x2ea92948b1c318818c2)] ?_
  decide +kernel

theorem step8506 : Forces 15 137 12 [1,3,0,0,8,10,0,5,11,0,0,6,7,2] [] Required := by
  refine priced 10006 [(556,p 0x75d394918a41528e612729134618830c2),(555,p 0x1954a52488e730b1c318818c2),(556,p 0x19294a10738b1c318818c2)] ?_
  decide +kernel

theorem step17452 : Forces 15 137 13 [1,3,0,0,8,10,0,5,0,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17453 : Forces 15 137 13 [1,3,12,0,8,10,0,5,0,11,0,6,7,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17454 : Forces 15 137 13 [1,3,0,12,8,10,0,5,0,11,0,6,7,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839441c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step17455 : Forces 15 137 13 [1,3,0,0,8,10,12,5,0,11,0,6,7,2] [] Required := by
  refine priced 10002 [(333,p 0x3a72d46cb4a0524e292612929134618830c2),(334,p 0x1d396a2e5250292712930f2c518828c2),(1000,p 0x64b5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step17456 : Forces 15 137 13 [1,3,0,0,8,10,0,5,12,11,0,6,7,2] [] Required := by
  refine priced 10003 [(455,p 0x3a72d4396918b41528e612729134618830c2),(454,p 0xe9ab51320e610728d2c418820c2),(455,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step17457 : Forces 15 137 13 [1,3,0,0,8,10,0,5,0,11,12,6,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step8507 : Forces 15 137 12 [1,3,0,0,8,10,0,5,0,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step17452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17453⟩, step17454⟩, True.intro⟩, True.intro⟩, step17455⟩, True.intro⟩, step17456⟩, True.intro⟩, step17457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8508 : Forces 15 137 12 [1,3,0,0,8,10,0,5,0,0,11,6,7,2] [] Required := by
  refine priced 50 [(1,p 0x3ae98941528e612728f34618830c2),(1,p 0x3ac94941524e610728f2c518828c2),(1,p 0x3ac94941524e610728d2c518828c2),(2,p 0x32a94941320e60e728d24418820c2),(1,p 0x155494a088e730b24318818c2),(1,p 0x155494a088e730b1c318818c2),(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step3728 : Forces 15 137 11 [1,3,0,0,8,10,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step8502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8503⟩, step8504⟩, True.intro⟩, True.intro⟩, step8505⟩, True.intro⟩, step8506⟩, step8507⟩, step8508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3729 : Forces 15 137 11 [1,3,0,0,8,0,10,5,0,0,0,6,7,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step3730 : Forces 15 137 11 [1,3,0,0,8,0,0,5,10,0,0,6,7,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step8509 : Forces 15 137 12 [1,3,0,0,8,0,0,5,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8510 : Forces 15 137 12 [1,3,11,0,8,0,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8511 : Forces 15 137 12 [1,3,0,11,8,0,0,5,0,10,0,6,7,2] [] Required := by
  refine priced 10004 [(870,p 0x74e5a8c9694154c8314398834518828c2),(434,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step17458 : Forces 15 137 13 [1,3,0,0,8,11,0,5,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17459 : Forces 15 137 13 [1,3,12,0,8,11,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17460 : Forces 15 137 13 [1,3,0,12,8,11,0,5,0,10,0,6,7,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839441c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step17461 : Forces 15 137 13 [1,3,0,0,8,11,12,5,0,10,0,6,7,2] [] Required := by
  refine priced 10000 [(303,p 0x3a72d464b4a0524e292612929134518828c2),(758,p 0xe98b515292812938d24418820c2),(151,p 0xe98b515292812938d24318818c2),(606,p 0xc5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step17462 : Forces 15 137 13 [1,3,0,0,8,11,0,5,12,10,0,6,7,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17463 : Forces 15 137 13 [1,3,0,0,8,11,0,5,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8512 : Forces 15 137 12 [1,3,0,0,8,11,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step17458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17459⟩, step17460⟩, True.intro⟩, True.intro⟩, step17461⟩, True.intro⟩, step17462⟩, True.intro⟩, step17463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8513 : Forces 15 137 12 [1,3,0,0,8,0,11,5,0,10,0,6,7,2] [] Required := by
  refine priced 10000 [(351,p 0x74e5a8c96940a49c992628f2c518828c2),(351,p 0x74e5a8b94940a49c990628f2c518828c2),(175,p 0x74e5a8b94940a49c890628d2c518828c2),(351,p 0x325ad45494a078c628b1c318818c2),(351,p 0x5ad65494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step8514 : Forces 15 137 12 [1,3,0,0,8,0,0,5,11,10,0,6,7,2] [] Required := by
  refine priced 10004 [(87,p 0x74e5a872d235682ea94629134618830c2),(87,p 0x74e5a872d231682aa92629134618830c2),(348,p 0x74e5a862d22d682a992628f34518828c2),(261,p 0x74e5a862d22d682a990628d2c518828c2),(695,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step8515 : Forces 15 137 12 [1,3,0,0,8,0,0,5,0,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3731 : Forces 15 137 11 [1,3,0,0,8,0,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step8509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8510⟩, step8511⟩, True.intro⟩, step8512⟩, step8513⟩, True.intro⟩, step8514⟩, True.intro⟩, step8515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3732 : Forces 15 137 11 [1,3,0,0,8,0,0,5,0,0,10,6,7,2] [] Required := by
  refine priced 5001 [(513,p 0x7572d2826990628d2c518828c2),(128,p 0x5d5252826890628d1c318818c2)] ?_
  decide +kernel

theorem step1920 : Forces 15 137 10 [1,3,0,0,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step3725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3726⟩, step3727⟩, True.intro⟩, step3728⟩, step3729⟩, True.intro⟩, step3730⟩, step3731⟩, step3732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1278 : Forces 15 137 9 [1,3,0,0,8,0,0,5,0,0,0,6,7,2] [] Required := by
  refine advance 12 14 ?_ step1920
  decide +kernel

theorem step3733 : Forces 15 137 11 [1,3,0,0,0,8,0,5,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3734 : Forces 15 137 11 [1,3,10,0,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step3735 : Forces 15 137 11 [1,3,0,10,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 9996 [(185,p 0xebae98941528e626414834618830c2),(185,p 0xebac96941528e626414834618830c2),(741,p 0xeb2a94941320e61e314824418820c2),(185,p 0xeaea94941120e61a314824418820c2),(556,p 0x2a4a52)] ?_
  decide +kernel

theorem step3736 : Forces 15 137 11 [1,3,0,0,10,8,0,5,0,0,0,6,7,2] [] Required := by
  refine priced 9996 [(370,p 0xebae98941528e612729134618830c2),(741,p 0xeb2a94941320e60e728d24418820c2),(370,p 0x1755325281073891c318818c2)] ?_
  decide +kernel

theorem step3737 : Forces 15 137 11 [1,3,0,0,0,8,10,5,0,0,0,6,7,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step3738 : Forces 15 137 11 [1,3,0,0,0,8,0,5,10,0,0,6,7,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step8516 : Forces 15 137 12 [1,3,0,0,0,8,0,5,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8517 : Forces 15 137 12 [1,3,11,0,0,8,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8518 : Forces 15 137 12 [1,3,0,11,0,8,0,5,0,10,0,6,7,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(556,p 0x74c5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x64b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step17464 : Forces 15 137 13 [1,3,0,0,11,8,0,5,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17465 : Forces 15 137 13 [1,3,12,0,11,8,0,5,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17466 : Forces 15 137 13 [1,3,0,12,11,8,0,5,0,10,0,6,7,2] [] Required := by
  refine priced 10000 [(455,p 0x3a72d464b4a0a94730839441c834618830c2),(454,p 0x3a72d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step17467 : Forces 15 137 13 [1,3,0,0,11,8,12,5,0,10,0,6,7,2] [] Required := by
  refine priced 10000 [(303,p 0x3a72d464b4a0524e292612929134518828c2),(758,p 0xe98b515292812938d24418820c2),(151,p 0xe98b515292812938d24318818c2),(606,p 0xc5aca92940b1c318818c2)] ?_
  decide +kernel

theorem step17468 : Forces 15 137 13 [1,3,0,0,11,8,0,5,12,10,0,6,7,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17469 : Forces 15 137 13 [1,3,0,0,11,8,0,5,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8519 : Forces 15 137 12 [1,3,0,0,11,8,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step17464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17465⟩, step17466⟩, True.intro⟩, True.intro⟩, step17467⟩, True.intro⟩, step17468⟩, True.intro⟩, step17469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8520 : Forces 15 137 12 [1,3,0,0,0,8,11,5,0,10,0,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x74c5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step8521 : Forces 15 137 12 [1,3,0,0,0,8,0,5,11,10,0,6,7,2] [] Required := by
  refine priced 10005 [(519,p 0x74e5a872d231682a51cc4d134618830c2),(148,p 0x3a62d42d692641cc34d24418820c2),(74,p 0x3a62d42d692641cc34b24418820c2),(148,p 0x1b2d6a2641cc34b24418820c2),(74,p 0x192d6a2241cc34b24418820c2),(370,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step8522 : Forces 15 137 12 [1,3,0,0,0,8,0,5,0,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3739 : Forces 15 137 11 [1,3,0,0,0,8,0,5,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step8516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8517⟩, step8518⟩, step8519⟩, True.intro⟩, step8520⟩, True.intro⟩, step8521⟩, True.intro⟩, step8522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3740 : Forces 15 137 11 [1,3,0,0,0,8,0,5,0,0,10,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x65729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1921 : Forces 15 137 10 [1,3,0,0,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step3733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3734⟩, step3735⟩, step3736⟩, True.intro⟩, step3737⟩, True.intro⟩, step3738⟩, step3739⟩, step3740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1279 : Forces 15 137 9 [1,3,0,0,0,8,0,5,0,0,0,6,7,2] [] Required := by
  refine advance 12 14 ?_ step1921
  decide +kernel

theorem step1280 : Forces 15 137 9 [1,3,0,0,0,0,8,5,0,0,0,6,7,2] [] Required := by
  refine collision 6 8 11 13 13 ?_
  decide +kernel

theorem step1281 : Forces 15 137 9 [1,3,0,0,0,0,0,5,8,0,0,6,7,2] [] Required := by
  refine collision 7 9 11 13 13 ?_
  decide +kernel

theorem step3741 : Forces 15 137 11 [1,3,0,0,0,0,0,5,0,8,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a325a5055344f34518828c2),(2,p 0x1d2d6a2e52504d13cd24418820c2),(2,p 0x2d6b2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step3742 : Forces 15 137 11 [1,3,10,0,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step8523 : Forces 15 137 12 [1,3,0,10,0,0,0,5,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a9a2394834518828c2),(2,p 0xe96b51729282689e314824418820c2),(2,p 0x5ad65494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step8524 : Forces 15 137 12 [1,3,11,10,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8525 : Forces 15 137 12 [1,3,0,10,11,0,0,5,0,8,0,6,7,2] [] Required := by
  refine priced 10001 [(233,p 0x74e5a8d989415549314418834618830c2),(232,p 0x74e5a8c9694154c8314398834518828c2),(465,p 0x74e5a8b9494154c831431882c518828c2),(233,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step17470 : Forces 15 137 13 [1,3,0,10,0,11,0,5,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17471 : Forces 15 137 13 [1,3,12,10,0,11,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17472 : Forces 15 137 13 [1,3,0,10,12,11,0,5,0,8,0,6,7,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17473 : Forces 15 137 13 [1,3,0,10,0,11,12,5,0,8,0,6,7,2] [] Required := by
  refine priced 10003 [(526,p 0x3a72d464b4a0524e292622414834518828c2),(76,p 0x3a72d464b4a0524e29262239482c518828c2),(451,p 0x1d316a2a525025271e314824418820c2),(225,p 0x192d6a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step17474 : Forces 15 137 13 [1,3,0,10,0,11,0,5,12,8,0,6,7,2] [] Required := by
  refine priced 10003 [(167,p 0x3a72d439691cb41728e626414834618830c2),(333,p 0x3a72d4396918b41528e626414834618830c2),(167,p 0xe98b51320e61a314824418820c2),(333,p 0xc96b51320e61a314824418820c2),(167,p 0xc96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step17475 : Forces 15 137 13 [1,3,0,10,0,11,0,5,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8526 : Forces 15 137 12 [1,3,0,10,0,11,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step17470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17471⟩, True.intro⟩, step17472⟩, True.intro⟩, step17473⟩, True.intro⟩, step17474⟩, True.intro⟩, step17475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8527 : Forces 15 137 12 [1,3,0,10,0,0,11,5,0,8,0,6,7,2] [] Required := by
  refine priced 10000 [(390,p 0x74e5a8c96940a49caa239482c518828c2),(519,p 0x74e5a8b94940a49c9a239482c518828c2),(43,p 0x74c5a8a94940a49c89a294824418820c2),(260,p 0x64b5a8a94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step8528 : Forces 15 137 12 [1,3,0,10,0,0,0,5,11,8,0,6,7,2] [] Required := by
  refine priced 9997 [(120,p 0x74e5a872d231682aaa6414834618830c2),(723,p 0x74e5a862d22d682a9a231482c518828c2),(362,p 0x2d6b2269a294824318818c2),(602,p 0x1134529418c6)] ?_
  decide +kernel

theorem step8529 : Forces 15 137 12 [1,3,0,10,0,0,0,5,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a9a2394834518828c2),(2,p 0x1729282689e314824418820c2),(2,p 0x5494a089e314a1c318818c2)] ?_
  decide +kernel

theorem step3743 : Forces 15 137 11 [1,3,0,10,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step8523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8524⟩, True.intro⟩, step8525⟩, step8526⟩, step8527⟩, True.intro⟩, step8528⟩, True.intro⟩, step8529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8530 : Forces 15 137 12 [1,3,0,0,10,0,0,5,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step8531 : Forces 15 137 12 [1,3,11,0,10,0,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step8532 : Forces 15 137 12 [1,3,0,11,10,0,0,5,0,8,0,6,7,2] [] Required := by
  refine priced 10001 [(233,p 0x74e5a8d989415549314418834618830c2),(232,p 0x74e5a8c9694154c8314398834518828c2),(465,p 0x74e5a8b9494154c831431882c518828c2),(233,p 0x5ad65494a089a318a1c318818c2)] ?_
  decide +kernel

theorem step17476 : Forces 15 137 13 [1,3,0,0,10,11,0,5,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17477 : Forces 15 137 13 [1,3,12,0,10,11,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17478 : Forces 15 137 13 [1,3,0,12,10,11,0,5,0,8,0,6,7,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17479 : Forces 15 137 13 [1,3,0,0,10,11,12,5,0,8,0,6,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1d396a2e5250292712930f2c518828c2),(834,p 0x64b5a8a94940b1c318818c2)] ?_
  decide +kernel

theorem step17480 : Forces 15 137 13 [1,3,0,0,10,11,0,5,12,8,0,6,7,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17481 : Forces 15 137 13 [1,3,0,0,10,11,0,5,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8533 : Forces 15 137 12 [1,3,0,0,10,11,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step17476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17477⟩, step17478⟩, True.intro⟩, True.intro⟩, step17479⟩, True.intro⟩, step17480⟩, True.intro⟩, step17481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8534 : Forces 15 137 12 [1,3,0,0,10,0,11,5,0,8,0,6,7,2] [] Required := by
  refine priced 9999 [(238,p 0x74e5a8c96940a49c990628f2c518828c2),(476,p 0x74e5a8b94940a49c990628f2c518828c2),(238,p 0x74e5a8b94940a49c990628d2c518828c2),(238,p 0x64b5a8a94940949c88c628b1c318818c2),(239,p 0x5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step8535 : Forces 15 137 12 [1,3,0,0,10,0,0,5,11,8,0,6,7,2] [] Required := by
  refine priced 33 [(1,p 0x74e5a872d2396832a94629134618830c2),(1,p 0x74e5a862d22d682a990628d2c518828c2),(4,p 0xb5ac88c630b1c318818c2)] ?_
  decide +kernel

theorem step8536 : Forces 15 137 12 [1,3,0,0,10,0,0,5,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step3744 : Forces 15 137 11 [1,3,0,0,10,0,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step8530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8531⟩, step8532⟩, True.intro⟩, step8533⟩, step8534⟩, True.intro⟩, step8535⟩, True.intro⟩, step8536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8537 : Forces 15 137 12 [1,3,0,0,0,10,0,5,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8538 : Forces 15 137 12 [1,3,11,0,0,10,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step17482 : Forces 15 137 13 [1,3,0,11,0,10,0,5,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17483 : Forces 15 137 13 [1,3,12,11,0,10,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17484 : Forces 15 137 13 [1,3,0,11,12,10,0,5,0,8,0,6,7,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17485 : Forces 15 137 13 [1,3,0,11,0,10,12,5,0,8,0,6,7,2] [] Required := by
  refine priced 10003 [(526,p 0x3a72d464b4a0524e292622414834518828c2),(76,p 0x3a72d464b4a0524e29262239482c518828c2),(451,p 0x1d316a2a525025271e314824418820c2),(225,p 0x192d6a2a525025271a294824418820c2)] ?_
  decide +kernel

theorem step17486 : Forces 15 137 13 [1,3,0,11,0,10,0,5,12,8,0,6,7,2] [] Required := by
  refine priced 10003 [(167,p 0x3a72d439691cb41728e626414834618830c2),(333,p 0x3a72d4396918b41528e626414834618830c2),(167,p 0xe98b51320e61a314824418820c2),(333,p 0xc96b51320e61a314824418820c2),(167,p 0xc96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step17487 : Forces 15 137 13 [1,3,0,11,0,10,0,5,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8539 : Forces 15 137 12 [1,3,0,11,0,10,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step17482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17483⟩, True.intro⟩, step17484⟩, True.intro⟩, step17485⟩, True.intro⟩, step17486⟩, True.intro⟩, step17487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17488 : Forces 15 137 13 [1,3,0,0,11,10,0,5,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17489 : Forces 15 137 13 [1,3,12,0,11,10,0,5,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step17490 : Forces 15 137 13 [1,3,0,12,11,10,0,5,0,8,0,6,7,2] [] Required := by
  refine priced 10003 [(404,p 0x3a72d46cc4a0a94730939441c834618830c2),(253,p 0x3a72d464b4a0a92730839439c834618830c2),(202,p 0x3a72d45ca4a0a92730839439c82c518828c2),(50,p 0xc96b51529282241cc24418820c2)] ?_
  decide +kernel

theorem step17491 : Forces 15 137 13 [1,3,0,0,11,10,12,5,0,8,0,6,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1d396a2e5250292712930f2c518828c2),(834,p 0x64b5a8a94940b1c318818c2)] ?_
  decide +kernel

theorem step17492 : Forces 15 137 13 [1,3,0,0,11,10,0,5,12,8,0,6,7,2] [] Required := by
  refine priced 9998 [(294,p 0x3a72d439691cb41728e614729134618830c2),(294,p 0x3a72d4396918b41528e612729134618830c2),(883,p 0x2d6b10738b1c318818c2)] ?_
  decide +kernel

theorem step17493 : Forces 15 137 13 [1,3,0,0,11,10,0,5,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8540 : Forces 15 137 12 [1,3,0,0,11,10,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step17488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17489⟩, step17490⟩, True.intro⟩, True.intro⟩, step17491⟩, True.intro⟩, step17492⟩, True.intro⟩, step17493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8541 : Forces 15 137 12 [1,3,0,0,0,10,11,5,0,8,0,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x74c5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step8542 : Forces 15 137 12 [1,3,0,0,0,10,0,5,11,8,0,6,7,2] [] Required := by
  refine priced 10005 [(519,p 0x74e5a872d231682a51cc4d134618830c2),(148,p 0x3a62d42d692641cc34d24418820c2),(74,p 0x3a62d42d692641cc34b24418820c2),(148,p 0x1b2d6a2641cc34b24418820c2),(74,p 0x192d6a2241cc34b24418820c2),(370,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step8543 : Forces 15 137 12 [1,3,0,0,0,10,0,5,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3745 : Forces 15 137 11 [1,3,0,0,0,10,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step8537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8538⟩, step8539⟩, step8540⟩, True.intro⟩, step8541⟩, True.intro⟩, step8542⟩, True.intro⟩, step8543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3746 : Forces 15 137 11 [1,3,0,0,0,0,10,5,0,8,0,6,7,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step3747 : Forces 15 137 11 [1,3,0,0,0,0,0,5,10,8,0,6,7,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step3748 : Forces 15 137 11 [1,3,0,0,0,0,0,5,0,8,10,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x325a5055344f34518828c2),(2,p 0x2e52504d13cd24418820c2),(2,p 0x2a4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step1922 : Forces 15 137 10 [1,3,0,0,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step3741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3742⟩, step3743⟩, step3744⟩, step3745⟩, step3746⟩, True.intro⟩, step3747⟩, True.intro⟩, step3748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1282 : Forces 15 137 9 [1,3,0,0,0,0,0,5,0,8,0,6,7,2] [] Required := by
  refine advance 12 14 ?_ step1922
  decide +kernel

theorem step1283 : Forces 15 137 9 [1,3,0,0,0,0,0,5,0,0,8,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xeb25a5055344f34518828c2),(2,p 0xbae52504d13cd24418820c2),(2,p 0xaaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step759 : Forces 15 137 8 [1,3,0,0,0,0,0,5,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step1275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1276⟩, step1277⟩, step1278⟩, step1279⟩, step1280⟩, True.intro⟩, step1281⟩, step1282⟩, step1283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step760 : Forces 15 137 8 [1,3,0,0,0,0,0,5,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0xebaeb25a5055344f34518828c2),(2,p 0xebabae52504d13cd24418820c2),(2,p 0xeaeaaa4a5044f3491c318818c2)] ?_
  decide +kernel

theorem step761 : Forces 15 137 8 [1,3,7,0,0,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(261,p 0x75d7572d282a9a268c41862083102),(131,p 0x75d7572d282a9a268a41852082902),(196,p 0x75d6572928268a268a41852082902),(196,p 0x75d5d729282689a58841842082102),(196,p 0x7595d729282689a58841842082102),(196,p 0x7595d529282289a58841842082102),(197,p 0x7595d525282289a58841842082102),(1568,p 0x6575494a479a294a)] ?_
  decide +kernel

theorem step762 : Forces 15 137 8 [1,3,0,7,0,0,0,5,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(172,p 0x75d75d31282aaa6414834618830c2),(173,p 0x75d7592d282a9a2394834518828c2),(345,p 0x75d7572d282a9a239482c518828c2),(172,p 0x75d5d529282689a314824418820c2),(345,p 0x75b5d529282689a314824418820c2),(172,p 0x6318)] ?_
  decide +kernel

end Pure15L137
