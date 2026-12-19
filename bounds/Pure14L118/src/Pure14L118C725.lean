import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10348 : Forces 14 118 9 [1,4,0,6,0,0,7,0,0,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c9a2394834518828c2),(2,p 0x366b166d554941c89e314824418820c2),(2,p 0xd9ac5954d321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10349 : Forces 14 118 9 [1,4,8,6,0,0,7,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36dae520e4d11ca40c51852882942),(62,p 0x1b358b36baa4a0e4511ca40a51852882942),(27,p 0x1b358b36baa4a0e44f18a40a51852882942),(418,p 0x366b166d754941c89e3148),(27,p 0x366b166d74c941c79e3148),(10,p 0x366b166534c841c79a3148),(99,p 0x366b165d34c841c79a2948),(275,p 0xd9ac5954d321071e314a),(89,p 0xd9ac5954d321071a314a),(10,p 0xd9ac5954d121071a294a),(179,p 0xd9ac59321081a294a)] ?_
  decide +kernel

theorem step10350 : Forces 14 118 9 [1,4,0,6,8,0,7,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(769,p 0x1b358b36dae520e4c8314398834518828c2),(257,p 0x1b358b36ba64a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10351 : Forces 14 118 9 [1,4,0,6,0,8,7,0,0,0,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x1b358b36ba64a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step19498 : Forces 14 118 10 [1,4,0,6,0,0,7,8,0,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19499 : Forces 14 118 10 [1,4,9,6,0,0,7,8,0,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step19500 : Forces 14 118 10 [1,4,0,6,9,0,7,8,0,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step19501 : Forces 14 118 10 [1,4,0,6,0,9,7,8,0,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(1,p 0xd9ac59b5c94a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step19502 : Forces 14 118 10 [1,4,0,6,0,0,7,8,9,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac59b354918a40b51c9a6414834518828c2),(1,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step19503 : Forces 14 118 10 [1,4,0,6,0,0,7,8,0,9,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96940a49c9a2394834518828c2),(1,p 0xd9ac58d628a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step36898 : Forces 14 118 11 [1,4,0,6,0,0,7,8,0,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step36899 : Forces 14 118 11 [1,4,10,6,0,0,7,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step36900 : Forces 14 118 11 [1,4,0,6,10,0,7,8,0,0,3,9,2] [] Required := by
  refine priced 9 [(1,p 0x1b64b4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step36901 : Forces 14 118 11 [1,4,0,6,0,10,7,8,0,0,3,9,2] [] Required := by
  refine priced 10002 [(556,p 0x1b5c94a04a4e252622394824418820c2),(555,p 0x1b5c94a04a4e25261e314824418820c2),(556,p 0xdae4a5025271e314824418820c2),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step36902 : Forces 14 118 11 [1,4,0,6,0,0,7,8,10,0,3,9,2] [] Required := by
  refine priced 10002 [(667,p 0x1b354916a40a51c9a239482c518828c2),(333,p 0x64b52489a294824418820c2),(333,p 0x5ca52489a294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step36903 : Forces 14 118 11 [1,4,0,6,0,0,7,8,0,10,3,9,2] [] Required := by
  refine priced 10003 [(31,p 0xd96940a49caa2394834518828c2),(550,p 0xd96940a49c9a2394834518828c2),(31,p 0xd94940a49c9a231482c418820c2),(137,p 0xc94940949c89e31482c418820c2),(31,p 0xc94940949c89e314824418820c2),(321,p 0xa94940949c89e314824418820c2),(107,p 0x54a4a089e294824318818c2),(31,p 0x29291e294a1c318818c2),(351,p 0x34529418c6),(31,p 0x631818c6)] ?_
  decide +kernel

theorem step19504 : Forces 14 118 10 [1,4,0,6,0,0,7,8,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step36898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36899⟩, True.intro⟩, step36900⟩, step36901⟩, True.intro⟩, True.intro⟩, step36902⟩, step36903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10352 : Forces 14 118 9 [1,4,0,6,0,0,7,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step19498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19499⟩, True.intro⟩, step19500⟩, step19501⟩, True.intro⟩, True.intro⟩, step19502⟩, step19503⟩, True.intro⟩, step19504⟩, True.intro⟩
  decide +kernel

theorem step19505 : Forces 14 118 10 [1,4,0,6,0,0,7,0,8,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19506 : Forces 14 118 10 [1,4,9,6,0,0,7,0,8,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step19507 : Forces 14 118 10 [1,4,0,6,9,0,7,0,8,0,3,0,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ac59b35492e520e4c8314398834518828c2),(217,p 0x1b358b14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step19508 : Forces 14 118 10 [1,4,0,6,0,9,7,0,8,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35492e520e250622394834518828c2),(454,p 0xd9ac59b2d49264a0e25061e394824418820c2),(455,p 0xd9ac5992d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19509 : Forces 14 118 10 [1,4,0,6,0,0,7,9,8,0,3,0,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ac59b354916a40a51c9a239482c518828c2),(666,p 0x366b165cb52489e314824418820c2)] ?_
  decide +kernel

theorem step19510 : Forces 14 118 10 [1,4,0,6,0,0,7,0,8,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step36904 : Forces 14 118 11 [1,4,0,6,0,0,7,0,8,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36905 : Forces 14 118 11 [1,4,10,6,0,0,7,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step36906 : Forces 14 118 11 [1,4,0,6,10,0,7,0,8,0,3,9,2] [] Required := by
  refine priced 10003 [(526,p 0x1b35492e4a0e4c731439882c518828c2),(527,p 0x1b35492a4a0e4c731439882c518828c2),(526,p 0x12840631818c6),(1053,p 0x8420318c)] ?_
  decide +kernel

theorem step36907 : Forces 14 118 11 [1,4,0,6,0,10,7,0,8,0,3,9,2] [] Required := by
  refine priced 10002 [(357,p 0x1b35492e4a0e25062239482c518828c2),(357,p 0x1b2d49264a0e25061e39482c418820c2),(715,p 0x1b2d49264a0e25061e314824418820c2),(357,p 0x8420294a)] ?_
  decide +kernel

theorem step36908 : Forces 14 118 11 [1,4,0,6,0,0,7,10,8,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step36909 : Forces 14 118 11 [1,4,0,6,0,0,7,0,8,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step19511 : Forces 14 118 10 [1,4,0,6,0,0,7,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step36904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36905⟩, True.intro⟩, step36906⟩, step36907⟩, True.intro⟩, step36908⟩, True.intro⟩, step36909⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10353 : Forces 14 118 9 [1,4,0,6,0,0,7,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step19505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19506⟩, True.intro⟩, step19507⟩, step19508⟩, True.intro⟩, step19509⟩, True.intro⟩, step19510⟩, True.intro⟩, step19511⟩, True.intro⟩
  decide +kernel

theorem step10354 : Forces 14 118 9 [1,4,0,6,0,0,7,0,0,8,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b5ca41c9a2394834518828c2),(1,p 0x1b358b1ac51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step10355 : Forces 14 118 9 [1,4,0,6,0,0,7,0,0,0,3,8,2] [] Required := by
  refine priced 10002 [(233,p 0x6db64b41c9a241482c518828c2),(930,p 0x6d74c941c89e31482c418820c2),(232,p 0x6d74c941c89a294824418820c2),(1163,p 0x1321081a294a)] ?_
  decide +kernel

theorem step4468 : Forces 14 118 8 [1,4,0,6,0,0,7,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step10348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10349⟩, True.intro⟩, step10350⟩, step10351⟩, True.intro⟩, step10352⟩, step10353⟩, step10354⟩, True.intro⟩, step10355⟩, True.intro⟩
  decide +kernel

theorem step10356 : Forces 14 118 9 [1,4,0,6,0,0,0,7,0,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d282a9a2394834518828c2),(2,p 0x366b166d529282689e314824418820c2),(2,p 0xd9ac5954c94a089e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10357 : Forces 14 118 9 [1,4,8,6,0,0,0,7,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36d9694154d11ca40c51852882942),(62,p 0x1b358b36b9494134511ca40a51852882942),(27,p 0x1b358b36b94941344f18a40a51852882942),(418,p 0x366b166d729282689e3148),(27,p 0x366b166d725282679e3148),(10,p 0x366b1665325282279a3148),(99,p 0x366b165d325282279a2948),(275,p 0xd9ac5954c94a089e314a),(89,p 0xd9ac5954c94a089a314a),(10,p 0x366b165494a489a294a),(179,p 0xd9ac5894a479a294a)] ?_
  decide +kernel

theorem step10358 : Forces 14 118 9 [1,4,0,6,8,0,0,7,0,0,3,0,2] [] Required := by
  refine priced 4999 [(345,p 0x1b358b36d9694154c8314398834518828c2),(172,p 0x1b358b36b9494134c831439882c518828c2)] ?_
  decide +kernel

theorem step19512 : Forces 14 118 10 [1,4,0,6,0,8,0,7,0,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19513 : Forces 14 118 10 [1,4,9,6,0,8,0,7,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(62,p 0xd9ac59b5ca4a099073111ca40a51852882942),(27,p 0xd9ac59b5ca4a0990730f18a40a51852882942),(418,p 0x1b358b36b94941320e61e3148),(27,p 0x1b358b36b9294131ce61e3148),(10,p 0x1b358b3299294111ce61a3148),(99,p 0x1b358b2e99294111ce61a2948),(275,p 0x6cd62caa64a50447398314a),(89,p 0x1b358b2a992940839c314a),(10,p 0x6cd62ca92948839c294a),(179,p 0x1b358b12948739c294a)] ?_
  decide +kernel

theorem step19514 : Forces 14 118 10 [1,4,0,6,9,8,0,7,0,0,3,0,2] [] Required := by
  refine priced 10004 [(192,p 0xd9ac59b6cb4a0a92730839441c834618830c2),(577,p 0xd9ac59b6cb4a0a92730839439c834518828c2),(193,p 0xd9ac59b5cb4a0992730839439c834518828c2)] ?_
  decide +kernel

theorem step19515 : Forces 14 118 10 [1,4,0,6,0,8,9,7,0,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(1,p 0xd9ac59b5c94a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step19516 : Forces 14 118 10 [1,4,0,6,0,8,0,7,9,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35491aa41724e626414834618830c2),(151,p 0xd9ac59b2d4914a41324e61e314824418820c2),(379,p 0x6cd62cc96a49320e61a314824418820c2),(227,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step19517 : Forces 14 118 10 [1,4,0,6,0,8,0,7,0,9,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96941524e622394834518828c2),(1,p 0xd9ac58d628a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step36910 : Forces 14 118 11 [1,4,0,6,0,8,0,7,0,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step36911 : Forces 14 118 11 [1,4,10,6,0,8,0,7,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step36912 : Forces 14 118 11 [1,4,0,6,10,8,0,7,0,0,3,9,2] [] Required := by
  refine priced 10006 [(313,p 0x1b6cb4a0a92730839441c834618830c2),(312,p 0x1b6cb4a0a92730839439c834518828c2),(313,p 0x1b6cb4a0992730839439c834518828c2),(625,p 0x39ce)] ?_
  decide +kernel

theorem step36913 : Forces 14 118 11 [1,4,0,6,0,8,10,7,0,0,3,9,2] [] Required := by
  refine priced 10002 [(556,p 0x1b5c94a04a4e252622394824418820c2),(555,p 0x1b5c94a04a4e25261e314824418820c2),(556,p 0xdae4a5025271e314824418820c2),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step151806 : Forces 14 118 14 [1,4,0,6,0,8,0,7,10,0,3,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151807 : Forces 14 118 14 [1,4,13,6,0,8,0,7,10,0,3,9,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step151808 : Forces 14 118 14 [1,4,0,6,13,8,0,7,10,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b520992730839439c834518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step178066 : Forces 14 118 16 [1,4,0,6,0,8,13,7,10,0,3,9,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178067 : Forces 14 118 16 [1,4,15,6,0,8,13,7,10,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step178068 : Forces 14 118 16 [1,4,0,6,15,8,13,7,10,0,3,9,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step178069 : Forces 14 118 16 [1,4,0,6,0,8,13,7,10,15,3,9,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step169058 : Forces 14 118 15 [1,4,0,6,0,8,13,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step178066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178067⟩, True.intro⟩, step178068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151809 : Forces 14 118 14 [1,4,0,6,0,8,13,7,10,0,3,9,2] [] Required := by
  refine advance 10 13 ?_ step169058
  decide +kernel

theorem step151810 : Forces 14 118 14 [1,4,0,6,0,8,0,7,10,13,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step116387 : Forces 14 118 13 [1,4,0,6,0,8,0,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step151806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151807⟩, True.intro⟩, step151808⟩, True.intro⟩, step151809⟩, True.intro⟩, True.intro⟩, step151810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69968 : Forces 14 118 12 [1,4,0,6,0,8,0,7,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step116387
  decide +kernel

theorem step36914 : Forces 14 118 11 [1,4,0,6,0,8,0,7,10,0,3,9,2] [] Required := by
  refine advance 11 13 ?_ step69968
  decide +kernel

theorem step36915 : Forces 14 118 11 [1,4,0,6,0,8,0,7,0,10,3,9,2] [] Required := by
  refine priced 9999 [(593,p 0xd96941324e62239482c518828c2),(85,p 0xb96941324e61e31482c418820c2),(169,p 0xb94941324e61e314824418820c2),(170,p 0xb92941320e61e314824418820c2),(169,p 0x99294111ce61a294824318818c2),(424,p 0x99294111ce61a29481c318818c2),(85,p 0x1325280e738529418c6)] ?_
  decide +kernel

theorem step19518 : Forces 14 118 10 [1,4,0,6,0,8,0,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step36910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36911⟩, True.intro⟩, step36912⟩, True.intro⟩, step36913⟩, True.intro⟩, step36914⟩, step36915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10359 : Forces 14 118 9 [1,4,0,6,0,8,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step19512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19513⟩, True.intro⟩, step19514⟩, True.intro⟩, step19515⟩, True.intro⟩, step19516⟩, step19517⟩, True.intro⟩, step19518⟩, True.intro⟩
  decide +kernel

theorem step19519 : Forces 14 118 10 [1,4,0,6,0,0,8,7,0,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19520 : Forces 14 118 10 [1,4,9,6,0,0,8,7,0,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step19521 : Forces 14 118 10 [1,4,0,6,9,0,8,7,0,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step19522 : Forces 14 118 10 [1,4,0,6,0,9,8,7,0,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(1,p 0xd9ac59b5c94a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step19523 : Forces 14 118 10 [1,4,0,6,0,0,8,7,9,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac59b354918a40b51c9a6414834518828c2),(1,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step19524 : Forces 14 118 10 [1,4,0,6,0,0,8,7,0,9,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96940a49c9a2394834518828c2),(1,p 0xd9ac58d628a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step36916 : Forces 14 118 11 [1,4,0,6,0,0,8,7,0,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step36917 : Forces 14 118 11 [1,4,10,6,0,0,8,7,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step36918 : Forces 14 118 11 [1,4,0,6,10,0,8,7,0,0,3,9,2] [] Required := by
  refine priced 9 [(1,p 0x1b64b4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step36919 : Forces 14 118 11 [1,4,0,6,0,10,8,7,0,0,3,9,2] [] Required := by
  refine priced 10002 [(556,p 0x1b5c94a04a4e252622394824418820c2),(555,p 0x1b5c94a04a4e25261e314824418820c2),(556,p 0xdae4a5025271e314824418820c2),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step36920 : Forces 14 118 11 [1,4,0,6,0,0,8,7,10,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step36921 : Forces 14 118 11 [1,4,0,6,0,0,8,7,0,10,3,9,2] [] Required := by
  refine priced 10003 [(31,p 0xd96940a49caa2394834518828c2),(550,p 0xd96940a49c9a2394834518828c2),(31,p 0xd94940a49c9a231482c418820c2),(137,p 0xc94940949c89e31482c418820c2),(31,p 0xc94940949c89e314824418820c2),(321,p 0xa94940949c89e314824418820c2),(107,p 0x54a4a089e294824318818c2),(31,p 0x29291e294a1c318818c2),(351,p 0x34529418c6),(31,p 0x631818c6)] ?_
  decide +kernel

theorem step19525 : Forces 14 118 10 [1,4,0,6,0,0,8,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step36916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36917⟩, True.intro⟩, step36918⟩, step36919⟩, True.intro⟩, True.intro⟩, step36920⟩, step36921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10360 : Forces 14 118 9 [1,4,0,6,0,0,8,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step19519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19520⟩, True.intro⟩, step19521⟩, step19522⟩, True.intro⟩, True.intro⟩, step19523⟩, step19524⟩, True.intro⟩, step19525⟩, True.intro⟩
  decide +kernel

theorem step19526 : Forces 14 118 10 [1,4,0,6,0,0,0,7,8,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19527 : Forces 14 118 10 [1,4,9,6,0,0,0,7,8,0,3,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step19528 : Forces 14 118 10 [1,4,0,6,9,0,0,7,8,0,3,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step19529 : Forces 14 118 10 [1,4,0,6,0,9,0,7,8,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35491aa41724e626414834618830c2),(151,p 0xd9ac59b2d4914a41324e61e314824418820c2),(379,p 0x6cd62cc96a49320e61a314824418820c2),(227,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step19530 : Forces 14 118 10 [1,4,0,6,0,0,9,7,8,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac59b354918a40b51c9a6414834518828c2),(1,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step19531 : Forces 14 118 10 [1,4,0,6,0,0,0,7,8,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a9a2394834518828c2),(2,p 0x366b16358a2689e314824418820c2),(2,p 0x6cd62c89e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step36922 : Forces 14 118 11 [1,4,0,6,0,0,0,7,8,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step36923 : Forces 14 118 11 [1,4,10,6,0,0,0,7,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step36924 : Forces 14 118 11 [1,4,0,6,10,0,0,7,8,0,3,9,2] [] Required := by
  refine priced 10003 [(526,p 0x1b354916a4134c731439882c518828c2),(527,p 0x1b354914a4134c731439882c518828c2),(526,p 0x3c631818c6),(1053,p 0x1e318c)] ?_
  decide +kernel

theorem step151811 : Forces 14 118 14 [1,4,0,6,0,10,0,7,8,0,3,9,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step151812 : Forces 14 118 14 [1,4,13,6,0,10,0,7,8,0,3,9,2] [] Required := by
  refine priced 2 [(1,p 0x5a9420e7162948)] ?_
  decide +kernel

theorem step151813 : Forces 14 118 14 [1,4,0,6,13,10,0,7,8,0,3,9,2] [] Required := by
  refine priced 25 [(1,p 0xd9aa48d520b92730939441c834618830c2),(1,p 0xd9aa48c520992730839439c834518828c2),(3,p 0x739c18c6)] ?_
  decide +kernel

theorem step151814 : Forces 14 118 14 [1,4,0,6,0,10,13,7,8,0,3,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x365a9229481a314824418820c2),(1428,p 0x529418c6),(2857,p 0x294a)] ?_
  decide +kernel

theorem step151815 : Forces 14 118 14 [1,4,0,6,0,10,0,7,8,13,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step116388 : Forces 14 118 13 [1,4,0,6,0,10,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step151811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151812⟩, True.intro⟩, step151813⟩, True.intro⟩, step151814⟩, True.intro⟩, True.intro⟩, step151815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69969 : Forces 14 118 12 [1,4,0,6,0,10,0,7,8,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step116388
  decide +kernel

theorem step36925 : Forces 14 118 11 [1,4,0,6,0,10,0,7,8,0,3,9,2] [] Required := by
  refine advance 11 13 ?_ step69969
  decide +kernel

theorem step36926 : Forces 14 118 11 [1,4,0,6,0,0,10,7,8,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step36927 : Forces 14 118 11 [1,4,0,6,0,0,0,7,8,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step19532 : Forces 14 118 10 [1,4,0,6,0,0,0,7,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step36922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36923⟩, True.intro⟩, step36924⟩, step36925⟩, step36926⟩, True.intro⟩, True.intro⟩, step36927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10361 : Forces 14 118 9 [1,4,0,6,0,0,0,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step19526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19527⟩, True.intro⟩, step19528⟩, step19529⟩, step19530⟩, True.intro⟩, True.intro⟩, step19531⟩, True.intro⟩, step19532⟩, True.intro⟩
  decide +kernel

theorem step10362 : Forces 14 118 9 [1,4,0,6,0,0,0,7,0,8,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b2d282a9a2394834518828c2),(1,p 0x1b358b1ac51529282689e314824418820c2)] ?_
  decide +kernel

theorem step19533 : Forces 14 118 10 [1,4,0,6,0,0,0,7,0,0,3,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step19534 : Forces 14 118 10 [1,4,9,6,0,0,0,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step19535 : Forces 14 118 10 [1,4,0,6,9,0,0,7,0,0,3,8,2] [] Required := by
  refine priced 9999 [(833,p 0x36d96941344831439882c518828c2),(278,p 0x36b92941344831439882c518828c2),(1111,p 0x25291e318c)] ?_
  decide +kernel

theorem step19536 : Forces 14 118 10 [1,4,0,6,0,9,0,7,0,0,3,8,2] [] Required := by
  refine priced 10003 [(278,p 0x36d9a941724e622414834618830c2),(555,p 0x36b92941320e61a314824418820c2),(556,p 0x36a92941120e61a314824418820c2),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step116389 : Forces 14 118 13 [1,4,0,6,0,0,9,7,0,0,3,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step116390 : Forces 14 118 13 [1,4,12,6,0,0,9,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step169059 : Forces 14 118 15 [1,4,0,6,12,0,9,7,0,0,3,8,2] [14] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169060 : Forces 14 118 15 [1,4,14,6,12,0,9,7,0,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step169061 : Forces 14 118 15 [1,4,0,6,12,14,9,7,0,0,3,8,2] [] Required := by
  refine priced 6 [(1,p 0x1b5c94a04a4e24418820c2)] ?_
  decide +kernel

theorem step178070 : Forces 14 118 16 [1,4,0,6,12,0,9,7,14,0,3,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178071 : Forces 14 118 16 [1,4,15,6,12,0,9,7,14,0,3,8,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step185780 : Forces 14 118 18 [1,4,0,6,12,15,9,7,14,0,3,8,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185781 : Forces 14 118 18 [1,4,17,6,12,15,9,7,14,0,3,8,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step185782 : Forces 14 118 18 [1,4,0,6,12,15,9,7,14,17,3,8,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step183583 : Forces 14 118 17 [1,4,0,6,12,15,9,7,14,0,3,8,2] [] Required := by
  refine splitGap ?_ step185780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178072 : Forces 14 118 16 [1,4,0,6,12,15,9,7,14,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step183583
  decide +kernel

theorem step178073 : Forces 14 118 16 [1,4,0,6,12,0,9,7,14,15,3,8,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step169062 : Forces 14 118 15 [1,4,0,6,12,0,9,7,14,0,3,8,2] [] Required := by
  refine splitGap ?_ step178070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178071⟩, True.intro⟩, True.intro⟩, step178072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169063 : Forces 14 118 15 [1,4,0,6,12,0,9,7,0,14,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x5c94a04a4e446314318824418820c2),(1666,p 0x94a4318c)] ?_
  decide +kernel

theorem step151816 : Forces 14 118 14 [1,4,0,6,12,0,9,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step169059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169060⟩, True.intro⟩, True.intro⟩, step169061⟩, True.intro⟩, True.intro⟩, step169062⟩, step169063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116391 : Forces 14 118 13 [1,4,0,6,12,0,9,7,0,0,3,8,2] [] Required := by
  refine advance 10 13 ?_ step151816
  decide +kernel

theorem step116392 : Forces 14 118 13 [1,4,0,6,0,12,9,7,0,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xdae4a5025271e314824418820c2),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step116393 : Forces 14 118 13 [1,4,0,6,0,0,9,7,12,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cb52489a314824418820c2),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step116394 : Forces 14 118 13 [1,4,0,6,0,0,9,7,0,12,3,8,2] [] Required := by
  refine priced 4 [(1,p 0x5494a079a294824318818c2),(1,p 0x25291a294a)] ?_
  decide +kernel

theorem step69970 : Forces 14 118 12 [1,4,0,6,0,0,9,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step116389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116390⟩, True.intro⟩, step116391⟩, step116392⟩, True.intro⟩, True.intro⟩, step116393⟩, step116394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36928 : Forces 14 118 11 [1,4,0,6,0,0,9,7,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step69970
  decide +kernel

theorem step19537 : Forces 14 118 10 [1,4,0,6,0,0,9,7,0,0,3,8,2] [] Required := by
  refine advance 11 13 ?_ step36928
  decide +kernel

theorem step19538 : Forces 14 118 10 [1,4,0,6,0,0,0,7,9,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x366a922d482699e31482c518820c2),(2,p 0xf34529418c6),(1,p 0x79a294a)] ?_
  decide +kernel

theorem step19539 : Forces 14 118 10 [1,4,0,6,0,0,0,7,0,9,3,8,2] [] Required := by
  refine priced 7 [(1,p 0x172d28268a231482c418820c2)] ?_
  decide +kernel

theorem step10363 : Forces 14 118 9 [1,4,0,6,0,0,0,7,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step19533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19534⟩, True.intro⟩, step19535⟩, step19536⟩, step19537⟩, True.intro⟩, step19538⟩, step19539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4469 : Forces 14 118 8 [1,4,0,6,0,0,0,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step10356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10357⟩, True.intro⟩, step10358⟩, step10359⟩, step10360⟩, True.intro⟩, step10361⟩, step10362⟩, True.intro⟩, step10363⟩, True.intro⟩
  decide +kernel

end Pure14L118
