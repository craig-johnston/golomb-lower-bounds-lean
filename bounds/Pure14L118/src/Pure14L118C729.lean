import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4482 : Forces 14 118 8 [1,4,0,0,0,0,6,0,0,0,3,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6b94839344f34518828c2),(2,p 0x6cd62cdaaa9283913cd24418820c2),(2,p 0x6cd62caa6990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4483 : Forces 14 118 8 [1,4,7,0,0,0,6,0,0,0,3,0,2] [] Required := by
  refine priced 10001 [(410,p 0x366b166db5ca41c9a278c41852082902),(246,p 0x366b166d74c941c89e58a41842082102),(492,p 0x366b166d74c941c89e58841842082102),(245,p 0x366b165d54c941c89e58841842082102),(328,p 0x366b165534c841c79a2108),(164,p 0x94a4294a)] ?_
  decide +kernel

theorem step10396 : Forces 14 118 9 [1,4,0,7,0,0,6,0,0,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5ca41c9a2394834518828c2),(2,p 0x366b166d554941c89e314824418820c2),(2,p 0xd9ac5954d321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10397 : Forces 14 118 9 [1,4,8,7,0,0,6,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36dae520e4d11ca40c51852882942),(62,p 0x1b358b36baa4a0e4511ca40a51852882942),(27,p 0x1b358b36baa4a0e44f18a40a51852882942),(418,p 0x366b166d754941c89e3148),(27,p 0x366b166d74c941c79e3148),(10,p 0x366b166534c841c79a3148),(99,p 0x366b165d34c841c79a2948),(275,p 0xd9ac5954d321071e314a),(89,p 0xd9ac5954d321071a314a),(10,p 0xd9ac5954d121071a294a),(179,p 0xd9ac59321081a294a)] ?_
  decide +kernel

theorem step10398 : Forces 14 118 9 [1,4,0,7,8,0,6,0,0,0,3,0,2] [] Required := by
  refine priced 4999 [(345,p 0x1b358b36dae520e4c8314398834518828c2),(172,p 0x1b358b36baa4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10399 : Forces 14 118 9 [1,4,0,7,0,8,6,0,0,0,3,0,2] [] Required := by
  refine priced 10004 [(364,p 0x1b358b36dae520e250622394834518828c2),(363,p 0x1b358b36ba64a0e25061e39482c418820c2),(637,p 0x1b358b36ba64a0e21061e314824418820c2),(272,p 0x366b164c8420294a)] ?_
  decide +kernel

theorem step19603 : Forces 14 118 10 [1,4,0,7,0,0,6,8,0,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19604 : Forces 14 118 10 [1,4,9,7,0,0,6,8,0,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step19605 : Forces 14 118 10 [1,4,0,7,9,0,6,8,0,0,3,0,2] [] Required := by
  refine priced 4999 [(345,p 0xd9ac59b6cb4a0524e4c8314398834518828c2),(172,p 0xd9ac59b5ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19606 : Forces 14 118 10 [1,4,0,7,0,9,6,8,0,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(1,p 0xd9ac59b5c94a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step19607 : Forces 14 118 10 [1,4,0,7,0,0,6,8,9,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac59b354918a40b51c9a6414834518828c2),(1,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step19608 : Forces 14 118 10 [1,4,0,7,0,0,6,8,0,9,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96940a49c9a2394834518828c2),(1,p 0xd9ac58d628a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step19609 : Forces 14 118 10 [1,4,0,7,0,0,6,8,0,0,3,9,2] [] Required := by
  refine collision 6 8 10 13 14 ?_
  decide +kernel

theorem step10400 : Forces 14 118 9 [1,4,0,7,0,0,6,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step19603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19604⟩, True.intro⟩, step19605⟩, step19606⟩, True.intro⟩, True.intro⟩, step19607⟩, step19608⟩, True.intro⟩, step19609⟩, True.intro⟩
  decide +kernel

theorem step19610 : Forces 14 118 10 [1,4,0,7,0,0,6,0,8,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19611 : Forces 14 118 10 [1,4,9,7,0,0,6,0,8,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step19612 : Forces 14 118 10 [1,4,0,7,9,0,6,0,8,0,3,0,2] [] Required := by
  refine priced 9998 [(690,p 0xd9ac59b35492e520e4c8314398834518828c2),(344,p 0xd9ac59b2d492a4a0e4c831439882c518828c2),(345,p 0xc6304210)] ?_
  decide +kernel

theorem step19613 : Forces 14 118 10 [1,4,0,7,0,9,6,0,8,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35492e520e250622394834518828c2),(454,p 0xd9ac59b2d49264a0e25061e394824418820c2),(455,p 0xd9ac5992d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19614 : Forces 14 118 10 [1,4,0,7,0,0,6,9,8,0,3,0,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ac59b354916a40a51c9a239482c518828c2),(666,p 0x366b165cb52489e314824418820c2)] ?_
  decide +kernel

theorem step19615 : Forces 14 118 10 [1,4,0,7,0,0,6,0,8,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step37002 : Forces 14 118 11 [1,4,0,7,0,0,6,0,8,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37003 : Forces 14 118 11 [1,4,10,7,0,0,6,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37004 : Forces 14 118 11 [1,4,0,7,10,0,6,0,8,0,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492e4a0e4c831439882c518828c2),(278,p 0x1b2d49264a0e44731439882c518828c2),(556,p 0x8420318c),(555,p 0x4210)] ?_
  decide +kernel

theorem step37005 : Forces 14 118 11 [1,4,0,7,0,10,6,0,8,0,3,9,2] [] Required := by
  refine priced 10002 [(357,p 0x1b35492e4a0e25062239482c518828c2),(357,p 0x1b2d49264a0e25061e39482c418820c2),(715,p 0x1b2d49264a0e25061e314824418820c2),(357,p 0x8420294a)] ?_
  decide +kernel

theorem step37006 : Forces 14 118 11 [1,4,0,7,0,0,6,10,8,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step37007 : Forces 14 118 11 [1,4,0,7,0,0,6,0,8,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step19616 : Forces 14 118 10 [1,4,0,7,0,0,6,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step37002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37003⟩, True.intro⟩, step37004⟩, step37005⟩, True.intro⟩, step37006⟩, True.intro⟩, step37007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10401 : Forces 14 118 9 [1,4,0,7,0,0,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step19610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19611⟩, True.intro⟩, step19612⟩, step19613⟩, True.intro⟩, step19614⟩, True.intro⟩, step19615⟩, True.intro⟩, step19616⟩, True.intro⟩
  decide +kernel

theorem step10402 : Forces 14 118 9 [1,4,0,7,0,0,6,0,0,8,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b1ac51b5ca41c9a2394834518828c2),(1,p 0x1b358b1ac51554941c89e314824418820c2)] ?_
  decide +kernel

theorem step10403 : Forces 14 118 9 [1,4,0,7,0,0,6,0,0,0,3,8,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca41c9a239482c518828c2),(435,p 0x6d74c941c89e31482c418820c2),(434,p 0x6d74c941c89e314824418820c2),(435,p 0x9a2420e34529418c6),(435,p 0x1321081a294a)] ?_
  decide +kernel

theorem step4484 : Forces 14 118 8 [1,4,0,7,0,0,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step10396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10397⟩, True.intro⟩, step10398⟩, step10399⟩, True.intro⟩, step10400⟩, step10401⟩, step10402⟩, True.intro⟩, step10403⟩, True.intro⟩
  decide +kernel

theorem step4485 : Forces 14 118 8 [1,4,0,0,7,0,6,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x366b166db5c941c990628f2c518828c2),(834,p 0x366b165d34c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step4486 : Forces 14 118 8 [1,4,0,0,0,7,6,0,0,0,3,0,2] [] Required := by
  refine priced 10002 [(127,p 0x366b166db5ca41c4a0c4cf34518828c2),(126,p 0x366b166db5c941c4a0c44f34518828c2),(127,p 0x366b166db54941c4a0c44f2c418820c2),(126,p 0x366b166d94c941c4a0c44f2c418820c2),(760,p 0x366b166d74c941c4a0c3cd24418820c2),(253,p 0x1b358b2e9a6420e3cb1c318818c2),(127,p 0x1b358b2e9a2420e3491c318818c2)] ?_
  decide +kernel

theorem step10404 : Forces 14 118 9 [1,4,0,0,0,0,6,7,0,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d2814939344f34518828c2),(2,p 0x366b166d529281293913cd24418820c2),(2,p 0x1b358b2a992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10405 : Forces 14 118 9 [1,4,8,0,0,0,6,7,0,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step19617 : Forces 14 118 10 [1,4,0,8,0,0,6,7,0,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19618 : Forces 14 118 10 [1,4,9,8,0,0,6,7,0,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step19619 : Forces 14 118 10 [1,4,0,8,9,0,6,7,0,0,3,0,2] [] Required := by
  refine priced 4999 [(345,p 0xd9ac59b6cb4a0524e4c8314398834518828c2),(172,p 0xd9ac59b5ca4a04a4e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19620 : Forces 14 118 10 [1,4,0,8,0,9,6,7,0,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(1,p 0xd9ac59b5c94a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step19621 : Forces 14 118 10 [1,4,0,8,0,0,6,7,9,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac59b354918a40b51c9a6414834518828c2),(1,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step19622 : Forces 14 118 10 [1,4,0,8,0,0,6,7,0,9,3,0,2] [] Required := by
  refine priced 16 [(1,p 0xd9ac58d628d96940a49c9a2394834518828c2),(1,p 0xd9ac58d628a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step37008 : Forces 14 118 11 [1,4,0,8,0,0,6,7,0,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step37009 : Forces 14 118 11 [1,4,10,8,0,0,6,7,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37010 : Forces 14 118 11 [1,4,0,8,10,0,6,7,0,0,3,9,2] [] Required := by
  refine priced 25 [(1,p 0x1b6cb4a0524e4c831441882c518828c2),(1,p 0x1b5cb4a04a4e4c831439882c518828c2),(1,p 0x1b5c94a04a4e44731431882c418820c2),(1,p 0x4a52)] ?_
  decide +kernel

theorem step37011 : Forces 14 118 11 [1,4,0,8,0,10,6,7,0,0,3,9,2] [] Required := by
  refine priced 10002 [(556,p 0x1b5c94a04a4e252622394824418820c2),(555,p 0x1b5c94a04a4e25261e314824418820c2),(556,p 0xdae4a5025271e314824418820c2),(555,p 0x94a4294a)] ?_
  decide +kernel

theorem step37012 : Forces 14 118 11 [1,4,0,8,0,0,6,7,10,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step37013 : Forces 14 118 11 [1,4,0,8,0,0,6,7,0,10,3,9,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step19623 : Forces 14 118 10 [1,4,0,8,0,0,6,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step37008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37009⟩, True.intro⟩, step37010⟩, step37011⟩, True.intro⟩, True.intro⟩, step37012⟩, step37013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10406 : Forces 14 118 9 [1,4,0,8,0,0,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step19617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19618⟩, True.intro⟩, step19619⟩, step19620⟩, True.intro⟩, True.intro⟩, step19621⟩, step19622⟩, True.intro⟩, step19623⟩, True.intro⟩
  decide +kernel

theorem step10407 : Forces 14 118 9 [1,4,0,0,8,0,6,7,0,0,3,0,2] [] Required := by
  refine priced 10000 [(392,p 0x1b358b36d96940b49c99062912c518828c2),(147,p 0x1b358b36d96940b49c990628f2c518828c2),(196,p 0x1b358b36b94940949c890628f2c518828c2),(1030,p 0xd9ac5974c94a078c628b1c318818c2),(98,p 0x366b1655325280c630b1c318818c2)] ?_
  decide +kernel

theorem step10408 : Forces 14 118 9 [1,4,0,0,0,8,6,7,0,0,3,0,2] [] Required := by
  refine priced 100 [(1,p 0x1b358b36d9a940b49c5a4c4d344718838c2),(4,p 0x1b358b36b96940949c4a4c44f24418820c2),(1,p 0x1b358b36b96940949c4a4c44d24418820c2),(2,p 0x1b358b36a94940949c4a4c44d24418820c2),(2,p 0x1b358b36a92940949c4a4c44d24418820c2),(2,p 0xd9ac59b5494a04a4e3cd24418820c2),(6,p 0x6cd62cba64a503491c318818c2)] ?_
  decide +kernel

theorem step10409 : Forces 14 118 9 [1,4,0,0,0,0,6,7,8,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step10410 : Forces 14 118 9 [1,4,0,0,0,0,6,7,0,8,3,0,2] [] Required := by
  refine priced 10003 [(53,p 0x1b358b1ac51b352816939344f34518828c2),(53,p 0x1b358b1ac51b2d2816939344f34518828c2),(107,p 0x1b358b1ac51b2d2814939344f34518828c2),(53,p 0x1b358b1ac51b2d2814939344f2c518828c2),(53,p 0x1b358b1ac51b2d281493913cd2c518828c2),(213,p 0x1b358b1ac51729281293913cd24418820c2),(745,p 0x1b358b1ac51529281293913cd24418820c2),(53,p 0x1b358b1ac51529281293913cb24418820c2),(213,p 0x1b358b1ac51529281293913cb24318818c2)] ?_
  decide +kernel

theorem step10411 : Forces 14 118 9 [1,4,0,0,0,0,6,7,0,0,3,8,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step4487 : Forces 14 118 8 [1,4,0,0,0,0,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step10404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10405⟩, step10406⟩, step10407⟩, step10408⟩, True.intro⟩, True.intro⟩, step10409⟩, step10410⟩, True.intro⟩, step10411⟩, True.intro⟩
  decide +kernel

theorem step10412 : Forces 14 118 9 [1,4,0,0,0,0,6,0,7,0,3,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524b94839344f34518828c2),(2,p 0x366b166ca524a9283913cd24418820c2),(2,p 0xd9ac58a528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step10413 : Forces 14 118 9 [1,4,8,0,0,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 5 [(1,p 0x1b358b325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step19624 : Forces 14 118 10 [1,4,0,8,0,0,6,0,7,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19625 : Forces 14 118 10 [1,4,9,8,0,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step19626 : Forces 14 118 10 [1,4,0,8,9,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 9998 [(690,p 0xd9ac59b35492e520e4c8314398834518828c2),(344,p 0xd9ac59b2d492a4a0e4c831439882c518828c2),(345,p 0xc6304210)] ?_
  decide +kernel

theorem step19627 : Forces 14 118 10 [1,4,0,8,0,9,6,0,7,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35492e520e250622394834518828c2),(454,p 0xd9ac59b2d49264a0e25061e394824418820c2),(455,p 0xd9ac5992d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19628 : Forces 14 118 10 [1,4,0,8,0,0,6,9,7,0,3,0,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ac59b354916a40a51c9a239482c518828c2),(666,p 0x366b165cb52489e314824418820c2)] ?_
  decide +kernel

theorem step19629 : Forces 14 118 10 [1,4,0,8,0,0,6,0,7,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step37014 : Forces 14 118 11 [1,4,0,8,0,0,6,0,7,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37015 : Forces 14 118 11 [1,4,10,8,0,0,6,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37016 : Forces 14 118 11 [1,4,0,8,10,0,6,0,7,0,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492e4a0e4c831439882c518828c2),(278,p 0x1b2d49264a0e44731439882c518828c2),(556,p 0x8420318c),(555,p 0x4210)] ?_
  decide +kernel

theorem step37017 : Forces 14 118 11 [1,4,0,8,0,10,6,0,7,0,3,9,2] [] Required := by
  refine priced 10002 [(357,p 0x1b35492e4a0e25062239482c518828c2),(357,p 0x1b2d49264a0e25061e39482c418820c2),(715,p 0x1b2d49264a0e25061e314824418820c2),(357,p 0x8420294a)] ?_
  decide +kernel

theorem step37018 : Forces 14 118 11 [1,4,0,8,0,0,6,10,7,0,3,9,2] [] Required := by
  refine priced 9999 [(769,p 0x1b354916a40a51c9a239482c518828c2),(513,p 0x5ca52489a294824418820c2),(769,p 0x1a294a),(257,p 0x318c)] ?_
  decide +kernel

theorem step37019 : Forces 14 118 11 [1,4,0,8,0,0,6,0,7,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step19630 : Forces 14 118 10 [1,4,0,8,0,0,6,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step37014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37015⟩, True.intro⟩, step37016⟩, step37017⟩, True.intro⟩, step37018⟩, True.intro⟩, step37019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10414 : Forces 14 118 9 [1,4,0,8,0,0,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step19624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19625⟩, True.intro⟩, step19626⟩, step19627⟩, True.intro⟩, step19628⟩, True.intro⟩, step19629⟩, True.intro⟩, step19630⟩, True.intro⟩
  decide +kernel

theorem step19631 : Forces 14 118 10 [1,4,0,0,8,0,6,0,7,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19632 : Forces 14 118 10 [1,4,9,0,8,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 10000 [(156,p 0xd9ac59b35492e520e4c831478c41852082902),(469,p 0xd9ac59b35492e4a0e4c831468a41852082902),(469,p 0xd9ac5972d49264a0e3c731458841842082102),(468,p 0x366b165ca524990838f1cc5162106),(313,p 0x366b16294a26420e3c63142108)] ?_
  decide +kernel

theorem step19633 : Forces 14 118 10 [1,4,0,9,8,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 9998 [(690,p 0xd9ac59b35492e520e4c8314398834518828c2),(344,p 0xd9ac59b2d492a4a0e4c831439882c518828c2),(345,p 0xc6304210)] ?_
  decide +kernel

theorem step19634 : Forces 14 118 10 [1,4,0,0,8,9,6,0,7,0,3,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b35492e520e250610828f34518828c2),(1,p 0xd9ac58b528990838b1c318818c2)] ?_
  decide +kernel

theorem step19635 : Forces 14 118 10 [1,4,0,0,8,0,6,9,7,0,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0xd9ac59b354916a40b51c992628f2c518828c2),(715,p 0xd9ac58b52878c628b24318818c2),(178,p 0x6cd62c78c628b1c318818c2),(179,p 0x366b1618c61618c6)] ?_
  decide +kernel

theorem step19636 : Forces 14 118 10 [1,4,0,0,8,0,6,0,7,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step37020 : Forces 14 118 11 [1,4,0,0,8,0,6,0,7,0,3,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step37021 : Forces 14 118 11 [1,4,10,0,8,0,6,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step37022 : Forces 14 118 11 [1,4,0,10,8,0,6,0,7,0,3,9,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492e4a0e4c831439882c518828c2),(278,p 0x1b2d49264a0e44731439882c518828c2),(556,p 0x8420318c),(555,p 0x4210)] ?_
  decide +kernel

theorem step37023 : Forces 14 118 11 [1,4,0,0,8,10,6,0,7,0,3,9,2] [] Required := by
  refine priced 10000 [(278,p 0x1b35492e4a0e250612828f2c518828c2),(555,p 0x1b35492a4a0e250610828f2c518828c2),(278,p 0x5ca524992838b1c318818c2),(278,p 0x5ca524990838b1c318818c2),(278,p 0xb528990838b1c318818c2)] ?_
  decide +kernel

theorem step37024 : Forces 14 118 11 [1,4,0,0,8,0,6,10,7,0,3,9,2] [] Required := by
  refine priced 25 [(2,p 0x1b354916a40a51c990628f2c518828c2),(1,p 0xb52878e628b24318818c2),(1,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step37025 : Forces 14 118 11 [1,4,0,0,8,0,6,0,7,10,3,9,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19637 : Forces 14 118 10 [1,4,0,0,8,0,6,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step37020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37021⟩, step37022⟩, True.intro⟩, step37023⟩, True.intro⟩, step37024⟩, True.intro⟩, step37025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10415 : Forces 14 118 9 [1,4,0,0,8,0,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step19631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19632⟩, step19633⟩, True.intro⟩, step19634⟩, True.intro⟩, step19635⟩, True.intro⟩, step19636⟩, True.intro⟩, step19637⟩, True.intro⟩
  decide +kernel

theorem step19638 : Forces 14 118 10 [1,4,0,0,0,8,6,0,7,0,3,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19639 : Forces 14 118 10 [1,4,9,0,0,8,6,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step19640 : Forces 14 118 10 [1,4,0,9,0,8,6,0,7,0,3,0,2] [] Required := by
  refine priced 10004 [(455,p 0xd9ac59b35492e520e250622394834518828c2),(454,p 0xd9ac59b2d49264a0e25061e394824418820c2),(455,p 0xd9ac5992d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step19641 : Forces 14 118 10 [1,4,0,0,9,8,6,0,7,0,3,0,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ac59b35492e4a0e250612828f34518828c2),(385,p 0x366b165cb524990838b1c318818c2),(384,p 0xd9ac58b528990838b1c318818c2)] ?_
  decide +kernel

theorem step19642 : Forces 14 118 10 [1,4,0,0,0,8,6,9,7,0,3,0,2] [] Required := by
  refine priced 10000 [(261,p 0xd9ac59b35491aa40d51c5a8c4d33c618830c2),(87,p 0x6cd62cd9aa48b520528e4cf2c418820c2),(782,p 0x366b165cb52452903cd24418820c2),(435,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step19643 : Forces 14 118 10 [1,4,0,0,0,8,6,0,7,9,3,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c4a0c44f34518828c2),(2,p 0x6cd62c6b1454941c420c3cd24418820c2),(2,p 0x1b358b26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19644 : Forces 14 118 10 [1,4,0,0,0,8,6,0,7,0,3,9,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step10416 : Forces 14 118 9 [1,4,0,0,0,8,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step19638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19639⟩, step19640⟩, step19641⟩, True.intro⟩, True.intro⟩, step19642⟩, True.intro⟩, step19643⟩, True.intro⟩, step19644⟩, True.intro⟩
  decide +kernel

theorem step10417 : Forces 14 118 9 [1,4,0,0,0,0,6,8,7,0,3,0,2] [] Required := by
  refine priced 10002 [(179,p 0x1b358b366a9235481aa3954d33c618830c2),(119,p 0x1b358b366a92354816a3934d134518828c2),(178,p 0x1b358b366a922d4814a39344f34518828c2),(119,p 0x1b358b366a922d4814a39344f2c518828c2),(119,p 0x6cd62cb94a49134b24318818c2),(298,p 0x6cd62cb94a4912cb24318818c2),(119,p 0x1b358b16a50f2cb1c318818c2),(536,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step10418 : Forces 14 118 9 [1,4,0,0,0,0,6,0,7,8,3,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624b94839344f34518828c2),(2,p 0xd9ac58d628a9283913cd24418820c2),(2,p 0x6cd62c990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step19645 : Forces 14 118 10 [1,4,0,0,0,0,6,0,7,0,3,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step19646 : Forces 14 118 10 [1,4,9,0,0,0,6,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step19647 : Forces 14 118 10 [1,4,0,9,0,0,6,0,7,0,3,8,2] [] Required := by
  refine priced 16 [(1,p 0x366a925c941c99e39482c518828c2),(1,p 0x365a924c941c89e294824418820c2),(1,p 0x421034529418c6),(2,p 0x21081a294a)] ?_
  decide +kernel

theorem step116407 : Forces 14 118 13 [1,4,0,0,9,0,6,0,7,0,3,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step116408 : Forces 14 118 13 [1,4,12,0,9,0,6,0,7,0,3,8,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e3c731458841842082102),(714,p 0xb52899083873182108),(2143,p 0x1084063182108)] ?_
  decide +kernel

theorem step116409 : Forces 14 118 13 [1,4,0,12,9,0,6,0,7,0,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e4a0e4c831439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step169078 : Forces 14 118 15 [1,4,0,0,9,12,6,0,7,0,3,8,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step169079 : Forces 14 118 15 [1,4,14,0,9,12,6,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step178094 : Forces 14 118 16 [1,4,0,14,9,12,6,0,7,0,3,8,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step183593 : Forces 14 118 17 [1,4,15,14,9,12,6,0,7,0,3,8,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step183594 : Forces 14 118 17 [1,4,15,14,9,12,6,16,7,0,3,8,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step183595 : Forces 14 118 17 [1,4,15,14,9,12,6,0,7,16,3,8,2] [] Required := by
  refine collision 2 4 9 13 29 ?_
  decide +kernel

theorem step178095 : Forces 14 118 16 [1,4,15,14,9,12,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step183593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183594⟩, True.intro⟩, step183595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178096 : Forces 14 118 16 [1,4,0,14,9,12,6,15,7,0,3,8,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step178097 : Forces 14 118 16 [1,4,0,14,9,12,6,0,7,15,3,8,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step169080 : Forces 14 118 15 [1,4,0,14,9,12,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step178094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178096⟩, True.intro⟩, step178097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169081 : Forces 14 118 15 [1,4,0,0,9,12,6,14,7,0,3,8,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step169082 : Forces 14 118 15 [1,4,0,0,9,12,6,0,7,14,3,8,2] [] Required := by
  refine collision 4 7 9 13 27 ?_
  decide +kernel

theorem step151849 : Forces 14 118 14 [1,4,0,0,9,12,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step169078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169079⟩, step169080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169081⟩, True.intro⟩, step169082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116410 : Forces 14 118 13 [1,4,0,0,9,12,6,0,7,0,3,8,2] [] Required := by
  refine advance 10 13 ?_ step151849
  decide +kernel

theorem step116411 : Forces 14 118 13 [1,4,0,0,9,0,6,12,7,0,3,8,2] [] Required := by
  refine priced 10003 [(667,p 0x1b354918a40b51c990628f2c518828c2),(666,p 0xb52878c628b1c318818c2),(2000,p 0x18c61218c6)] ?_
  decide +kernel

theorem step116412 : Forces 14 118 13 [1,4,0,0,9,0,6,0,7,12,3,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69993 : Forces 14 118 12 [1,4,0,0,9,0,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step116407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116408⟩, step116409⟩, True.intro⟩, step116410⟩, True.intro⟩, step116411⟩, True.intro⟩, step116412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37026 : Forces 14 118 11 [1,4,0,0,9,0,6,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step69993
  decide +kernel

theorem step19648 : Forces 14 118 10 [1,4,0,0,9,0,6,0,7,0,3,8,2] [] Required := by
  refine advance 11 13 ?_ step37026
  decide +kernel

theorem step19649 : Forces 14 118 10 [1,4,0,0,0,9,6,0,7,0,3,8,2] [] Required := by
  refine priced 8 [(1,p 0x366a924c941c4a0c3cd24418820c2),(2,p 0x842059218c6),(1,p 0x294a)] ?_
  decide +kernel

theorem step19650 : Forces 14 118 10 [1,4,0,0,0,0,6,9,7,0,3,8,2] [] Required := by
  refine priced 9999 [(714,p 0x366a92354814a3934cf34518828c2),(715,p 0x14a50d2c91c318818c2),(714,p 0x1a59218c6),(714,p 0x63182108)] ?_
  decide +kernel

theorem step19651 : Forces 14 118 10 [1,4,0,0,0,0,6,0,7,9,3,8,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step10419 : Forces 14 118 9 [1,4,0,0,0,0,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step19645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19646⟩, step19647⟩, step19648⟩, step19649⟩, True.intro⟩, step19650⟩, True.intro⟩, step19651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4488 : Forces 14 118 8 [1,4,0,0,0,0,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step10412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10413⟩, step10414⟩, step10415⟩, step10416⟩, True.intro⟩, step10417⟩, True.intro⟩, step10418⟩, True.intro⟩, step10419⟩, True.intro⟩
  decide +kernel

theorem step4489 : Forces 14 118 8 [1,4,0,0,0,0,6,0,0,7,3,0,2] [] Required := by
  refine priced 10001 [(541,p 0x366b16358a36b94839344f34518828c2),(270,p 0x366b16358a2ea94839144d2c418820c2),(270,p 0x366b16358a2ea9283913cb24418820c2),(270,p 0x366b16358a2a89083913cb24318818c2)] ?_
  decide +kernel

theorem step4490 : Forces 14 118 8 [1,4,0,0,0,0,6,0,0,0,3,7,2] [] Required := by
  refine priced 10002 [(714,p 0xdae99283913cd24418820c2),(357,p 0xdae992838f3cb24418820c2),(358,p 0xdae992838f3cb24318818c2),(714,p 0xba6990838f34b1c318818c2),(714,p 0x4c84206962108),(714,p 0x132108162108)] ?_
  decide +kernel

theorem step2025 : Forces 14 118 7 [1,4,0,0,0,0,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step4482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4483⟩, step4484⟩, step4485⟩, step4486⟩, True.intro⟩, step4487⟩, step4488⟩, step4489⟩, True.intro⟩, step4490⟩, True.intro⟩
  decide +kernel

theorem step4491 : Forces 14 118 8 [1,4,0,0,0,0,0,6,0,0,3,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb65a5055344f34518828c2),(2,p 0x6cd62cdaa52504d13cd24418820c2),(2,p 0x6cd62caa64a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4492 : Forces 14 118 8 [1,4,7,0,0,0,0,6,0,0,3,0,2] [] Required := by
  refine priced 9998 [(833,p 0x366b166d72d282a9a268a41852082902),(1250,p 0xd9ac5974c94a089a6922106)] ?_
  decide +kernel

end Pure14L118
