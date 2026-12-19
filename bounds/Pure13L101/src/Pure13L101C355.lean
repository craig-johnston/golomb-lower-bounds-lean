import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12301 : Forces 13 101 8 [1,3,0,0,0,0,2,0,6,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12302 : Forces 13 101 8 [1,3,7,0,0,0,2,0,6,0,0,5] [] Required := by
  refine priced 10002 [(161,p 0xcb2629264c41cbaa88e41872083902),(162,p 0xcb262925cb41c9a678a41852082902),(1129,p 0xcb25a924c941c79e58841842082102),(322,p 0xc94a51121071e294a),(323,p 0xb5ac294a)] ?_
  decide +kernel

theorem step12303 : Forces 13 101 8 [1,3,0,7,0,0,2,0,6,0,0,5] [] Required := by
  refine priced 10002 [(76,p 0xcb2629264c41c9a239482c518828c2),(227,p 0xcb2629254a41c9a239482c518828c2),(455,p 0xcb2629254a41c99e39482c518828c2),(227,p 0xcb2629254a41c99e394824418820c2),(303,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step12304 : Forces 13 101 8 [1,3,0,0,7,0,2,0,6,0,0,5] [] Required := by
  refine priced 9998 [(769,p 0xcb2629254a41c990628f2c518828c2),(385,p 0xcb262924c941c78e628b24318818c2),(384,p 0xcb252924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step12305 : Forces 13 101 8 [1,3,0,0,0,7,2,0,6,0,0,5] [] Required := by
  refine priced 10000 [(102,p 0xcb2629264c41c620c5533c718838c2),(40,p 0xcb2629264a41c520c4cf3c618830c2),(163,p 0xcb262924c941c4a0c3cf24418820c2),(1077,p 0xcb262924c941c4a0c3cd24418820c2),(488,p 0xc94a50629418c6),(20,p 0x18b58529418c6)] ?_
  decide +kernel

theorem step12306 : Forces 13 101 8 [1,3,0,0,0,0,2,7,6,0,0,5] [] Required := by
  refine priced 9999 [(465,p 0xcb26292314816a3954cf2c518828c2),(465,p 0x659314918a41344f2c518828c2),(233,p 0xc94a5112c91c318818c2)] ?_
  decide +kernel

theorem step12307 : Forces 13 101 8 [1,3,0,0,0,0,2,0,6,7,0,5] [] Required := by
  refine priced 9997 [(77,p 0xc98b50c5a4c9883954cf2c518828c2),(461,p 0xc98b50c5a4a94839344f2c518828c2),(77,p 0xc98b50c5a4a9483913cd2c418820c2),(385,p 0xc98b50c5a499283913cd24418820c2),(77,p 0xc98b50c5a499283913cb24418820c2),(461,p 0xc98b50b5a4992838f3cb24318818c2)] ?_
  decide +kernel

theorem step26927 : Forces 13 101 9 [1,3,0,0,0,0,2,0,6,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step26928 : Forces 13 101 9 [1,3,8,0,0,0,2,0,6,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step26929 : Forces 13 101 9 [1,3,0,8,0,0,2,0,6,0,7,5] [] Required := by
  refine priced 9999 [(156,p 0x3262925ca41c9a239482c518828c2),(469,p 0x32629254a41c9a239482c518828c2),(156,p 0x32629254a41c9a239482c418820c2),(78,p 0x32629254a41c89e314824418820c2),(391,p 0x3262924c941c89e314824418820c2),(78,p 0x3262924c941c796294824418820c2)] ?_
  decide +kernel

theorem step26930 : Forces 13 101 9 [1,3,0,0,8,0,2,0,6,0,7,5] [] Required := by
  refine priced 13 [(1,p 0x32629254a41c990628f2c518828c2),(1,p 0x325a924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step26931 : Forces 13 101 9 [1,3,0,0,0,8,2,0,6,0,7,5] [] Required := by
  refine priced 9999 [(204,p 0x32629264c41c5a0c5513c718838c2),(204,p 0x32629254a41c4a0c44f2c418820c2),(612,p 0x3262924c941c420c3cd24418820c2),(204,p 0x325a924c941c420c3cb24418820c2),(205,p 0x17294922420e3c91c318818c2)] ?_
  decide +kernel

theorem step26932 : Forces 13 101 9 [1,3,0,0,0,0,2,8,6,0,7,5] [] Required := by
  refine priced 9996 [(312,p 0x326292314818a3954cf2c518828c2),(625,p 0x19314918a41344f2c518828c2),(313,p 0x14a5112c91c318818c2)] ?_
  decide +kernel

theorem step26933 : Forces 13 101 9 [1,3,0,0,0,0,2,0,6,8,7,5] [] Required := by
  refine priced 10003 [(278,p 0xc98839344f2c518828c2),(1111,p 0x99283913cd24418820c2),(278,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12308 : Forces 13 101 8 [1,3,0,0,0,0,2,0,6,0,7,5] [] Required := by
  refine splitGap ?_ step26927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26928⟩, step26929⟩, step26930⟩, step26931⟩, True.intro⟩, step26932⟩, True.intro⟩, step26933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5436 : Forces 13 101 7 [1,3,0,0,0,0,2,0,6,0,0,5] [] Required := by
  refine splitGap ?_ step12301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12302⟩, step12303⟩, step12304⟩, step12305⟩, True.intro⟩, step12306⟩, True.intro⟩, step12307⟩, step12308⟩, True.intro⟩
  decide +kernel

theorem step12309 : Forces 13 101 8 [1,3,0,0,0,0,2,0,0,6,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12310 : Forces 13 101 8 [1,3,7,0,0,0,2,0,0,6,0,5] [] Required := by
  refine priced 9999 [(69,p 0xc98b51964c41cbaa88e41872083902),(139,p 0xc98b51954a41c8a278a41852082902),(556,p 0xc98b51954a41c89e78a41852082902),(139,p 0xc98b51954a41c89e58a41842082102),(69,p 0xc98b51544841c79e58841842082102),(695,p 0xc96b51544841c7962108),(625,p 0x325ad44d121071e294a)] ?_
  decide +kernel

theorem step12311 : Forces 13 101 8 [1,3,0,7,0,0,2,0,0,6,0,5] [] Required := by
  refine priced 10000 [(667,p 0xc98b5195ca41c9a239482c518828c2),(666,p 0xc98b5174c941c89e314824418820c2)] ?_
  decide +kernel

theorem step12312 : Forces 13 101 8 [1,3,0,0,7,0,2,0,0,6,0,5] [] Required := by
  refine priced 10003 [(385,p 0xc98b5195cb41c990628f2c518828c2),(384,p 0xc98b51954a41c890628f2c518828c2),(193,p 0xc98b51954a41c890628b2c418820c2),(576,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step12313 : Forces 13 101 8 [1,3,0,0,0,7,2,0,0,6,0,5] [] Required := by
  refine priced 10006 [(132,p 0xc98b51964c41c5a0c4d13c718838c2),(219,p 0xc98b51954a41c4a0c44f24418820c2),(614,p 0xc98b5194c941c420c3cd24418820c2),(219,p 0xc98b5174c941c420c3cd24418820c2),(88,p 0xc98b5154c941c420c3cb24418820c2),(395,p 0xc98b51544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step12314 : Forces 13 101 8 [1,3,0,0,0,0,2,7,0,6,0,5] [] Required := by
  refine priced 10000 [(789,p 0xc98b5192d2816939344f2c518828c2),(264,p 0xc98b51525281293913cb24418820c2),(263,p 0x19316a12948f2c91c318818c2),(526,p 0x192d6a1e59218c6)] ?_
  decide +kernel

theorem step12315 : Forces 13 101 8 [1,3,0,0,0,0,2,0,7,6,0,5] [] Required := by
  refine priced 9997 [(77,p 0xc98b50c5a4c9883954cf2c518828c2),(461,p 0xc98b50c5a4a94839344f2c518828c2),(77,p 0xc98b50c5a4a9483913cd2c418820c2),(385,p 0xc98b50c5a499283913cd24418820c2),(77,p 0xc98b50c5a499283913cb24418820c2),(461,p 0xc98b50b5a4992838f3cb24318818c2)] ?_
  decide +kernel

theorem step26934 : Forces 13 101 9 [1,3,0,0,0,0,2,0,0,6,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step26935 : Forces 13 101 9 [1,3,8,0,0,0,2,0,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step58514 : Forces 13 101 10 [1,3,0,8,0,0,2,0,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step58515 : Forces 13 101 10 [1,3,9,8,0,0,2,0,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step58516 : Forces 13 101 10 [1,3,0,8,9,0,2,0,0,6,7,5] [] Required := by
  refine priced 16 [(1,p 0xcaa520e44831439882c518828c2),(1,p 0xcaa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step58517 : Forces 13 101 10 [1,3,0,8,0,9,2,0,0,6,7,5] [] Required := by
  refine priced 10003 [(556,p 0xcaa520e210622394824418820c2),(555,p 0xba64a0e21061e394824418820c2),(556,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step110868 : Forces 13 101 11 [1,3,0,8,0,0,2,9,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step110869 : Forces 13 101 11 [1,3,10,8,0,0,2,9,0,6,7,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step110870 : Forces 13 101 11 [1,3,0,8,10,0,2,9,0,6,7,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step110871 : Forces 13 101 11 [1,3,0,8,0,10,2,9,0,6,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110872 : Forces 13 101 11 [1,3,0,8,0,0,2,9,10,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step58518 : Forces 13 101 10 [1,3,0,8,0,0,2,9,0,6,7,5] [] Required := by
  refine splitGap ?_ step110868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110869⟩, True.intro⟩, step110870⟩, step110871⟩, True.intro⟩, True.intro⟩, step110872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58519 : Forces 13 101 10 [1,3,0,8,0,0,2,0,9,6,7,5] [] Required := by
  refine priced 33 [(1,p 0x64c41c9a239482c518828c2),(4,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step26936 : Forces 13 101 9 [1,3,0,8,0,0,2,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step58514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58515⟩, True.intro⟩, step58516⟩, step58517⟩, True.intro⟩, step58518⟩, step58519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58520 : Forces 13 101 10 [1,3,0,0,8,0,2,0,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step58521 : Forces 13 101 10 [1,3,9,0,8,0,2,0,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step58522 : Forces 13 101 10 [1,3,0,9,8,0,2,0,0,6,7,5] [] Required := by
  refine priced 16 [(1,p 0xcaa520e44831439882c518828c2),(1,p 0xcaa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step58523 : Forces 13 101 10 [1,3,0,0,8,9,2,0,0,6,7,5] [] Required := by
  refine priced 9999 [(238,p 0xcb2620e29061482913c718838c2),(238,p 0xcb2620e29061282913c718838c2),(238,p 0x2a990838b1c318818c2),(476,p 0x2a890838b1c318818c2),(239,p 0x26890838b1c318818c2)] ?_
  decide +kernel

theorem step58524 : Forces 13 101 10 [1,3,0,0,8,0,2,9,0,6,7,5] [] Required := by
  refine priced 10002 [(667,p 0xc96940b49c990628f2c518828c2),(222,p 0xc96940a49c890628f2c518828c2),(444,p 0x94a478e628b1c318818c2),(223,p 0x25290e63091c318818c2)] ?_
  decide +kernel

theorem step58525 : Forces 13 101 10 [1,3,0,0,8,0,2,0,9,6,7,5] [] Required := by
  refine priced 10000 [(833,p 0x5cb41c890628f2c518828c2),(834,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step26937 : Forces 13 101 9 [1,3,0,0,8,0,2,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step58520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58521⟩, step58522⟩, True.intro⟩, step58523⟩, True.intro⟩, step58524⟩, step58525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26938 : Forces 13 101 9 [1,3,0,0,0,8,2,0,0,6,7,5] [] Required := by
  refine priced 10002 [(244,p 0x1954a41c4a0c44f24418820c2),(732,p 0x1954941c420c3cf24418820c2),(244,p 0x174c941c420c3cb24418820c2),(487,p 0x1544841c420c3cb24318818c2),(244,p 0x1544841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step26939 : Forces 13 101 9 [1,3,0,0,0,0,2,8,0,6,7,5] [] Required := by
  refine priced 9999 [(833,p 0x192d2816939344f2c518828c2),(417,p 0x12948f2cb1c318818c2),(417,p 0x12948f2c91c318818c2),(416,p 0x7962108)] ?_
  decide +kernel

theorem step26940 : Forces 13 101 9 [1,3,0,0,0,0,2,0,8,6,7,5] [] Required := by
  refine priced 10003 [(278,p 0xc98839344f2c518828c2),(1111,p 0x99283913cd24418820c2),(278,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12316 : Forces 13 101 8 [1,3,0,0,0,0,2,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step26934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26935⟩, step26936⟩, step26937⟩, step26938⟩, True.intro⟩, step26939⟩, step26940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5437 : Forces 13 101 7 [1,3,0,0,0,0,2,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step12309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12310⟩, step12311⟩, step12312⟩, step12313⟩, True.intro⟩, step12314⟩, step12315⟩, True.intro⟩, step12316⟩, True.intro⟩
  decide +kernel

end Pure13L101
