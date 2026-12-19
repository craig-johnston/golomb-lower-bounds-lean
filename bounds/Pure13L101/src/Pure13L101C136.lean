import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23887 : Forces 13 101 9 [1,2,0,0,0,0,5,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step23888 : Forces 13 101 9 [1,2,8,0,0,0,5,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53424 : Forces 13 101 10 [1,2,0,8,0,0,5,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53425 : Forces 13 101 10 [1,2,9,8,0,0,5,7,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170006 : Forces 13 101 12 [1,2,0,8,9,0,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170007 : Forces 13 101 12 [1,2,11,8,9,0,5,7,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step350718 : Forces 13 101 14 [1,2,0,8,9,11,5,7,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350719 : Forces 13 101 14 [1,2,13,8,9,11,5,7,0,0,6,4] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step350720 : Forces 13 101 14 [1,2,0,8,9,11,5,7,13,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step350721 : Forces 13 101 14 [1,2,0,8,9,11,5,7,0,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step257696 : Forces 13 101 13 [1,2,0,8,9,11,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step350718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350720⟩, step350721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170008 : Forces 13 101 12 [1,2,0,8,9,11,5,7,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step257696
  decide +kernel

theorem step170009 : Forces 13 101 12 [1,2,0,8,9,0,5,7,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170010 : Forces 13 101 12 [1,2,0,8,9,0,5,7,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104408 : Forces 13 101 11 [1,2,0,8,9,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step170006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170007⟩, True.intro⟩, True.intro⟩, step170008⟩, True.intro⟩, True.intro⟩, step170009⟩, step170010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53426 : Forces 13 101 10 [1,2,0,8,9,0,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104408
  decide +kernel

theorem step170011 : Forces 13 101 12 [1,2,0,8,0,9,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step170012 : Forces 13 101 12 [1,2,11,8,0,9,5,7,0,0,6,4] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step350722 : Forces 13 101 14 [1,2,0,8,11,9,5,7,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350723 : Forces 13 101 14 [1,2,13,8,11,9,5,7,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step350724 : Forces 13 101 14 [1,2,0,8,11,9,5,7,13,0,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step350725 : Forces 13 101 14 [1,2,0,8,11,9,5,7,0,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step257697 : Forces 13 101 13 [1,2,0,8,11,9,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step350722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350724⟩, step350725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170013 : Forces 13 101 12 [1,2,0,8,11,9,5,7,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step257697
  decide +kernel

theorem step350726 : Forces 13 101 14 [1,2,0,8,0,9,5,7,11,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350727 : Forces 13 101 14 [1,2,13,8,0,9,5,7,11,0,6,4] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step350728 : Forces 13 101 14 [1,2,0,8,13,9,5,7,11,0,6,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step350729 : Forces 13 101 14 [1,2,0,8,0,9,5,7,11,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step257698 : Forces 13 101 13 [1,2,0,8,0,9,5,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step350726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350727⟩, True.intro⟩, step350728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170014 : Forces 13 101 12 [1,2,0,8,0,9,5,7,11,0,6,4] [] Required := by
  refine advance 6 8 ?_ step257698
  decide +kernel

theorem step170015 : Forces 13 101 12 [1,2,0,8,0,9,5,7,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104409 : Forces 13 101 11 [1,2,0,8,0,9,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step170011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170012⟩, True.intro⟩, step170013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170014⟩, step170015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53427 : Forces 13 101 10 [1,2,0,8,0,9,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104409
  decide +kernel

theorem step170016 : Forces 13 101 12 [1,2,0,8,0,0,5,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170017 : Forces 13 101 12 [1,2,11,8,0,0,5,7,9,0,6,4] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step170018 : Forces 13 101 12 [1,2,0,8,11,0,5,7,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170019 : Forces 13 101 12 [1,2,0,8,0,11,5,7,9,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170020 : Forces 13 101 12 [1,2,0,8,0,0,5,7,9,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step104410 : Forces 13 101 11 [1,2,0,8,0,0,5,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step170016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170017⟩, True.intro⟩, step170018⟩, step170019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53428 : Forces 13 101 10 [1,2,0,8,0,0,5,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104410
  decide +kernel

theorem step170021 : Forces 13 101 12 [1,2,0,8,0,0,5,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step170022 : Forces 13 101 12 [1,2,11,8,0,0,5,7,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step170023 : Forces 13 101 12 [1,2,0,8,11,0,5,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step350730 : Forces 13 101 14 [1,2,0,8,0,11,5,7,0,9,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350731 : Forces 13 101 14 [1,2,13,8,0,11,5,7,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step404726 : Forces 13 101 15 [1,2,0,8,13,11,5,7,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404727 : Forces 13 101 15 [1,2,14,8,13,11,5,7,0,9,6,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step404728 : Forces 13 101 15 [1,2,0,8,13,11,5,7,14,9,6,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step350732 : Forces 13 101 14 [1,2,0,8,13,11,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step404726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350733 : Forces 13 101 14 [1,2,0,8,0,11,5,7,13,9,6,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step257699 : Forces 13 101 13 [1,2,0,8,0,11,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step350730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350731⟩, True.intro⟩, step350732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170024 : Forces 13 101 12 [1,2,0,8,0,11,5,7,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step257699
  decide +kernel

theorem step170025 : Forces 13 101 12 [1,2,0,8,0,0,5,7,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104411 : Forces 13 101 11 [1,2,0,8,0,0,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step170021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170022⟩, True.intro⟩, step170023⟩, step170024⟩, True.intro⟩, True.intro⟩, step170025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53429 : Forces 13 101 10 [1,2,0,8,0,0,5,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104411
  decide +kernel

theorem step23889 : Forces 13 101 9 [1,2,0,8,0,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step53424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53425⟩, True.intro⟩, step53426⟩, step53427⟩, True.intro⟩, True.intro⟩, step53428⟩, step53429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53430 : Forces 13 101 10 [1,2,0,0,8,0,5,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53431 : Forces 13 101 10 [1,2,9,0,8,0,5,7,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170026 : Forces 13 101 12 [1,2,0,9,8,0,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170027 : Forces 13 101 12 [1,2,11,9,8,0,5,7,0,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step350734 : Forces 13 101 14 [1,2,0,9,8,11,5,7,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350735 : Forces 13 101 14 [1,2,13,9,8,11,5,7,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step350736 : Forces 13 101 14 [1,2,0,9,8,11,5,7,13,0,6,4] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step350737 : Forces 13 101 14 [1,2,0,9,8,11,5,7,0,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step257700 : Forces 13 101 13 [1,2,0,9,8,11,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step350734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350736⟩, step350737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170028 : Forces 13 101 12 [1,2,0,9,8,11,5,7,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step257700
  decide +kernel

theorem step170029 : Forces 13 101 12 [1,2,0,9,8,0,5,7,11,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170030 : Forces 13 101 12 [1,2,0,9,8,0,5,7,0,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104412 : Forces 13 101 11 [1,2,0,9,8,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step170026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170027⟩, True.intro⟩, True.intro⟩, step170028⟩, True.intro⟩, True.intro⟩, step170029⟩, step170030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53432 : Forces 13 101 10 [1,2,0,9,8,0,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104412
  decide +kernel

theorem step170031 : Forces 13 101 12 [1,2,0,0,8,9,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step170032 : Forces 13 101 12 [1,2,11,0,8,9,5,7,0,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step350738 : Forces 13 101 14 [1,2,0,11,8,9,5,7,0,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step350739 : Forces 13 101 14 [1,2,13,11,8,9,5,7,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step350740 : Forces 13 101 14 [1,2,0,11,8,9,5,7,13,0,6,4] [] Required := by
  refine priced 10005 [(500,p 0x326292314818a38c518528a3c718838c2),(167,p 0x19314918a40b51c528c3c718838c2)] ?_
  decide +kernel

theorem step350741 : Forces 13 101 14 [1,2,0,11,8,9,5,7,0,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step257701 : Forces 13 101 13 [1,2,0,11,8,9,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step350738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350740⟩, step350741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170033 : Forces 13 101 12 [1,2,0,11,8,9,5,7,0,0,6,4] [] Required := by
  refine advance 6 8 ?_ step257701
  decide +kernel

theorem step170034 : Forces 13 101 12 [1,2,0,0,8,9,5,7,11,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e2d4614a2933c718838c2),(1250,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step170035 : Forces 13 101 12 [1,2,0,0,8,9,5,7,0,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104413 : Forces 13 101 11 [1,2,0,0,8,9,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step170031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170032⟩, step170033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170034⟩, step170035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53433 : Forces 13 101 10 [1,2,0,0,8,9,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104413
  decide +kernel

theorem step170036 : Forces 13 101 12 [1,2,0,0,8,0,5,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step170037 : Forces 13 101 12 [1,2,11,0,8,0,5,7,9,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step170038 : Forces 13 101 12 [1,2,0,11,8,0,5,7,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170039 : Forces 13 101 12 [1,2,0,0,8,11,5,7,9,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170040 : Forces 13 101 12 [1,2,0,0,8,0,5,7,9,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step104414 : Forces 13 101 11 [1,2,0,0,8,0,5,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step170036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170037⟩, step170038⟩, True.intro⟩, step170039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53434 : Forces 13 101 10 [1,2,0,0,8,0,5,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104414
  decide +kernel

theorem step170041 : Forces 13 101 12 [1,2,0,0,8,0,5,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step170042 : Forces 13 101 12 [1,2,11,0,8,0,5,7,0,9,6,4] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831468a41852082902),(715,p 0x1294863182108),(2857,p 0x63182108),(714,p 0x318c)] ?_
  decide +kernel

theorem step170043 : Forces 13 101 12 [1,2,0,11,8,0,5,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step170044 : Forces 13 101 12 [1,2,0,0,8,11,5,7,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step170045 : Forces 13 101 12 [1,2,0,0,8,0,5,7,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step104415 : Forces 13 101 11 [1,2,0,0,8,0,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step170041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170042⟩, step170043⟩, True.intro⟩, step170044⟩, True.intro⟩, True.intro⟩, step170045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53435 : Forces 13 101 10 [1,2,0,0,8,0,5,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104415
  decide +kernel

theorem step23890 : Forces 13 101 9 [1,2,0,0,8,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step53430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53431⟩, step53432⟩, True.intro⟩, step53433⟩, True.intro⟩, True.intro⟩, step53434⟩, step53435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53436 : Forces 13 101 10 [1,2,0,0,0,8,5,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step53437 : Forces 13 101 10 [1,2,9,0,0,8,5,7,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170046 : Forces 13 101 12 [1,2,0,9,0,8,5,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step170047 : Forces 13 101 12 [1,2,11,9,0,8,5,7,0,0,6,4] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step170048 : Forces 13 101 12 [1,2,0,9,11,8,5,7,0,0,6,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step404729 : Forces 13 101 15 [1,2,0,9,0,8,5,7,11,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step404730 : Forces 13 101 15 [1,2,14,9,0,8,5,7,11,0,6,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step404731 : Forces 13 101 15 [1,2,0,9,14,8,5,7,11,0,6,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step404732 : Forces 13 101 15 [1,2,0,9,0,8,5,7,11,14,6,4] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step350742 : Forces 13 101 14 [1,2,0,9,0,8,5,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step404729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404730⟩, True.intro⟩, step404731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257702 : Forces 13 101 13 [1,2,0,9,0,8,5,7,11,0,6,4] [] Required := by
  refine advance 5 7 ?_ step350742
  decide +kernel

theorem step170049 : Forces 13 101 12 [1,2,0,9,0,8,5,7,11,0,6,4] [] Required := by
  refine advance 6 8 ?_ step257702
  decide +kernel

theorem step404733 : Forces 13 101 15 [1,2,0,9,0,8,5,7,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404734 : Forces 13 101 15 [1,2,14,9,0,8,5,7,0,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step432562 : Forces 13 101 16 [1,2,0,9,14,8,5,7,0,11,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432563 : Forces 13 101 16 [1,2,15,9,14,8,5,7,0,11,6,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step432564 : Forces 13 101 16 [1,2,0,9,14,8,5,7,15,11,6,4] [] Required := by
  refine collision 3 7 8 12 36 ?_
  decide +kernel

theorem step404735 : Forces 13 101 15 [1,2,0,9,14,8,5,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step432562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404736 : Forces 13 101 15 [1,2,0,9,0,8,5,7,14,11,6,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step350743 : Forces 13 101 14 [1,2,0,9,0,8,5,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step404733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404734⟩, True.intro⟩, step404735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257703 : Forces 13 101 13 [1,2,0,9,0,8,5,7,0,11,6,4] [] Required := by
  refine advance 5 7 ?_ step350743
  decide +kernel

theorem step170050 : Forces 13 101 12 [1,2,0,9,0,8,5,7,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step257703
  decide +kernel

theorem step104416 : Forces 13 101 11 [1,2,0,9,0,8,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step170046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170047⟩, True.intro⟩, step170048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170049⟩, step170050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53438 : Forces 13 101 10 [1,2,0,9,0,8,5,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104416
  decide +kernel

theorem step53439 : Forces 13 101 10 [1,2,0,0,9,8,5,7,0,0,6,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step53440 : Forces 13 101 10 [1,2,0,0,0,8,5,7,9,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step170051 : Forces 13 101 12 [1,2,0,0,0,8,5,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step170052 : Forces 13 101 12 [1,2,11,0,0,8,5,7,0,9,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step404737 : Forces 13 101 15 [1,2,0,11,0,8,5,7,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404738 : Forces 13 101 15 [1,2,14,11,0,8,5,7,0,9,6,4] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step444616 : Forces 13 101 17 [1,2,0,11,14,8,5,7,0,9,6,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444617 : Forces 13 101 17 [1,2,16,11,14,8,5,7,0,9,6,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step444618 : Forces 13 101 17 [1,2,0,11,14,8,5,7,16,9,6,4] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step432565 : Forces 13 101 16 [1,2,0,11,14,8,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step444616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404739 : Forces 13 101 15 [1,2,0,11,14,8,5,7,0,9,6,4] [] Required := by
  refine advance 9 11 ?_ step432565
  decide +kernel

theorem step404740 : Forces 13 101 15 [1,2,0,11,0,8,5,7,14,9,6,4] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step350744 : Forces 13 101 14 [1,2,0,11,0,8,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step404737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404738⟩, True.intro⟩, step404739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257704 : Forces 13 101 13 [1,2,0,11,0,8,5,7,0,9,6,4] [] Required := by
  refine advance 5 7 ?_ step350744
  decide +kernel

theorem step170053 : Forces 13 101 12 [1,2,0,11,0,8,5,7,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step257704
  decide +kernel

theorem step170054 : Forces 13 101 12 [1,2,0,0,11,8,5,7,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step170055 : Forces 13 101 12 [1,2,0,0,0,8,5,7,11,9,6,4] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step104417 : Forces 13 101 11 [1,2,0,0,0,8,5,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step170051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170052⟩, step170053⟩, step170054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53441 : Forces 13 101 10 [1,2,0,0,0,8,5,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104417
  decide +kernel

theorem step23891 : Forces 13 101 9 [1,2,0,0,0,8,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step53436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53437⟩, step53438⟩, step53439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53440⟩, step53441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53442 : Forces 13 101 10 [1,2,0,0,0,0,5,7,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step53443 : Forces 13 101 10 [1,2,9,0,0,0,5,7,8,0,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170056 : Forces 13 101 12 [1,2,0,9,0,0,5,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170057 : Forces 13 101 12 [1,2,11,9,0,0,5,7,8,0,6,4] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step170058 : Forces 13 101 12 [1,2,0,9,11,0,5,7,8,0,6,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step350745 : Forces 13 101 14 [1,2,0,9,0,11,5,7,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350746 : Forces 13 101 14 [1,2,13,9,0,11,5,7,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step404741 : Forces 13 101 15 [1,2,0,9,13,11,5,7,8,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404742 : Forces 13 101 15 [1,2,14,9,13,11,5,7,8,0,6,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step404743 : Forces 13 101 15 [1,2,0,9,13,11,5,7,8,14,6,4] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step350747 : Forces 13 101 14 [1,2,0,9,13,11,5,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step404741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350748 : Forces 13 101 14 [1,2,0,9,0,11,5,7,8,13,6,4] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step257705 : Forces 13 101 13 [1,2,0,9,0,11,5,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step350745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350746⟩, True.intro⟩, step350747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170059 : Forces 13 101 12 [1,2,0,9,0,11,5,7,8,0,6,4] [] Required := by
  refine advance 6 8 ?_ step257705
  decide +kernel

theorem step170060 : Forces 13 101 12 [1,2,0,9,0,0,5,7,8,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104418 : Forces 13 101 11 [1,2,0,9,0,0,5,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step170056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170057⟩, True.intro⟩, step170058⟩, step170059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53444 : Forces 13 101 10 [1,2,0,9,0,0,5,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104418
  decide +kernel

theorem step53445 : Forces 13 101 10 [1,2,0,0,9,0,5,7,8,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step170061 : Forces 13 101 12 [1,2,0,0,0,9,5,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170062 : Forces 13 101 12 [1,2,11,0,0,9,5,7,8,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step350749 : Forces 13 101 14 [1,2,0,11,0,9,5,7,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350750 : Forces 13 101 14 [1,2,13,11,0,9,5,7,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step350751 : Forces 13 101 14 [1,2,0,11,13,9,5,7,8,0,6,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step350752 : Forces 13 101 14 [1,2,0,11,0,9,5,7,8,13,6,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step257706 : Forces 13 101 13 [1,2,0,11,0,9,5,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step350749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350750⟩, True.intro⟩, step350751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170063 : Forces 13 101 12 [1,2,0,11,0,9,5,7,8,0,6,4] [] Required := by
  refine advance 6 8 ?_ step257706
  decide +kernel

theorem step170064 : Forces 13 101 12 [1,2,0,0,11,9,5,7,8,0,6,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step170065 : Forces 13 101 12 [1,2,0,0,0,9,5,7,8,11,6,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104419 : Forces 13 101 11 [1,2,0,0,0,9,5,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step170061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170062⟩, step170063⟩, step170064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53446 : Forces 13 101 10 [1,2,0,0,0,9,5,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104419
  decide +kernel

theorem step53447 : Forces 13 101 10 [1,2,0,0,0,0,5,7,8,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23892 : Forces 13 101 9 [1,2,0,0,0,0,5,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step53442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53443⟩, step53444⟩, step53445⟩, step53446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53448 : Forces 13 101 10 [1,2,0,0,0,0,5,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step53449 : Forces 13 101 10 [1,2,9,0,0,0,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step170066 : Forces 13 101 12 [1,2,0,9,0,0,5,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step170067 : Forces 13 101 12 [1,2,11,9,0,0,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350753 : Forces 13 101 14 [1,2,0,9,11,0,5,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350754 : Forces 13 101 14 [1,2,13,9,11,0,5,7,0,8,6,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step350755 : Forces 13 101 14 [1,2,0,9,11,13,5,7,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step350756 : Forces 13 101 14 [1,2,0,9,11,0,5,7,13,8,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step257707 : Forces 13 101 13 [1,2,0,9,11,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step350753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350754⟩, True.intro⟩, True.intro⟩, step350755⟩, True.intro⟩, True.intro⟩, step350756⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170068 : Forces 13 101 12 [1,2,0,9,11,0,5,7,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step257707
  decide +kernel

theorem step350757 : Forces 13 101 14 [1,2,0,9,0,11,5,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350758 : Forces 13 101 14 [1,2,13,9,0,11,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step432566 : Forces 13 101 16 [1,2,0,9,13,11,5,7,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432567 : Forces 13 101 16 [1,2,15,9,13,11,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432568 : Forces 13 101 16 [1,2,0,9,13,11,5,7,15,8,6,4] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step404744 : Forces 13 101 15 [1,2,0,9,13,11,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step432566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350759 : Forces 13 101 14 [1,2,0,9,13,11,5,7,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404744
  decide +kernel

theorem step350760 : Forces 13 101 14 [1,2,0,9,0,11,5,7,13,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step257708 : Forces 13 101 13 [1,2,0,9,0,11,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step350757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350758⟩, True.intro⟩, step350759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170069 : Forces 13 101 12 [1,2,0,9,0,11,5,7,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step257708
  decide +kernel

theorem step170070 : Forces 13 101 12 [1,2,0,9,0,0,5,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step104420 : Forces 13 101 11 [1,2,0,9,0,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step170066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170067⟩, True.intro⟩, step170068⟩, step170069⟩, True.intro⟩, True.intro⟩, step170070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53450 : Forces 13 101 10 [1,2,0,9,0,0,5,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104420
  decide +kernel

theorem step170071 : Forces 13 101 12 [1,2,0,0,9,0,5,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step170072 : Forces 13 101 12 [1,2,11,0,9,0,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step350761 : Forces 13 101 14 [1,2,0,11,9,0,5,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step350762 : Forces 13 101 14 [1,2,13,11,9,0,5,7,0,8,6,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step350763 : Forces 13 101 14 [1,2,0,11,9,13,5,7,0,8,6,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step350764 : Forces 13 101 14 [1,2,0,11,9,0,5,7,13,8,6,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step257709 : Forces 13 101 13 [1,2,0,11,9,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step350761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350762⟩, True.intro⟩, True.intro⟩, step350763⟩, True.intro⟩, True.intro⟩, step350764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170073 : Forces 13 101 12 [1,2,0,11,9,0,5,7,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step257709
  decide +kernel

theorem step350765 : Forces 13 101 14 [1,2,0,0,9,11,5,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step350766 : Forces 13 101 14 [1,2,13,0,9,11,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step432569 : Forces 13 101 16 [1,2,0,13,9,11,5,7,0,8,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432570 : Forces 13 101 16 [1,2,15,13,9,11,5,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432571 : Forces 13 101 16 [1,2,0,13,9,11,5,7,15,8,6,4] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step404745 : Forces 13 101 15 [1,2,0,13,9,11,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step432569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350767 : Forces 13 101 14 [1,2,0,13,9,11,5,7,0,8,6,4] [] Required := by
  refine advance 9 11 ?_ step404745
  decide +kernel

theorem step350768 : Forces 13 101 14 [1,2,0,0,9,11,5,7,13,8,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step257710 : Forces 13 101 13 [1,2,0,0,9,11,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step350765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350766⟩, step350767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170074 : Forces 13 101 12 [1,2,0,0,9,11,5,7,0,8,6,4] [] Required := by
  refine advance 6 8 ?_ step257710
  decide +kernel

theorem step170075 : Forces 13 101 12 [1,2,0,0,9,0,5,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step104421 : Forces 13 101 11 [1,2,0,0,9,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step170071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170072⟩, step170073⟩, True.intro⟩, step170074⟩, True.intro⟩, True.intro⟩, step170075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53451 : Forces 13 101 10 [1,2,0,0,9,0,5,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104421
  decide +kernel

theorem step53452 : Forces 13 101 10 [1,2,0,0,0,9,5,7,0,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step53453 : Forces 13 101 10 [1,2,0,0,0,0,5,7,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step23893 : Forces 13 101 9 [1,2,0,0,0,0,5,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step53448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53449⟩, step53450⟩, step53451⟩, step53452⟩, True.intro⟩, True.intro⟩, step53453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10882 : Forces 13 101 8 [1,2,0,0,0,0,5,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step23887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23888⟩, step23889⟩, step23890⟩, step23891⟩, True.intro⟩, True.intro⟩, step23892⟩, step23893⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
