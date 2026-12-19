import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24097 : Forces 13 101 9 [1,2,0,0,0,0,0,5,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step24098 : Forces 13 101 9 [1,2,8,0,0,0,0,5,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53994 : Forces 13 101 10 [1,2,0,8,0,0,0,5,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step53995 : Forces 13 101 10 [1,2,9,8,0,0,0,5,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step53996 : Forces 13 101 10 [1,2,0,8,9,0,0,5,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step170567 : Forces 13 101 12 [1,2,0,8,0,9,0,5,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170568 : Forces 13 101 12 [1,2,11,8,0,9,0,5,7,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730f18a40a51852882942),(417,p 0x192d4914a41320e61a2948),(2083,p 0x739c294a)] ?_
  decide +kernel

theorem step350901 : Forces 13 101 14 [1,2,0,8,11,9,0,5,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step350902 : Forces 13 101 14 [1,2,13,8,11,9,0,5,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step350903 : Forces 13 101 14 [1,2,0,8,11,9,13,5,7,0,6,4] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step350904 : Forces 13 101 14 [1,2,0,8,11,9,0,5,7,13,6,4] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step258138 : Forces 13 101 13 [1,2,0,8,11,9,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step350901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350903⟩, True.intro⟩, True.intro⟩, step350904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170569 : Forces 13 101 12 [1,2,0,8,11,9,0,5,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258138
  decide +kernel

theorem step350905 : Forces 13 101 14 [1,2,0,8,0,9,11,5,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350906 : Forces 13 101 14 [1,2,13,8,0,9,11,5,7,0,6,4] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step404808 : Forces 13 101 15 [1,2,0,8,13,9,11,5,7,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404809 : Forces 13 101 15 [1,2,14,8,13,9,11,5,7,0,6,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step404810 : Forces 13 101 15 [1,2,0,8,13,9,11,5,7,14,6,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step350907 : Forces 13 101 14 [1,2,0,8,13,9,11,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step404808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350908 : Forces 13 101 14 [1,2,0,8,0,9,11,5,7,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step258139 : Forces 13 101 13 [1,2,0,8,0,9,11,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step350905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350906⟩, True.intro⟩, step350907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170570 : Forces 13 101 12 [1,2,0,8,0,9,11,5,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258139
  decide +kernel

theorem step170571 : Forces 13 101 12 [1,2,0,8,0,9,0,5,7,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104935 : Forces 13 101 11 [1,2,0,8,0,9,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step170567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170568⟩, True.intro⟩, step170569⟩, True.intro⟩, step170570⟩, True.intro⟩, True.intro⟩, step170571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53997 : Forces 13 101 10 [1,2,0,8,0,9,0,5,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104935
  decide +kernel

theorem step170572 : Forces 13 101 12 [1,2,0,8,0,0,9,5,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170573 : Forces 13 101 12 [1,2,11,8,0,0,9,5,7,0,6,4] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step170574 : Forces 13 101 12 [1,2,0,8,11,0,9,5,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step350909 : Forces 13 101 14 [1,2,0,8,0,11,9,5,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350910 : Forces 13 101 14 [1,2,13,8,0,11,9,5,7,0,6,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step350911 : Forces 13 101 14 [1,2,0,8,13,11,9,5,7,0,6,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step350912 : Forces 13 101 14 [1,2,0,8,0,11,9,5,7,13,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step258140 : Forces 13 101 13 [1,2,0,8,0,11,9,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step350909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350910⟩, True.intro⟩, step350911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170575 : Forces 13 101 12 [1,2,0,8,0,11,9,5,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258140
  decide +kernel

theorem step170576 : Forces 13 101 12 [1,2,0,8,0,0,9,5,7,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step104936 : Forces 13 101 11 [1,2,0,8,0,0,9,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step170572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170573⟩, True.intro⟩, step170574⟩, step170575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53998 : Forces 13 101 10 [1,2,0,8,0,0,9,5,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104936
  decide +kernel

theorem step53999 : Forces 13 101 10 [1,2,0,8,0,0,0,5,7,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24099 : Forces 13 101 9 [1,2,0,8,0,0,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step53994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53995⟩, True.intro⟩, step53996⟩, step53997⟩, step53998⟩, True.intro⟩, True.intro⟩, step53999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54000 : Forces 13 101 10 [1,2,0,0,8,0,0,5,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step54001 : Forces 13 101 10 [1,2,9,0,8,0,0,5,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step54002 : Forces 13 101 10 [1,2,0,9,8,0,0,5,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step170577 : Forces 13 101 12 [1,2,0,0,8,9,0,5,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170578 : Forces 13 101 12 [1,2,11,0,8,9,0,5,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step170579 : Forces 13 101 12 [1,2,0,11,8,9,0,5,7,0,6,4] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step170580 : Forces 13 101 12 [1,2,0,0,8,9,11,5,7,0,6,4] [] Required := by
  refine priced 41 [(2,p 0x326292314814a38f34518828c2),(2,p 0x326292314814a38d2c518828c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step170581 : Forces 13 101 12 [1,2,0,0,8,9,0,5,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104937 : Forces 13 101 11 [1,2,0,0,8,9,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step170577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170578⟩, step170579⟩, True.intro⟩, True.intro⟩, step170580⟩, True.intro⟩, True.intro⟩, step170581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54003 : Forces 13 101 10 [1,2,0,0,8,9,0,5,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104937
  decide +kernel

theorem step54004 : Forces 13 101 10 [1,2,0,0,8,0,9,5,7,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step54005 : Forces 13 101 10 [1,2,0,0,8,0,0,5,7,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24100 : Forces 13 101 9 [1,2,0,0,8,0,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step54000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54001⟩, step54002⟩, True.intro⟩, step54003⟩, step54004⟩, True.intro⟩, True.intro⟩, step54005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54006 : Forces 13 101 10 [1,2,0,0,0,8,0,5,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54007 : Forces 13 101 10 [1,2,9,0,0,8,0,5,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step170582 : Forces 13 101 12 [1,2,0,9,0,8,0,5,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170583 : Forces 13 101 12 [1,2,11,9,0,8,0,5,7,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730f18a40a51852882942),(417,p 0x192d4914a41320e61a2948),(2083,p 0x739c294a)] ?_
  decide +kernel

theorem step350913 : Forces 13 101 14 [1,2,0,9,11,8,0,5,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step350914 : Forces 13 101 14 [1,2,13,9,11,8,0,5,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step350915 : Forces 13 101 14 [1,2,0,9,11,8,13,5,7,0,6,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step350916 : Forces 13 101 14 [1,2,0,9,11,8,0,5,7,13,6,4] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step258141 : Forces 13 101 13 [1,2,0,9,11,8,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step350913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350915⟩, True.intro⟩, True.intro⟩, step350916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170584 : Forces 13 101 12 [1,2,0,9,11,8,0,5,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258141
  decide +kernel

theorem step350917 : Forces 13 101 14 [1,2,0,9,0,8,11,5,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350918 : Forces 13 101 14 [1,2,13,9,0,8,11,5,7,0,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step404811 : Forces 13 101 15 [1,2,0,9,13,8,11,5,7,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404812 : Forces 13 101 15 [1,2,14,9,13,8,11,5,7,0,6,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step404813 : Forces 13 101 15 [1,2,0,9,13,8,11,5,7,14,6,4] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step350919 : Forces 13 101 14 [1,2,0,9,13,8,11,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step404811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350920 : Forces 13 101 14 [1,2,0,9,0,8,11,5,7,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step258142 : Forces 13 101 13 [1,2,0,9,0,8,11,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step350917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350918⟩, True.intro⟩, step350919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170585 : Forces 13 101 12 [1,2,0,9,0,8,11,5,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258142
  decide +kernel

theorem step170586 : Forces 13 101 12 [1,2,0,9,0,8,0,5,7,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104938 : Forces 13 101 11 [1,2,0,9,0,8,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step170582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170583⟩, True.intro⟩, step170584⟩, True.intro⟩, step170585⟩, True.intro⟩, True.intro⟩, step170586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54008 : Forces 13 101 10 [1,2,0,9,0,8,0,5,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104938
  decide +kernel

theorem step170587 : Forces 13 101 12 [1,2,0,0,9,8,0,5,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step170588 : Forces 13 101 12 [1,2,11,0,9,8,0,5,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step350921 : Forces 13 101 14 [1,2,0,11,9,8,0,5,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step350922 : Forces 13 101 14 [1,2,13,11,9,8,0,5,7,0,6,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step350923 : Forces 13 101 14 [1,2,0,11,9,8,13,5,7,0,6,4] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step350924 : Forces 13 101 14 [1,2,0,11,9,8,0,5,7,13,6,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step258143 : Forces 13 101 13 [1,2,0,11,9,8,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step350921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350923⟩, True.intro⟩, True.intro⟩, step350924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170589 : Forces 13 101 12 [1,2,0,11,9,8,0,5,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258143
  decide +kernel

theorem step170590 : Forces 13 101 12 [1,2,0,0,9,8,11,5,7,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step170591 : Forces 13 101 12 [1,2,0,0,9,8,0,5,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104939 : Forces 13 101 11 [1,2,0,0,9,8,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step170587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170588⟩, step170589⟩, True.intro⟩, True.intro⟩, step170590⟩, True.intro⟩, True.intro⟩, step170591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54009 : Forces 13 101 10 [1,2,0,0,9,8,0,5,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104939
  decide +kernel

theorem step170592 : Forces 13 101 12 [1,2,0,0,0,8,9,5,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170593 : Forces 13 101 12 [1,2,11,0,0,8,9,5,7,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step350925 : Forces 13 101 14 [1,2,0,11,0,8,9,5,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step350926 : Forces 13 101 14 [1,2,13,11,0,8,9,5,7,0,6,4] [] Required := by
  refine priced 10000 [(1111,p 0x192d491a2948),(2222,p 0xb528314a),(2223,p 0x294a)] ?_
  decide +kernel

theorem step350927 : Forces 13 101 14 [1,2,0,11,13,8,9,5,7,0,6,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step350928 : Forces 13 101 14 [1,2,0,11,0,8,9,5,7,13,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step258144 : Forces 13 101 13 [1,2,0,11,0,8,9,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step350925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350926⟩, True.intro⟩, step350927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170594 : Forces 13 101 12 [1,2,0,11,0,8,9,5,7,0,6,4] [] Required := by
  refine advance 7 9 ?_ step258144
  decide +kernel

theorem step170595 : Forces 13 101 12 [1,2,0,0,11,8,9,5,7,0,6,4] [] Required := by
  refine priced 10002 [(556,p 0x64c5246290314714a31134618830c2),(277,p 0x19314916a40d24418820c2),(556,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step170596 : Forces 13 101 12 [1,2,0,0,0,8,9,5,7,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step104940 : Forces 13 101 11 [1,2,0,0,0,8,9,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step170592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170593⟩, step170594⟩, step170595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54010 : Forces 13 101 10 [1,2,0,0,0,8,9,5,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104940
  decide +kernel

theorem step54011 : Forces 13 101 10 [1,2,0,0,0,8,0,5,7,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24101 : Forces 13 101 9 [1,2,0,0,0,8,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step54006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54007⟩, step54008⟩, step54009⟩, True.intro⟩, step54010⟩, True.intro⟩, True.intro⟩, step54011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54012 : Forces 13 101 10 [1,2,0,0,0,0,8,5,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step54013 : Forces 13 101 10 [1,2,9,0,0,0,8,5,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step54014 : Forces 13 101 10 [1,2,0,9,0,0,8,5,7,0,6,4] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40a51c9a239482c518828c2),(278,p 0xc96a48a52099a294824418820c2),(833,p 0x34529418c6),(278,p 0x318c)] ?_
  decide +kernel

theorem step54015 : Forces 13 101 10 [1,2,0,0,9,0,8,5,7,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step54016 : Forces 13 101 10 [1,2,0,0,0,9,8,5,7,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0xc98a48b520528e44d24418820c2),(1429,p 0x52942c91c318818c2),(2857,p 0x162108)] ?_
  decide +kernel

theorem step54017 : Forces 13 101 10 [1,2,0,0,0,0,8,5,7,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step24102 : Forces 13 101 9 [1,2,0,0,0,0,8,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step54012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54013⟩, step54014⟩, step54015⟩, step54016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24103 : Forces 13 101 9 [1,2,0,0,0,0,0,5,7,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step10939 : Forces 13 101 8 [1,2,0,0,0,0,0,5,7,0,6,4] [] Required := by
  refine splitGap ?_ step24097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24098⟩, step24099⟩, step24100⟩, step24101⟩, step24102⟩, True.intro⟩, True.intro⟩, step24103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24104 : Forces 13 101 9 [1,2,0,0,0,0,0,5,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step24105 : Forces 13 101 9 [1,2,8,0,0,0,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54018 : Forces 13 101 10 [1,2,0,8,0,0,0,5,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step54019 : Forces 13 101 10 [1,2,9,8,0,0,0,5,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step54020 : Forces 13 101 10 [1,2,0,8,9,0,0,5,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step170597 : Forces 13 101 12 [1,2,0,8,0,9,0,5,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170598 : Forces 13 101 12 [1,2,11,8,0,9,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step258145 : Forces 13 101 13 [1,2,0,8,11,9,0,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258146 : Forces 13 101 13 [1,2,12,8,11,9,0,5,0,7,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step258147 : Forces 13 101 13 [1,2,0,8,11,9,12,5,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step258148 : Forces 13 101 13 [1,2,0,8,11,9,0,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170599 : Forces 13 101 12 [1,2,0,8,11,9,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step258145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258147⟩, True.intro⟩, step258148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258149 : Forces 13 101 13 [1,2,0,8,0,9,11,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step258150 : Forces 13 101 13 [1,2,12,8,0,9,11,5,0,7,6,4] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step258151 : Forces 13 101 13 [1,2,0,8,12,9,11,5,0,7,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step258152 : Forces 13 101 13 [1,2,0,8,0,9,11,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170600 : Forces 13 101 12 [1,2,0,8,0,9,11,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step258149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258150⟩, True.intro⟩, step258151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170601 : Forces 13 101 12 [1,2,0,8,0,9,0,5,11,7,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104941 : Forces 13 101 11 [1,2,0,8,0,9,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step170597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170598⟩, True.intro⟩, step170599⟩, True.intro⟩, step170600⟩, True.intro⟩, step170601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54021 : Forces 13 101 10 [1,2,0,8,0,9,0,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104941
  decide +kernel

theorem step170602 : Forces 13 101 12 [1,2,0,8,0,0,9,5,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step170603 : Forces 13 101 12 [1,2,11,8,0,0,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step258153 : Forces 13 101 13 [1,2,0,8,11,0,9,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step258154 : Forces 13 101 13 [1,2,12,8,11,0,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432605 : Forces 13 101 16 [1,2,0,8,11,12,9,5,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432606 : Forces 13 101 16 [1,2,15,8,11,12,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432607 : Forces 13 101 16 [1,2,0,8,11,12,9,5,15,7,6,4] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step404814 : Forces 13 101 15 [1,2,0,8,11,12,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step432605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350929 : Forces 13 101 14 [1,2,0,8,11,12,9,5,0,7,6,4] [] Required := by
  refine advance 6 8 ?_ step404814
  decide +kernel

theorem step258155 : Forces 13 101 13 [1,2,0,8,11,12,9,5,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350929
  decide +kernel

theorem step258156 : Forces 13 101 13 [1,2,0,8,11,0,9,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170604 : Forces 13 101 12 [1,2,0,8,11,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step258153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258154⟩, True.intro⟩, True.intro⟩, step258155⟩, True.intro⟩, True.intro⟩, step258156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258157 : Forces 13 101 13 [1,2,0,8,0,11,9,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step258158 : Forces 13 101 13 [1,2,12,8,0,11,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258159 : Forces 13 101 13 [1,2,0,8,12,11,9,5,0,7,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step258160 : Forces 13 101 13 [1,2,0,8,0,11,9,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170605 : Forces 13 101 12 [1,2,0,8,0,11,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step258157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258158⟩, True.intro⟩, step258159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170606 : Forces 13 101 12 [1,2,0,8,0,0,9,5,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104942 : Forces 13 101 11 [1,2,0,8,0,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step170602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170603⟩, True.intro⟩, step170604⟩, step170605⟩, True.intro⟩, True.intro⟩, step170606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54022 : Forces 13 101 10 [1,2,0,8,0,0,9,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104942
  decide +kernel

theorem step54023 : Forces 13 101 10 [1,2,0,8,0,0,0,5,9,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step24106 : Forces 13 101 9 [1,2,0,8,0,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step54018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54019⟩, True.intro⟩, step54020⟩, step54021⟩, step54022⟩, True.intro⟩, step54023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54024 : Forces 13 101 10 [1,2,0,0,8,0,0,5,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step54025 : Forces 13 101 10 [1,2,9,0,8,0,0,5,0,7,6,4] [] Required := by
  refine priced 10000 [(303,p 0xc98941344731468a41852082902),(909,p 0x264a5044d18c5162106),(909,p 0x99294113463142108),(909,p 0x1294913463142108),(2728,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step54026 : Forces 13 101 10 [1,2,0,9,8,0,0,5,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step54027 : Forces 13 101 10 [1,2,0,0,8,9,0,5,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step170607 : Forces 13 101 12 [1,2,0,0,8,0,9,5,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step170608 : Forces 13 101 12 [1,2,11,0,8,0,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step258161 : Forces 13 101 13 [1,2,0,11,8,0,9,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step258162 : Forces 13 101 13 [1,2,12,11,8,0,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432608 : Forces 13 101 16 [1,2,0,11,8,12,9,5,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432609 : Forces 13 101 16 [1,2,15,11,8,12,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432610 : Forces 13 101 16 [1,2,0,11,8,12,9,5,15,7,6,4] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step404815 : Forces 13 101 15 [1,2,0,11,8,12,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step432608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350930 : Forces 13 101 14 [1,2,0,11,8,12,9,5,0,7,6,4] [] Required := by
  refine advance 6 8 ?_ step404815
  decide +kernel

theorem step258163 : Forces 13 101 13 [1,2,0,11,8,12,9,5,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350930
  decide +kernel

theorem step258164 : Forces 13 101 13 [1,2,0,11,8,0,9,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170609 : Forces 13 101 12 [1,2,0,11,8,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step258161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258162⟩, True.intro⟩, True.intro⟩, step258163⟩, True.intro⟩, True.intro⟩, step258164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258165 : Forces 13 101 13 [1,2,0,0,8,11,9,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step258166 : Forces 13 101 13 [1,2,12,0,8,11,9,5,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step258167 : Forces 13 101 13 [1,2,0,12,8,11,9,5,0,7,6,4] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step258168 : Forces 13 101 13 [1,2,0,0,8,11,9,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170610 : Forces 13 101 12 [1,2,0,0,8,11,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step258165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258166⟩, step258167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170611 : Forces 13 101 12 [1,2,0,0,8,0,9,5,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step104943 : Forces 13 101 11 [1,2,0,0,8,0,9,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step170607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170608⟩, step170609⟩, True.intro⟩, step170610⟩, True.intro⟩, True.intro⟩, step170611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54028 : Forces 13 101 10 [1,2,0,0,8,0,9,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104943
  decide +kernel

theorem step54029 : Forces 13 101 10 [1,2,0,0,8,0,0,5,9,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step24107 : Forces 13 101 9 [1,2,0,0,8,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step54024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54025⟩, step54026⟩, True.intro⟩, step54027⟩, step54028⟩, True.intro⟩, step54029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54030 : Forces 13 101 10 [1,2,0,0,0,8,0,5,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step54031 : Forces 13 101 10 [1,2,9,0,0,8,0,5,0,7,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a4a504473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step170612 : Forces 13 101 12 [1,2,0,9,0,8,0,5,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step170613 : Forces 13 101 12 [1,2,11,9,0,8,0,5,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step258169 : Forces 13 101 13 [1,2,0,9,11,8,0,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step258170 : Forces 13 101 13 [1,2,12,9,11,8,0,5,0,7,6,4] [] Required := by
  refine priced 5 [(1,p 0x1525282239cc),(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step258171 : Forces 13 101 13 [1,2,0,9,11,8,12,5,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step258172 : Forces 13 101 13 [1,2,0,9,11,8,0,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170614 : Forces 13 101 12 [1,2,0,9,11,8,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step258169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258171⟩, True.intro⟩, step258172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258173 : Forces 13 101 13 [1,2,0,9,0,8,11,5,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step258174 : Forces 13 101 13 [1,2,12,9,0,8,11,5,0,7,6,4] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step404816 : Forces 13 101 15 [1,2,0,9,12,8,11,5,0,7,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404817 : Forces 13 101 15 [1,2,14,9,12,8,11,5,0,7,6,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404818 : Forces 13 101 15 [1,2,0,9,12,8,11,5,14,7,6,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step350931 : Forces 13 101 14 [1,2,0,9,12,8,11,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step404816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258175 : Forces 13 101 13 [1,2,0,9,12,8,11,5,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350931
  decide +kernel

theorem step258176 : Forces 13 101 13 [1,2,0,9,0,8,11,5,12,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step170615 : Forces 13 101 12 [1,2,0,9,0,8,11,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step258173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258174⟩, True.intro⟩, step258175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170616 : Forces 13 101 12 [1,2,0,9,0,8,0,5,11,7,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step104944 : Forces 13 101 11 [1,2,0,9,0,8,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step170612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170613⟩, True.intro⟩, step170614⟩, True.intro⟩, step170615⟩, True.intro⟩, step170616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54032 : Forces 13 101 10 [1,2,0,9,0,8,0,5,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104944
  decide +kernel

theorem step54033 : Forces 13 101 10 [1,2,0,0,9,8,0,5,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step54034 : Forces 13 101 10 [1,2,0,0,0,8,9,5,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step54035 : Forces 13 101 10 [1,2,0,0,0,8,0,5,9,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step24108 : Forces 13 101 9 [1,2,0,0,0,8,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step54030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54031⟩, step54032⟩, step54033⟩, True.intro⟩, step54034⟩, True.intro⟩, step54035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24109 : Forces 13 101 9 [1,2,0,0,0,0,8,5,0,7,6,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step24110 : Forces 13 101 9 [1,2,0,0,0,0,0,5,8,7,6,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step10940 : Forces 13 101 8 [1,2,0,0,0,0,0,5,0,7,6,4] [] Required := by
  refine splitGap ?_ step24104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24105⟩, step24106⟩, step24107⟩, step24108⟩, step24109⟩, True.intro⟩, step24110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4338 : Forces 13 101 7 [1,2,0,0,0,0,0,0,5,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step4339 : Forces 13 101 7 [1,2,6,0,0,0,0,0,5,0,0,4] [] Required := by
  refine priced 10001 [(741,p 0x1964c524aa699e68a41852082902),(370,p 0x1964b5249a679e58841842082102),(370,p 0x65529492689e6922106),(371,p 0x1954a52499e79a2108),(370,p 0x1954a52499e6962108),(185,p 0x65529492279a294a),(371,p 0x19294a2279a294a),(185,p 0x316b2279a294a)] ?_
  decide +kernel

end Pure13L101
