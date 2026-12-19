import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24230 : Forces 13 101 9 [1,2,0,0,0,0,7,0,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step24231 : Forces 13 101 9 [1,2,8,0,0,0,7,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step54312 : Forces 13 101 10 [1,2,0,8,0,0,7,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step54313 : Forces 13 101 10 [1,2,9,8,0,0,7,0,5,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step170835 : Forces 13 101 12 [1,2,0,8,9,0,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170836 : Forces 13 101 12 [1,2,11,8,9,0,7,0,5,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step258525 : Forces 13 101 13 [1,2,0,8,9,11,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258526 : Forces 13 101 13 [1,2,12,8,9,11,7,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step258527 : Forces 13 101 13 [1,2,0,8,9,11,7,12,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step258528 : Forces 13 101 13 [1,2,0,8,9,11,7,0,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170837 : Forces 13 101 12 [1,2,0,8,9,11,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258527⟩, True.intro⟩, step258528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170838 : Forces 13 101 12 [1,2,0,8,9,0,7,11,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170839 : Forces 13 101 12 [1,2,0,8,9,0,7,0,5,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step105258 : Forces 13 101 11 [1,2,0,8,9,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170836⟩, True.intro⟩, True.intro⟩, step170837⟩, True.intro⟩, step170838⟩, True.intro⟩, step170839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54314 : Forces 13 101 10 [1,2,0,8,9,0,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105258
  decide +kernel

theorem step170840 : Forces 13 101 12 [1,2,0,8,0,9,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step170841 : Forces 13 101 12 [1,2,11,8,0,9,7,0,5,0,6,4] [] Required := by
  refine priced 10002 [(1053,p 0xc98a495250712830f18a40a51852882942),(526,p 0x192d49264a0e21061a2948)] ?_
  decide +kernel

theorem step258529 : Forces 13 101 13 [1,2,0,8,11,9,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258530 : Forces 13 101 13 [1,2,12,8,11,9,7,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step258531 : Forces 13 101 13 [1,2,0,8,11,9,7,12,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step258532 : Forces 13 101 13 [1,2,0,8,11,9,7,0,5,12,6,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step170842 : Forces 13 101 12 [1,2,0,8,11,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258531⟩, True.intro⟩, step258532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170843 : Forces 13 101 12 [1,2,0,8,0,9,7,11,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170844 : Forces 13 101 12 [1,2,0,8,0,9,7,0,5,11,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step105259 : Forces 13 101 11 [1,2,0,8,0,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170841⟩, True.intro⟩, step170842⟩, True.intro⟩, True.intro⟩, step170843⟩, True.intro⟩, step170844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54315 : Forces 13 101 10 [1,2,0,8,0,9,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105259
  decide +kernel

theorem step170845 : Forces 13 101 12 [1,2,0,8,0,0,7,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170846 : Forces 13 101 12 [1,2,11,8,0,0,7,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step170847 : Forces 13 101 12 [1,2,0,8,11,0,7,9,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step258533 : Forces 13 101 13 [1,2,0,8,0,11,7,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258534 : Forces 13 101 13 [1,2,12,8,0,11,7,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350970 : Forces 13 101 14 [1,2,0,8,12,11,7,9,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350971 : Forces 13 101 14 [1,2,13,8,12,11,7,9,5,0,6,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step350972 : Forces 13 101 14 [1,2,0,8,12,11,7,9,5,13,6,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step258535 : Forces 13 101 13 [1,2,0,8,12,11,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step350970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258536 : Forces 13 101 13 [1,2,0,8,0,11,7,9,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170848 : Forces 13 101 12 [1,2,0,8,0,11,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258534⟩, True.intro⟩, step258535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170849 : Forces 13 101 12 [1,2,0,8,0,0,7,9,5,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step105260 : Forces 13 101 11 [1,2,0,8,0,0,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170846⟩, True.intro⟩, step170847⟩, step170848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54316 : Forces 13 101 10 [1,2,0,8,0,0,7,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105260
  decide +kernel

theorem step54317 : Forces 13 101 10 [1,2,0,8,0,0,7,0,5,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step24232 : Forces 13 101 9 [1,2,0,8,0,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54313⟩, True.intro⟩, step54314⟩, step54315⟩, True.intro⟩, step54316⟩, True.intro⟩, step54317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54318 : Forces 13 101 10 [1,2,0,0,8,0,7,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step350973 : Forces 13 101 14 [1,2,9,0,8,0,7,0,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step350974 : Forces 13 101 14 [1,2,9,13,8,0,7,0,5,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step404846 : Forces 13 101 15 [1,2,9,0,8,13,7,0,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404847 : Forces 13 101 15 [1,2,9,14,8,13,7,0,5,0,6,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step404848 : Forces 13 101 15 [1,2,9,0,8,13,7,14,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step404849 : Forces 13 101 15 [1,2,9,0,8,13,7,0,5,14,6,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step350975 : Forces 13 101 14 [1,2,9,0,8,13,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step404846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404848⟩, True.intro⟩, step404849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404850 : Forces 13 101 15 [1,2,9,0,8,0,7,13,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404851 : Forces 13 101 15 [1,2,9,14,8,0,7,13,5,0,6,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step432619 : Forces 13 101 16 [1,2,9,0,8,14,7,13,5,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432620 : Forces 13 101 16 [1,2,9,15,8,14,7,13,5,0,6,4] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step432621 : Forces 13 101 16 [1,2,9,0,8,14,7,13,5,15,6,4] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step404852 : Forces 13 101 15 [1,2,9,0,8,14,7,13,5,0,6,4] [] Required := by
  refine splitGap ?_ step432619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404853 : Forces 13 101 15 [1,2,9,0,8,0,7,13,5,14,6,4] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step350976 : Forces 13 101 14 [1,2,9,0,8,0,7,13,5,0,6,4] [] Required := by
  refine splitGap ?_ step404850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404851⟩, True.intro⟩, step404852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350977 : Forces 13 101 14 [1,2,9,0,8,0,7,0,5,13,6,4] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102)] ?_
  decide +kernel

theorem step258537 : Forces 13 101 13 [1,2,9,0,8,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step350973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step350974⟩, True.intro⟩, step350975⟩, True.intro⟩, step350976⟩, True.intro⟩, step350977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170850 : Forces 13 101 12 [1,2,9,0,8,0,7,0,5,0,6,4] [] Required := by
  refine advance 0 3 ?_ step258537
  decide +kernel

theorem step105261 : Forces 13 101 11 [1,2,9,0,8,0,7,0,5,0,6,4] [] Required := by
  refine advance 1 3 ?_ step170850
  decide +kernel

theorem step54319 : Forces 13 101 10 [1,2,9,0,8,0,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105261
  decide +kernel

theorem step170851 : Forces 13 101 12 [1,2,0,9,8,0,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170852 : Forces 13 101 12 [1,2,11,9,8,0,7,0,5,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step258538 : Forces 13 101 13 [1,2,0,9,8,11,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258539 : Forces 13 101 13 [1,2,12,9,8,11,7,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258540 : Forces 13 101 13 [1,2,0,9,8,11,7,12,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step258541 : Forces 13 101 13 [1,2,0,9,8,11,7,0,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170853 : Forces 13 101 12 [1,2,0,9,8,11,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258540⟩, True.intro⟩, step258541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170854 : Forces 13 101 12 [1,2,0,9,8,0,7,11,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170855 : Forces 13 101 12 [1,2,0,9,8,0,7,0,5,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step105262 : Forces 13 101 11 [1,2,0,9,8,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170852⟩, True.intro⟩, True.intro⟩, step170853⟩, True.intro⟩, step170854⟩, True.intro⟩, step170855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54320 : Forces 13 101 10 [1,2,0,9,8,0,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105262
  decide +kernel

theorem step170856 : Forces 13 101 12 [1,2,0,0,8,9,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step258542 : Forces 13 101 13 [1,2,11,0,8,9,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step258543 : Forces 13 101 13 [1,2,11,12,8,9,7,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258544 : Forces 13 101 13 [1,2,11,0,8,9,7,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258545 : Forces 13 101 13 [1,2,11,0,8,9,7,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step170857 : Forces 13 101 12 [1,2,11,0,8,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step258543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258544⟩, True.intro⟩, step258545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258546 : Forces 13 101 13 [1,2,0,11,8,9,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258547 : Forces 13 101 13 [1,2,12,11,8,9,7,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258548 : Forces 13 101 13 [1,2,0,11,8,9,7,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258549 : Forces 13 101 13 [1,2,0,11,8,9,7,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step170858 : Forces 13 101 12 [1,2,0,11,8,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258548⟩, True.intro⟩, step258549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170859 : Forces 13 101 12 [1,2,0,0,8,9,7,11,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170860 : Forces 13 101 12 [1,2,0,0,8,9,7,0,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step105263 : Forces 13 101 11 [1,2,0,0,8,9,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170857⟩, step170858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170859⟩, True.intro⟩, step170860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54321 : Forces 13 101 10 [1,2,0,0,8,9,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105263
  decide +kernel

theorem step170861 : Forces 13 101 12 [1,2,0,0,8,0,7,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step170862 : Forces 13 101 12 [1,2,11,0,8,0,7,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step170863 : Forces 13 101 12 [1,2,0,11,8,0,7,9,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170864 : Forces 13 101 12 [1,2,0,0,8,11,7,9,5,0,6,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step170865 : Forces 13 101 12 [1,2,0,0,8,0,7,9,5,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step105264 : Forces 13 101 11 [1,2,0,0,8,0,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170862⟩, step170863⟩, True.intro⟩, step170864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54322 : Forces 13 101 10 [1,2,0,0,8,0,7,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105264
  decide +kernel

theorem step54323 : Forces 13 101 10 [1,2,0,0,8,0,7,0,5,9,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step24233 : Forces 13 101 9 [1,2,0,0,8,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54319⟩, step54320⟩, True.intro⟩, step54321⟩, True.intro⟩, step54322⟩, True.intro⟩, step54323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54324 : Forces 13 101 10 [1,2,0,0,0,8,7,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step54325 : Forces 13 101 10 [1,2,9,0,0,8,7,0,5,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step170866 : Forces 13 101 12 [1,2,0,9,0,8,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step258550 : Forces 13 101 13 [1,2,11,9,0,8,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step258551 : Forces 13 101 13 [1,2,11,9,12,8,7,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step258552 : Forces 13 101 13 [1,2,11,9,0,8,7,12,5,0,6,4] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step258553 : Forces 13 101 13 [1,2,11,9,0,8,7,0,5,12,6,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step170867 : Forces 13 101 12 [1,2,11,9,0,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258551⟩, True.intro⟩, True.intro⟩, step258552⟩, True.intro⟩, step258553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258554 : Forces 13 101 13 [1,2,0,9,11,8,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258555 : Forces 13 101 13 [1,2,12,9,11,8,7,0,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258556 : Forces 13 101 13 [1,2,0,9,11,8,7,12,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step350978 : Forces 13 101 14 [1,2,0,9,11,8,7,0,5,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350979 : Forces 13 101 14 [1,2,13,9,11,8,7,0,5,12,6,4] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step350980 : Forces 13 101 14 [1,2,0,9,11,8,7,13,5,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step258557 : Forces 13 101 13 [1,2,0,9,11,8,7,0,5,12,6,4] [] Required := by
  refine splitGap ?_ step350978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350980⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170868 : Forces 13 101 12 [1,2,0,9,11,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258556⟩, True.intro⟩, step258557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258558 : Forces 13 101 13 [1,2,0,9,0,8,7,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258559 : Forces 13 101 13 [1,2,12,9,0,8,7,11,5,0,6,4] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step350981 : Forces 13 101 14 [1,2,0,9,12,8,7,11,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350982 : Forces 13 101 14 [1,2,13,9,12,8,7,11,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350983 : Forces 13 101 14 [1,2,0,9,12,8,7,11,5,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step258560 : Forces 13 101 13 [1,2,0,9,12,8,7,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step350981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258561 : Forces 13 101 13 [1,2,0,9,0,8,7,11,5,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step170869 : Forces 13 101 12 [1,2,0,9,0,8,7,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step258558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258559⟩, True.intro⟩, step258560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170870 : Forces 13 101 12 [1,2,0,9,0,8,7,0,5,11,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step105265 : Forces 13 101 11 [1,2,0,9,0,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170867⟩, True.intro⟩, step170868⟩, True.intro⟩, True.intro⟩, step170869⟩, True.intro⟩, step170870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54326 : Forces 13 101 10 [1,2,0,9,0,8,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105265
  decide +kernel

theorem step170871 : Forces 13 101 12 [1,2,0,0,9,8,7,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step258562 : Forces 13 101 13 [1,2,11,0,9,8,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step258563 : Forces 13 101 13 [1,2,11,12,9,8,7,0,5,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step258564 : Forces 13 101 13 [1,2,11,0,9,8,7,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258565 : Forces 13 101 13 [1,2,11,0,9,8,7,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step170872 : Forces 13 101 12 [1,2,11,0,9,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step258563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258564⟩, True.intro⟩, step258565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258566 : Forces 13 101 13 [1,2,0,11,9,8,7,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step258567 : Forces 13 101 13 [1,2,12,11,9,8,7,0,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step258568 : Forces 13 101 13 [1,2,0,11,9,8,7,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step258569 : Forces 13 101 13 [1,2,0,11,9,8,7,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step170873 : Forces 13 101 12 [1,2,0,11,9,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step258566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258568⟩, True.intro⟩, step258569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258570 : Forces 13 101 13 [1,2,0,0,9,8,7,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258571 : Forces 13 101 13 [1,2,12,0,9,8,7,11,5,0,6,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step350984 : Forces 13 101 14 [1,2,0,12,9,8,7,11,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350985 : Forces 13 101 14 [1,2,13,12,9,8,7,11,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350986 : Forces 13 101 14 [1,2,0,12,9,8,7,11,5,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step258572 : Forces 13 101 13 [1,2,0,12,9,8,7,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step350984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258573 : Forces 13 101 13 [1,2,0,0,9,8,7,11,5,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step170874 : Forces 13 101 12 [1,2,0,0,9,8,7,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step258570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258571⟩, step258572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170875 : Forces 13 101 12 [1,2,0,0,9,8,7,0,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step105266 : Forces 13 101 11 [1,2,0,0,9,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step170871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170872⟩, step170873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170874⟩, True.intro⟩, step170875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54327 : Forces 13 101 10 [1,2,0,0,9,8,7,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105266
  decide +kernel

theorem step170876 : Forces 13 101 12 [1,2,0,0,0,8,7,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170877 : Forces 13 101 12 [1,2,11,0,0,8,7,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step258574 : Forces 13 101 13 [1,2,0,11,0,8,7,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258575 : Forces 13 101 13 [1,2,12,11,0,8,7,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350987 : Forces 13 101 14 [1,2,0,11,12,8,7,9,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350988 : Forces 13 101 14 [1,2,13,11,12,8,7,9,5,0,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step350989 : Forces 13 101 14 [1,2,0,11,12,8,7,9,5,13,6,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step258576 : Forces 13 101 13 [1,2,0,11,12,8,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step350987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258577 : Forces 13 101 13 [1,2,0,11,0,8,7,9,5,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170878 : Forces 13 101 12 [1,2,0,11,0,8,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258575⟩, True.intro⟩, step258576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258578 : Forces 13 101 13 [1,2,0,0,11,8,7,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step258579 : Forces 13 101 13 [1,2,12,0,11,8,7,9,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step350990 : Forces 13 101 14 [1,2,0,12,11,8,7,9,5,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350991 : Forces 13 101 14 [1,2,13,12,11,8,7,9,5,0,6,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step350992 : Forces 13 101 14 [1,2,0,12,11,8,7,9,5,13,6,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step258580 : Forces 13 101 13 [1,2,0,12,11,8,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step350990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258581 : Forces 13 101 13 [1,2,0,0,11,8,7,9,5,12,6,4] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step170879 : Forces 13 101 12 [1,2,0,0,11,8,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step258578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258579⟩, step258580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170880 : Forces 13 101 12 [1,2,0,0,0,8,7,9,5,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step105267 : Forces 13 101 11 [1,2,0,0,0,8,7,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step170876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170877⟩, step170878⟩, step170879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54328 : Forces 13 101 10 [1,2,0,0,0,8,7,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105267
  decide +kernel

theorem step54329 : Forces 13 101 10 [1,2,0,0,0,8,7,0,5,9,6,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step24234 : Forces 13 101 9 [1,2,0,0,0,8,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step54324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54325⟩, step54326⟩, step54327⟩, True.intro⟩, True.intro⟩, step54328⟩, True.intro⟩, step54329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54330 : Forces 13 101 10 [1,2,0,0,0,0,7,8,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step54331 : Forces 13 101 10 [1,2,9,0,0,0,7,8,5,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x19314916a40a51c9a268a41852082902),(1,p 0xa5287962108)] ?_
  decide +kernel

theorem step170881 : Forces 13 101 12 [1,2,0,9,0,0,7,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170882 : Forces 13 101 12 [1,2,11,9,0,0,7,8,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step170883 : Forces 13 101 12 [1,2,0,9,11,0,7,8,5,0,6,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step258582 : Forces 13 101 13 [1,2,0,9,0,11,7,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258583 : Forces 13 101 13 [1,2,12,9,0,11,7,8,5,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404854 : Forces 13 101 15 [1,2,0,9,12,11,7,8,5,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404855 : Forces 13 101 15 [1,2,14,9,12,11,7,8,5,0,6,4] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step404856 : Forces 13 101 15 [1,2,0,9,12,11,7,8,5,14,6,4] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step350993 : Forces 13 101 14 [1,2,0,9,12,11,7,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step404854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step258584 : Forces 13 101 13 [1,2,0,9,12,11,7,8,5,0,6,4] [] Required := by
  refine advance 7 9 ?_ step350993
  decide +kernel

theorem step258585 : Forces 13 101 13 [1,2,0,9,0,11,7,8,5,12,6,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step170884 : Forces 13 101 12 [1,2,0,9,0,11,7,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258583⟩, True.intro⟩, step258584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170885 : Forces 13 101 12 [1,2,0,9,0,0,7,8,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step105268 : Forces 13 101 11 [1,2,0,9,0,0,7,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step170881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170882⟩, True.intro⟩, step170883⟩, step170884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54332 : Forces 13 101 10 [1,2,0,9,0,0,7,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105268
  decide +kernel

theorem step54333 : Forces 13 101 10 [1,2,0,0,9,0,7,8,5,0,6,4] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40b51c992628f2c518828c2),(238,p 0x19314916a40a51c992628f2c518828c2),(477,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step170886 : Forces 13 101 12 [1,2,0,0,0,9,7,8,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170887 : Forces 13 101 12 [1,2,11,0,0,9,7,8,5,0,6,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step258586 : Forces 13 101 13 [1,2,0,11,0,9,7,8,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step258587 : Forces 13 101 13 [1,2,12,11,0,9,7,8,5,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step258588 : Forces 13 101 13 [1,2,0,11,12,9,7,8,5,0,6,4] [] Required := by
  refine priced 10000 [(1000,p 0xc98a48c520528e2c518828c2),(333,p 0x1c318818c2)] ?_
  decide +kernel

theorem step258589 : Forces 13 101 13 [1,2,0,11,0,9,7,8,5,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170888 : Forces 13 101 12 [1,2,0,11,0,9,7,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step258586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step258587⟩, True.intro⟩, step258588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step258589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170889 : Forces 13 101 12 [1,2,0,0,11,9,7,8,5,0,6,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step170890 : Forces 13 101 12 [1,2,0,0,0,9,7,8,5,11,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step105269 : Forces 13 101 11 [1,2,0,0,0,9,7,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step170886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170887⟩, step170888⟩, step170889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54334 : Forces 13 101 10 [1,2,0,0,0,9,7,8,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step105269
  decide +kernel

theorem step54335 : Forces 13 101 10 [1,2,0,0,0,0,7,8,5,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step24235 : Forces 13 101 9 [1,2,0,0,0,0,7,8,5,0,6,4] [] Required := by
  refine splitGap ?_ step54330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54331⟩, step54332⟩, step54333⟩, step54334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24236 : Forces 13 101 9 [1,2,0,0,0,0,7,0,5,8,6,4] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10986 : Forces 13 101 8 [1,2,0,0,0,0,7,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step24230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24231⟩, step24232⟩, step24233⟩, step24234⟩, True.intro⟩, step24235⟩, True.intro⟩, step24236⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
