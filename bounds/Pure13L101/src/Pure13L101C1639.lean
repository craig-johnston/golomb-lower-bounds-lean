import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42750 : Forces 13 101 9 [1,0,0,0,0,4,7,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step151028 : Forces 13 101 11 [1,8,0,0,0,4,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step324890 : Forces 13 101 13 [1,8,10,0,0,4,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391588 : Forces 13 101 14 [1,8,10,12,0,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426815 : Forces 13 101 15 [1,8,10,12,13,4,7,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426816 : Forces 13 101 15 [1,8,10,12,13,4,7,14,6,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step426817 : Forces 13 101 15 [1,8,10,12,13,4,7,0,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step391589 : Forces 13 101 14 [1,8,10,12,13,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426816⟩, True.intro⟩, step426817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391590 : Forces 13 101 14 [1,8,10,12,0,4,7,13,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step391591 : Forces 13 101 14 [1,8,10,12,0,4,7,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324891 : Forces 13 101 13 [1,8,10,12,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391589⟩, True.intro⟩, True.intro⟩, step391590⟩, True.intro⟩, step391591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391592 : Forces 13 101 14 [1,8,10,0,12,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step391593 : Forces 13 101 14 [1,8,10,13,12,4,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391594 : Forces 13 101 14 [1,8,10,0,12,4,7,13,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step391595 : Forces 13 101 14 [1,8,10,0,12,4,7,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324892 : Forces 13 101 13 [1,8,10,0,12,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391594⟩, True.intro⟩, step391595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324893 : Forces 13 101 13 [1,8,10,0,0,4,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step324894 : Forces 13 101 13 [1,8,10,0,0,4,7,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step230693 : Forces 13 101 12 [1,8,10,0,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324891⟩, step324892⟩, True.intro⟩, True.intro⟩, step324893⟩, True.intro⟩, step324894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151029 : Forces 13 101 11 [1,8,10,0,0,4,7,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230693
  decide +kernel

theorem step324895 : Forces 13 101 13 [1,8,0,10,0,4,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391596 : Forces 13 101 14 [1,8,12,10,0,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step426818 : Forces 13 101 15 [1,8,12,10,13,4,7,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426819 : Forces 13 101 15 [1,8,12,10,13,4,7,14,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426820 : Forces 13 101 15 [1,8,12,10,13,4,7,0,6,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step391597 : Forces 13 101 14 [1,8,12,10,13,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426819⟩, True.intro⟩, step426820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391598 : Forces 13 101 14 [1,8,12,10,0,4,7,13,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step391599 : Forces 13 101 14 [1,8,12,10,0,4,7,0,6,13,3,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step324896 : Forces 13 101 13 [1,8,12,10,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391597⟩, True.intro⟩, True.intro⟩, step391598⟩, True.intro⟩, step391599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391600 : Forces 13 101 14 [1,8,0,10,12,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391601 : Forces 13 101 14 [1,8,13,10,12,4,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step391602 : Forces 13 101 14 [1,8,0,10,12,4,7,13,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step391603 : Forces 13 101 14 [1,8,0,10,12,4,7,0,6,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324897 : Forces 13 101 13 [1,8,0,10,12,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391602⟩, True.intro⟩, step391603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391604 : Forces 13 101 14 [1,8,0,10,0,4,7,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391605 : Forces 13 101 14 [1,8,13,10,0,4,7,12,6,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step391606 : Forces 13 101 14 [1,8,0,10,13,4,7,12,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step391607 : Forces 13 101 14 [1,8,0,10,0,4,7,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324898 : Forces 13 101 13 [1,8,0,10,0,4,7,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391605⟩, True.intro⟩, step391606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391608 : Forces 13 101 14 [1,8,0,10,0,4,7,0,6,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step391609 : Forces 13 101 14 [1,8,13,10,0,4,7,0,6,12,3,2] [] Required := by
  refine collision 2 4 8 12 23 ?_
  decide +kernel

theorem step391610 : Forces 13 101 14 [1,8,0,10,13,4,7,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step391611 : Forces 13 101 14 [1,8,0,10,0,4,7,13,6,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step324899 : Forces 13 101 13 [1,8,0,10,0,4,7,0,6,12,3,2] [] Required := by
  refine splitGap ?_ step391608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391609⟩, True.intro⟩, step391610⟩, True.intro⟩, True.intro⟩, step391611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230694 : Forces 13 101 12 [1,8,0,10,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324896⟩, True.intro⟩, step324897⟩, True.intro⟩, True.intro⟩, step324898⟩, True.intro⟩, step324899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151030 : Forces 13 101 11 [1,8,0,10,0,4,7,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230694
  decide +kernel

theorem step324900 : Forces 13 101 13 [1,8,0,0,10,4,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step324901 : Forces 13 101 13 [1,8,12,0,10,4,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step391612 : Forces 13 101 14 [1,8,0,12,10,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391613 : Forces 13 101 14 [1,8,13,12,10,4,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step391614 : Forces 13 101 14 [1,8,0,12,10,4,7,13,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step391615 : Forces 13 101 14 [1,8,0,12,10,4,7,0,6,13,3,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step324902 : Forces 13 101 13 [1,8,0,12,10,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391614⟩, True.intro⟩, step391615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391616 : Forces 13 101 14 [1,8,0,0,10,4,7,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step391617 : Forces 13 101 14 [1,8,13,0,10,4,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step391618 : Forces 13 101 14 [1,8,0,13,10,4,7,12,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step391619 : Forces 13 101 14 [1,8,0,0,10,4,7,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324903 : Forces 13 101 13 [1,8,0,0,10,4,7,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391617⟩, step391618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324904 : Forces 13 101 13 [1,8,0,0,10,4,7,0,6,12,3,2] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step230695 : Forces 13 101 12 [1,8,0,0,10,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324901⟩, step324902⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324903⟩, True.intro⟩, step324904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151031 : Forces 13 101 11 [1,8,0,0,10,4,7,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230695
  decide +kernel

theorem step324905 : Forces 13 101 13 [1,8,0,0,0,4,7,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step324906 : Forces 13 101 13 [1,8,12,0,0,4,7,10,6,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step391620 : Forces 13 101 14 [1,8,0,12,0,4,7,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391621 : Forces 13 101 14 [1,8,13,12,0,4,7,10,6,0,3,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step391622 : Forces 13 101 14 [1,8,0,12,13,4,7,10,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step391623 : Forces 13 101 14 [1,8,0,12,0,4,7,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step324907 : Forces 13 101 13 [1,8,0,12,0,4,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step391620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391621⟩, True.intro⟩, step391622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324908 : Forces 13 101 13 [1,8,0,0,12,4,7,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step324909 : Forces 13 101 13 [1,8,0,0,0,4,7,10,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step230696 : Forces 13 101 12 [1,8,0,0,0,4,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step324905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324906⟩, step324907⟩, step324908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151032 : Forces 13 101 11 [1,8,0,0,0,4,7,10,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230696
  decide +kernel

theorem step151033 : Forces 13 101 11 [1,8,0,0,0,4,7,0,6,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step88674 : Forces 13 101 10 [1,8,0,0,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151029⟩, step151030⟩, step151031⟩, True.intro⟩, True.intro⟩, step151032⟩, True.intro⟩, step151033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42751 : Forces 13 101 9 [1,8,0,0,0,4,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88674
  decide +kernel

theorem step88675 : Forces 13 101 10 [1,0,8,0,0,4,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step324910 : Forces 13 101 13 [1,9,8,0,0,4,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step391624 : Forces 13 101 14 [1,9,8,12,0,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391625 : Forces 13 101 14 [1,9,8,12,13,4,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step391626 : Forces 13 101 14 [1,9,8,12,0,4,7,13,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step391627 : Forces 13 101 14 [1,9,8,12,0,4,7,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step324911 : Forces 13 101 13 [1,9,8,12,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391625⟩, True.intro⟩, True.intro⟩, step391626⟩, True.intro⟩, step391627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391628 : Forces 13 101 14 [1,9,8,0,12,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426821 : Forces 13 101 15 [1,9,8,13,12,4,7,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426822 : Forces 13 101 15 [1,9,8,13,12,4,7,14,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step426823 : Forces 13 101 15 [1,9,8,13,12,4,7,0,6,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step391629 : Forces 13 101 14 [1,9,8,13,12,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426822⟩, True.intro⟩, step426823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426824 : Forces 13 101 15 [1,9,8,0,12,4,7,13,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426825 : Forces 13 101 15 [1,9,8,14,12,4,7,13,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step426826 : Forces 13 101 15 [1,9,8,0,12,4,7,13,6,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step391630 : Forces 13 101 14 [1,9,8,0,12,4,7,13,6,0,3,2] [] Required := by
  refine splitGap ?_ step426824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391631 : Forces 13 101 14 [1,9,8,0,12,4,7,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step324912 : Forces 13 101 13 [1,9,8,0,12,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391630⟩, True.intro⟩, step391631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324913 : Forces 13 101 13 [1,9,8,0,0,4,7,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step324914 : Forces 13 101 13 [1,9,8,0,0,4,7,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230697 : Forces 13 101 12 [1,9,8,0,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324911⟩, step324912⟩, True.intro⟩, True.intro⟩, step324913⟩, True.intro⟩, step324914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151034 : Forces 13 101 11 [1,9,8,0,0,4,7,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230697
  decide +kernel

theorem step88676 : Forces 13 101 10 [1,9,8,0,0,4,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151034
  decide +kernel

theorem step88677 : Forces 13 101 10 [1,0,8,9,0,4,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e25061e394818a3122082),(1111,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step151035 : Forces 13 101 11 [1,0,8,0,9,4,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151036 : Forces 13 101 11 [1,10,8,0,9,4,7,0,6,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151037 : Forces 13 101 11 [1,0,8,10,9,4,7,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151038 : Forces 13 101 11 [1,0,8,0,9,4,7,10,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step151039 : Forces 13 101 11 [1,0,8,0,9,4,7,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88678 : Forces 13 101 10 [1,0,8,0,9,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151036⟩, True.intro⟩, step151037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151038⟩, True.intro⟩, step151039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151040 : Forces 13 101 11 [1,0,8,0,0,4,7,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step151041 : Forces 13 101 11 [1,10,8,0,0,4,7,9,6,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151042 : Forces 13 101 11 [1,0,8,10,0,4,7,9,6,0,3,2] [] Required := by
  refine priced 10002 [(196,p 0xc98a48c520628e314626494824a31e3882),(1177,p 0xc98a48f18a4122082)] ?_
  decide +kernel

theorem step151043 : Forces 13 101 11 [1,0,8,0,10,4,7,9,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step151044 : Forces 13 101 11 [1,0,8,0,0,4,7,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88679 : Forces 13 101 10 [1,0,8,0,0,4,7,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step151040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151041⟩, True.intro⟩, step151042⟩, step151043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88680 : Forces 13 101 10 [1,0,8,0,0,4,7,0,6,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step42752 : Forces 13 101 9 [1,0,8,0,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88676⟩, True.intro⟩, step88677⟩, step88678⟩, True.intro⟩, True.intro⟩, step88679⟩, True.intro⟩, step88680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88681 : Forces 13 101 10 [1,0,0,8,0,4,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step324915 : Forces 13 101 13 [1,9,0,8,0,4,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step391632 : Forces 13 101 14 [1,9,12,8,0,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step391633 : Forces 13 101 14 [1,9,12,8,13,4,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step391634 : Forces 13 101 14 [1,9,12,8,0,4,7,13,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step391635 : Forces 13 101 14 [1,9,12,8,0,4,7,0,6,13,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step324916 : Forces 13 101 13 [1,9,12,8,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391633⟩, True.intro⟩, True.intro⟩, step391634⟩, True.intro⟩, step391635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391636 : Forces 13 101 14 [1,9,0,8,12,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step391637 : Forces 13 101 14 [1,9,13,8,12,4,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step391638 : Forces 13 101 14 [1,9,0,8,12,4,7,13,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step391639 : Forces 13 101 14 [1,9,0,8,12,4,7,0,6,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step324917 : Forces 13 101 13 [1,9,0,8,12,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391638⟩, True.intro⟩, step391639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391640 : Forces 13 101 14 [1,9,0,8,0,4,7,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step391641 : Forces 13 101 14 [1,9,13,8,0,4,7,12,6,0,3,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step391642 : Forces 13 101 14 [1,9,0,8,13,4,7,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step391643 : Forces 13 101 14 [1,9,0,8,0,4,7,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step324918 : Forces 13 101 13 [1,9,0,8,0,4,7,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step391640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391641⟩, True.intro⟩, step391642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391644 : Forces 13 101 14 [1,9,0,8,0,4,7,0,6,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step391645 : Forces 13 101 14 [1,9,13,8,0,4,7,0,6,12,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step391646 : Forces 13 101 14 [1,9,0,8,13,4,7,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step391647 : Forces 13 101 14 [1,9,0,8,0,4,7,13,6,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step324919 : Forces 13 101 13 [1,9,0,8,0,4,7,0,6,12,3,2] [] Required := by
  refine splitGap ?_ step391644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391645⟩, True.intro⟩, step391646⟩, True.intro⟩, True.intro⟩, step391647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230698 : Forces 13 101 12 [1,9,0,8,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step324915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step324916⟩, True.intro⟩, step324917⟩, True.intro⟩, True.intro⟩, step324918⟩, True.intro⟩, step324919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151045 : Forces 13 101 11 [1,9,0,8,0,4,7,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230698
  decide +kernel

theorem step88682 : Forces 13 101 10 [1,9,0,8,0,4,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151045
  decide +kernel

theorem step88683 : Forces 13 101 10 [1,0,9,8,0,4,7,0,6,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e25061e394818a3122082),(1111,p 0xc98a493250712830f18a4122082)] ?_
  decide +kernel

theorem step88684 : Forces 13 101 10 [1,0,0,8,9,4,7,0,6,0,3,2] [] Required := by
  refine priced 10005 [(83,p 0x19314932620e2d0612828941079a3082),(909,p 0xc98a49525071283084146922082),(413,p 0x3262924c841c48e1882)] ?_
  decide +kernel

theorem step88685 : Forces 13 101 10 [1,0,0,8,0,4,7,9,6,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step88686 : Forces 13 101 10 [1,0,0,8,0,4,7,0,6,9,3,2] [] Required := by
  refine priced 10001 [(233,p 0x64a41c4a0c4472905922082),(930,p 0x4c941c420c3c62904922082),(697,p 0x4c841c420c3c629048e1882)] ?_
  decide +kernel

theorem step42753 : Forces 13 101 9 [1,0,0,8,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88682⟩, step88683⟩, True.intro⟩, step88684⟩, True.intro⟩, True.intro⟩, step88685⟩, True.intro⟩, step88686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88687 : Forces 13 101 10 [1,0,0,0,8,4,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step391648 : Forces 13 101 14 [1,9,0,0,8,4,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step426827 : Forces 13 101 15 [1,9,13,0,8,4,7,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426828 : Forces 13 101 15 [1,9,13,14,8,4,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step442424 : Forces 13 101 16 [1,9,13,0,8,4,7,14,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442425 : Forces 13 101 16 [1,9,13,15,8,4,7,14,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step442426 : Forces 13 101 16 [1,9,13,0,8,4,7,14,6,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step426829 : Forces 13 101 15 [1,9,13,0,8,4,7,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step442424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426830 : Forces 13 101 15 [1,9,13,0,8,4,7,0,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step391649 : Forces 13 101 14 [1,9,13,0,8,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426829⟩, True.intro⟩, step426830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426831 : Forces 13 101 15 [1,9,0,13,8,4,7,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step442427 : Forces 13 101 16 [1,9,14,13,8,4,7,0,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442428 : Forces 13 101 16 [1,9,14,13,8,4,7,15,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step442429 : Forces 13 101 16 [1,9,14,13,8,4,7,0,6,15,3,2] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step426832 : Forces 13 101 15 [1,9,14,13,8,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step442427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442428⟩, True.intro⟩, step442429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step426833 : Forces 13 101 15 [1,9,0,13,8,4,7,14,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step426834 : Forces 13 101 15 [1,9,0,13,8,4,7,0,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step391650 : Forces 13 101 14 [1,9,0,13,8,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step426832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426833⟩, True.intro⟩, step426834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step391651 : Forces 13 101 14 [1,9,0,0,8,4,7,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step391652 : Forces 13 101 14 [1,9,0,0,8,4,7,0,6,13,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step324920 : Forces 13 101 13 [1,9,0,0,8,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step391648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step391649⟩, step391650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step391651⟩, True.intro⟩, step391652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230699 : Forces 13 101 12 [1,9,0,0,8,4,7,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step324920
  decide +kernel

theorem step151046 : Forces 13 101 11 [1,9,0,0,8,4,7,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230699
  decide +kernel

theorem step88688 : Forces 13 101 10 [1,9,0,0,8,4,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151046
  decide +kernel

theorem step151047 : Forces 13 101 11 [1,0,9,0,8,4,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151048 : Forces 13 101 11 [1,10,9,0,8,4,7,0,6,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151049 : Forces 13 101 11 [1,0,9,10,8,4,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step151050 : Forces 13 101 11 [1,0,9,0,8,4,7,10,6,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step151051 : Forces 13 101 11 [1,0,9,0,8,4,7,0,6,10,3,2] [] Required := by
  refine collision 4 7 8 11 19 ?_
  decide +kernel

theorem step88689 : Forces 13 101 10 [1,0,9,0,8,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151048⟩, True.intro⟩, step151049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151050⟩, True.intro⟩, step151051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88690 : Forces 13 101 10 [1,0,0,9,8,4,7,0,6,0,3,2] [] Required := by
  refine priced 10005 [(83,p 0x19314932620e2d0612828941079a3082),(909,p 0xc98a49525071283084146922082),(413,p 0x3262924c841c48e1882)] ?_
  decide +kernel

theorem step88691 : Forces 13 101 10 [1,0,0,0,8,4,7,9,6,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step88692 : Forces 13 101 10 [1,0,0,0,8,4,7,0,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42754 : Forces 13 101 9 [1,0,0,0,8,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step88687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88688⟩, step88689⟩, step88690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88691⟩, True.intro⟩, step88692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42755 : Forces 13 101 9 [1,0,0,0,0,4,7,8,6,0,3,2] [] Required := by
  refine priced 10001 [(385,p 0x19314918a40a51c99e6922082),(769,p 0x64c52479a4922082),(384,p 0x64a52479648e1882),(770,p 0x59238a1082)] ?_
  decide +kernel

theorem step42756 : Forces 13 101 9 [1,0,0,0,0,4,7,0,6,8,3,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step19233 : Forces 13 101 8 [1,0,0,0,0,4,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42751⟩, step42752⟩, step42753⟩, step42754⟩, True.intro⟩, True.intro⟩, step42755⟩, True.intro⟩, step42756⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
