import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13629 : Forces 13 101 8 [1,0,3,0,0,0,5,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step13630 : Forces 13 101 8 [1,7,3,0,0,0,5,0,0,0,2,4] [] Required := by
  refine priced 10002 [(1429,p 0x6594c941c89e58a41842082102),(1428,p 0x55344841c7962108)] ?_
  decide +kernel

theorem step13631 : Forces 13 101 8 [1,0,3,7,0,0,5,0,0,0,2,4] [] Required := by
  refine priced 10000 [(263,p 0x65964b41c9a241481ca3162882),(263,p 0x6594c941c89e314814a3122082),(790,p 0x6574c941c89e294814a3122082),(263,p 0x32ba64a0e44f14a4122082)] ?_
  decide +kernel

theorem step29617 : Forces 13 101 9 [1,0,3,0,7,0,5,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step116803 : Forces 13 101 11 [1,8,3,0,7,0,5,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step116804 : Forces 13 101 11 [1,8,3,10,7,0,5,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step116805 : Forces 13 101 11 [1,8,3,0,7,10,5,0,0,0,2,4] [] Required := by
  refine priced 10002 [(435,p 0x195d3250710830841478a41852082902),(1739,p 0x5d344841c2108),(2174,p 0x174c84202108),(1739,p 0x4c84202108)] ?_
  decide +kernel

theorem step116806 : Forces 13 101 11 [1,8,3,0,7,0,5,10,0,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x195c94a04a4e44731458a41842082102),(1666,p 0x5494a4318c)] ?_
  decide +kernel

theorem step116807 : Forces 13 101 11 [1,8,3,0,7,0,5,0,10,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step116808 : Forces 13 101 11 [1,8,3,0,7,0,5,0,0,10,2,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step63106 : Forces 13 101 10 [1,8,3,0,7,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step116803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116804⟩, True.intro⟩, step116805⟩, True.intro⟩, step116806⟩, step116807⟩, step116808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29618 : Forces 13 101 9 [1,8,3,0,7,0,5,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63106
  decide +kernel

theorem step29619 : Forces 13 101 9 [1,0,3,8,7,0,5,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step63107 : Forces 13 101 10 [1,0,3,0,7,8,5,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step63108 : Forces 13 101 10 [1,9,3,0,7,8,5,0,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step63109 : Forces 13 101 10 [1,0,3,9,7,8,5,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step63110 : Forces 13 101 10 [1,0,3,0,7,8,5,9,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step116809 : Forces 13 101 11 [1,0,3,0,7,8,5,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116810 : Forces 13 101 11 [1,10,3,0,7,8,5,0,9,0,2,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step116811 : Forces 13 101 11 [1,0,3,10,7,8,5,0,9,0,2,4] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step116812 : Forces 13 101 11 [1,0,3,0,7,8,5,10,9,0,2,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step116813 : Forces 13 101 11 [1,0,3,0,7,8,5,0,9,10,2,4] [] Required := by
  refine priced 10 [(1,p 0x13250710830b1483122082),(1,p 0x13250710830b14830e1882)] ?_
  decide +kernel

theorem step63111 : Forces 13 101 10 [1,0,3,0,7,8,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step116809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116810⟩, True.intro⟩, step116811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116812⟩, True.intro⟩, step116813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63112 : Forces 13 101 10 [1,0,3,0,7,8,5,0,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step29620 : Forces 13 101 9 [1,0,3,0,7,8,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63108⟩, True.intro⟩, step63109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63110⟩, step63111⟩, step63112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63113 : Forces 13 101 10 [1,0,3,0,7,0,5,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63114 : Forces 13 101 10 [1,9,3,0,7,0,5,8,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step63115 : Forces 13 101 10 [1,0,3,9,7,0,5,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63116 : Forces 13 101 10 [1,0,3,0,7,9,5,8,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63117 : Forces 13 101 10 [1,0,3,0,7,0,5,8,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63118 : Forces 13 101 10 [1,0,3,0,7,0,5,8,0,9,2,4] [] Required := by
  refine priced 10002 [(227,p 0xc98940c49c990628f1c83162882),(455,p 0xc98940c49c990628f1883162882),(909,p 0x94a478c628910830e1882),(227,p 0x25290c630910830e1882)] ?_
  decide +kernel

theorem step29621 : Forces 13 101 9 [1,0,3,0,7,0,5,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63114⟩, True.intro⟩, step63115⟩, True.intro⟩, step63116⟩, True.intro⟩, True.intro⟩, step63117⟩, step63118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63119 : Forces 13 101 10 [1,0,3,0,7,0,5,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step186431 : Forces 13 101 12 [1,9,3,0,7,0,5,0,8,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186432 : Forces 13 101 12 [1,9,3,11,7,0,5,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step409845 : Forces 13 101 15 [1,9,3,0,7,11,5,0,8,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409846 : Forces 13 101 15 [1,9,3,14,7,11,5,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step434752 : Forces 13 101 16 [1,9,3,0,7,11,5,14,8,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434753 : Forces 13 101 16 [1,9,3,15,7,11,5,14,8,0,2,4] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step434754 : Forces 13 101 16 [1,9,3,0,7,11,5,14,8,15,2,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step409847 : Forces 13 101 15 [1,9,3,0,7,11,5,14,8,0,2,4] [] Required := by
  refine splitGap ?_ step434752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409848 : Forces 13 101 15 [1,9,3,0,7,11,5,0,8,14,2,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step361000 : Forces 13 101 14 [1,9,3,0,7,11,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step409845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409847⟩, True.intro⟩, step409848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274944 : Forces 13 101 13 [1,9,3,0,7,11,5,0,8,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361000
  decide +kernel

theorem step186433 : Forces 13 101 12 [1,9,3,0,7,11,5,0,8,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274944
  decide +kernel

theorem step409849 : Forces 13 101 15 [1,9,3,0,7,0,5,11,8,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409850 : Forces 13 101 15 [1,9,3,14,7,0,5,11,8,0,2,4] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step409851 : Forces 13 101 15 [1,9,3,0,7,14,5,11,8,0,2,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step409852 : Forces 13 101 15 [1,9,3,0,7,0,5,11,8,14,2,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step361001 : Forces 13 101 14 [1,9,3,0,7,0,5,11,8,0,2,4] [] Required := by
  refine splitGap ?_ step409849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409850⟩, True.intro⟩, step409851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274945 : Forces 13 101 13 [1,9,3,0,7,0,5,11,8,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361001
  decide +kernel

theorem step186434 : Forces 13 101 12 [1,9,3,0,7,0,5,11,8,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274945
  decide +kernel

theorem step186435 : Forces 13 101 12 [1,9,3,0,7,0,5,0,8,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116814 : Forces 13 101 11 [1,9,3,0,7,0,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step186431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186432⟩, True.intro⟩, step186433⟩, True.intro⟩, step186434⟩, True.intro⟩, step186435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63120 : Forces 13 101 10 [1,9,3,0,7,0,5,0,8,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116814
  decide +kernel

theorem step63121 : Forces 13 101 10 [1,0,3,9,7,0,5,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step116815 : Forces 13 101 11 [1,0,3,0,7,9,5,0,8,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116816 : Forces 13 101 11 [1,10,3,0,7,9,5,0,8,0,2,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step116817 : Forces 13 101 11 [1,0,3,10,7,9,5,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116818 : Forces 13 101 11 [1,0,3,0,7,9,5,10,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116819 : Forces 13 101 11 [1,0,3,0,7,9,5,0,8,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step63122 : Forces 13 101 10 [1,0,3,0,7,9,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step116815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116816⟩, True.intro⟩, step116817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116818⟩, True.intro⟩, step116819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63123 : Forces 13 101 10 [1,0,3,0,7,0,5,9,8,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63124 : Forces 13 101 10 [1,0,3,0,7,0,5,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step29622 : Forces 13 101 9 [1,0,3,0,7,0,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63120⟩, True.intro⟩, step63121⟩, True.intro⟩, step63122⟩, True.intro⟩, step63123⟩, True.intro⟩, step63124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29623 : Forces 13 101 9 [1,0,3,0,7,0,5,0,0,8,2,4] [] Required := by
  refine priced 10000 [(370,p 0x1964c41c990628f1c83162882),(93,p 0x1964c41c890628b1483162882),(185,p 0x194c941c88e628b1483122082),(556,p 0x174c841c78e628b14830e1882),(740,p 0x1344841c78c628910830e1882)] ?_
  decide +kernel

theorem step13632 : Forces 13 101 8 [1,0,3,0,7,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29618⟩, True.intro⟩, step29619⟩, True.intro⟩, step29620⟩, True.intro⟩, step29621⟩, step29622⟩, step29623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29624 : Forces 13 101 9 [1,0,3,0,0,7,5,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step29625 : Forces 13 101 9 [1,8,3,0,0,7,5,0,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step29626 : Forces 13 101 9 [1,0,3,8,0,7,5,0,0,0,2,4] [] Required := by
  refine priced 10001 [(357,p 0x32cb25a0e25062239481ca3162882),(179,p 0x32ca64a0e21061e314814a3122082),(893,p 0x32ba64a0e21061e294814a3122082),(178,p 0x329a2420e14a50e1882)] ?_
  decide +kernel

theorem step63125 : Forces 13 101 10 [1,0,3,0,8,7,5,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step63126 : Forces 13 101 10 [1,9,3,0,8,7,5,0,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step63127 : Forces 13 101 10 [1,0,3,9,8,7,5,0,0,0,2,4] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step63128 : Forces 13 101 10 [1,0,3,0,8,7,5,9,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step116820 : Forces 13 101 11 [1,0,3,0,8,7,5,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116821 : Forces 13 101 11 [1,10,3,0,8,7,5,0,9,0,2,4] [] Required := by
  refine priced 10004 [(455,p 0xc98a495250712830841478e41852082902),(2272,p 0x18a5112107122106),(1818,p 0x4210)] ?_
  decide +kernel

theorem step116822 : Forces 13 101 11 [1,0,3,10,8,7,5,0,9,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116823 : Forces 13 101 11 [1,0,3,0,8,7,5,10,9,0,2,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step116824 : Forces 13 101 11 [1,0,3,0,8,7,5,0,9,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63129 : Forces 13 101 10 [1,0,3,0,8,7,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step116820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116821⟩, True.intro⟩, step116822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116823⟩, True.intro⟩, step116824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63130 : Forces 13 101 10 [1,0,3,0,8,7,5,0,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step29627 : Forces 13 101 9 [1,0,3,0,8,7,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63126⟩, True.intro⟩, step63127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63128⟩, step63129⟩, step63130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29628 : Forces 13 101 9 [1,0,3,0,0,7,5,8,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step63131 : Forces 13 101 10 [1,0,3,0,0,7,5,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step63132 : Forces 13 101 10 [1,9,3,0,0,7,5,0,8,0,2,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step63133 : Forces 13 101 10 [1,0,3,9,0,7,5,0,8,0,2,4] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step116825 : Forces 13 101 11 [1,0,3,0,9,7,5,0,8,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step434755 : Forces 13 101 16 [1,10,3,0,9,7,5,0,8,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step434756 : Forces 13 101 16 [1,10,3,15,9,7,5,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449475 : Forces 13 101 18 [1,10,3,0,9,7,5,15,8,0,2,4] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449476 : Forces 13 101 18 [1,10,3,17,9,7,5,15,8,0,2,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step449477 : Forces 13 101 18 [1,10,3,0,9,7,5,15,8,17,2,4] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step445382 : Forces 13 101 17 [1,10,3,0,9,7,5,15,8,0,2,4] [] Required := by
  refine splitGap ?_ step449475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434757 : Forces 13 101 16 [1,10,3,0,9,7,5,15,8,0,2,4] [] Required := by
  refine advance 4 6 ?_ step445382
  decide +kernel

theorem step434758 : Forces 13 101 16 [1,10,3,0,9,7,5,0,8,15,2,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step409853 : Forces 13 101 15 [1,10,3,0,9,7,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step434755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434757⟩, True.intro⟩, step434758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361002 : Forces 13 101 14 [1,10,3,0,9,7,5,0,8,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409853
  decide +kernel

theorem step274946 : Forces 13 101 13 [1,10,3,0,9,7,5,0,8,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361002
  decide +kernel

theorem step186436 : Forces 13 101 12 [1,10,3,0,9,7,5,0,8,0,2,4] [] Required := by
  refine advance 5 7 ?_ step274946
  decide +kernel

theorem step116826 : Forces 13 101 11 [1,10,3,0,9,7,5,0,8,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186436
  decide +kernel

theorem step116827 : Forces 13 101 11 [1,0,3,10,9,7,5,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116828 : Forces 13 101 11 [1,0,3,0,9,7,5,10,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116829 : Forces 13 101 11 [1,0,3,0,9,7,5,0,8,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step63134 : Forces 13 101 10 [1,0,3,0,9,7,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step116825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116826⟩, True.intro⟩, step116827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116828⟩, True.intro⟩, step116829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63135 : Forces 13 101 10 [1,0,3,0,0,7,5,9,8,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63136 : Forces 13 101 10 [1,0,3,0,0,7,5,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step29629 : Forces 13 101 9 [1,0,3,0,0,7,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63132⟩, True.intro⟩, step63133⟩, step63134⟩, True.intro⟩, True.intro⟩, step63135⟩, True.intro⟩, step63136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29630 : Forces 13 101 9 [1,0,3,0,0,7,5,0,0,8,2,4] [] Required := by
  refine priced 9999 [(128,p 0x1964a41c4a0c44f1c83122082),(513,p 0x1954941c420c3cd1883122082),(256,p 0x194c941c420c3cd1083122082),(770,p 0x174c841c420c3cb10830e1882),(384,p 0x1344841c420c34910830e1882)] ?_
  decide +kernel

theorem step13633 : Forces 13 101 8 [1,0,3,0,0,7,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29625⟩, True.intro⟩, step29626⟩, step29627⟩, True.intro⟩, True.intro⟩, step29628⟩, step29629⟩, step29630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29631 : Forces 13 101 9 [1,0,3,0,0,0,5,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step29632 : Forces 13 101 9 [1,8,3,0,0,0,5,7,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step29633 : Forces 13 101 9 [1,0,3,8,0,0,5,7,0,0,2,4] [] Required := by
  refine priced 10005 [(323,p 0x32c98940c49c9a241481ca3162882),(1129,p 0x32b92940949c89e294814a3122082),(161,p 0xc92949114a50e1882)] ?_
  decide +kernel

theorem step63137 : Forces 13 101 10 [1,0,3,0,8,0,5,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63138 : Forces 13 101 10 [1,9,3,0,8,0,5,7,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step63139 : Forces 13 101 10 [1,0,3,9,8,0,5,7,0,0,2,4] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step63140 : Forces 13 101 10 [1,0,3,0,8,9,5,7,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63141 : Forces 13 101 10 [1,0,3,0,8,0,5,7,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63142 : Forces 13 101 10 [1,0,3,0,8,0,5,7,0,9,2,4] [] Required := by
  refine priced 10002 [(227,p 0xc98940c49c990628f1c83162882),(455,p 0xc98940c49c990628f1883162882),(909,p 0x94a478c628910830e1882),(227,p 0x25290c630910830e1882)] ?_
  decide +kernel

theorem step29634 : Forces 13 101 9 [1,0,3,0,8,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63138⟩, True.intro⟩, step63139⟩, True.intro⟩, step63140⟩, True.intro⟩, True.intro⟩, step63141⟩, step63142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29635 : Forces 13 101 9 [1,0,3,0,0,8,5,7,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step29636 : Forces 13 101 9 [1,0,3,0,0,0,5,7,8,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step29637 : Forces 13 101 9 [1,0,3,0,0,0,5,7,0,8,2,4] [] Required := by
  refine priced 9998 [(526,p 0x19312818939344f1c83162882),(263,p 0x192d2812939144b1483122082),(790,p 0x12948f34910830e1882),(263,p 0x12948d2c910830e1882)] ?_
  decide +kernel

theorem step13634 : Forces 13 101 8 [1,0,3,0,0,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29632⟩, True.intro⟩, step29633⟩, step29634⟩, step29635⟩, True.intro⟩, True.intro⟩, step29636⟩, step29637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29638 : Forces 13 101 9 [1,0,3,0,0,0,5,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step29639 : Forces 13 101 9 [1,8,3,0,0,0,5,0,7,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58a41842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step29640 : Forces 13 101 9 [1,0,3,8,0,0,5,0,7,0,2,4] [] Required := by
  refine priced 10003 [(103,p 0x32629264c41c9a639481ca3162882),(420,p 0x32629254941c99e394818a3162882),(271,p 0x32629254941c99e294814a3122082),(421,p 0x3262924c941c99e294814a3122082),(234,p 0x3262924c941c79a294814a3122082),(65,p 0x992838f14a50e1882)] ?_
  decide +kernel

theorem step63143 : Forces 13 101 10 [1,0,3,0,8,0,5,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step63144 : Forces 13 101 10 [1,9,3,0,8,0,5,0,7,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step63145 : Forces 13 101 10 [1,0,3,9,8,0,5,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step116830 : Forces 13 101 11 [1,0,3,0,8,9,5,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116831 : Forces 13 101 11 [1,10,3,0,8,9,5,0,7,0,2,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step116832 : Forces 13 101 11 [1,0,3,10,8,9,5,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116833 : Forces 13 101 11 [1,0,3,0,8,9,5,10,7,0,2,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step116834 : Forces 13 101 11 [1,0,3,0,8,9,5,0,7,10,2,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63146 : Forces 13 101 10 [1,0,3,0,8,9,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step116830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116831⟩, True.intro⟩, step116832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116833⟩, True.intro⟩, step116834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63147 : Forces 13 101 10 [1,0,3,0,8,0,5,9,7,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63148 : Forces 13 101 10 [1,0,3,0,8,0,5,0,7,9,2,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step29641 : Forces 13 101 9 [1,0,3,0,8,0,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63144⟩, True.intro⟩, step63145⟩, True.intro⟩, step63146⟩, True.intro⟩, step63147⟩, True.intro⟩, step63148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63149 : Forces 13 101 10 [1,0,3,0,0,8,5,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step63150 : Forces 13 101 10 [1,9,3,0,0,8,5,0,7,0,2,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step63151 : Forces 13 101 10 [1,0,3,9,0,8,5,0,7,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step116835 : Forces 13 101 11 [1,0,3,0,9,8,5,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116836 : Forces 13 101 11 [1,10,3,0,9,8,5,0,7,0,2,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step116837 : Forces 13 101 11 [1,0,3,10,9,8,5,0,7,0,2,4] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step116838 : Forces 13 101 11 [1,0,3,0,9,8,5,10,7,0,2,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step116839 : Forces 13 101 11 [1,0,3,0,9,8,5,0,7,10,2,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step63152 : Forces 13 101 10 [1,0,3,0,9,8,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step116835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116836⟩, True.intro⟩, step116837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116838⟩, True.intro⟩, step116839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63153 : Forces 13 101 10 [1,0,3,0,0,8,5,9,7,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63154 : Forces 13 101 10 [1,0,3,0,0,8,5,0,7,9,2,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41c520c4d120831a3082),(104,p 0x64b41c520c4cf1c831a3082),(48,p 0x64b41c520c44f1c831a3082),(19,p 0x64b41c420c44f1c83162882),(200,p 0x64b41c420c44d1883162882),(200,p 0x64a41c420c44d1883162882),(19,p 0x5ca41c420c44d1883162882),(19,p 0x5c841c420c3cd1483162882),(57,p 0x5c841c420c3cb1483122082),(38,p 0x54841c420c3cb1483122082),(19,p 0x54841c420c34b1483122082),(915,p 0x22420e34910830e1882)] ?_
  decide +kernel

theorem step29642 : Forces 13 101 9 [1,0,3,0,0,8,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63150⟩, True.intro⟩, step63151⟩, step63152⟩, True.intro⟩, True.intro⟩, step63153⟩, True.intro⟩, step63154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29643 : Forces 13 101 9 [1,0,3,0,0,0,5,8,7,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step29644 : Forces 13 101 9 [1,0,3,0,0,0,5,0,7,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step13635 : Forces 13 101 8 [1,0,3,0,0,0,5,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step29638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29639⟩, True.intro⟩, step29640⟩, step29641⟩, step29642⟩, True.intro⟩, step29643⟩, True.intro⟩, step29644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13636 : Forces 13 101 8 [1,0,3,0,0,0,5,0,0,7,2,4] [] Required := by
  refine priced 10005 [(541,p 0x32c98839344f1c83162882),(135,p 0x3299083913cb1483122082),(135,p 0x2a890838f34b14830e1882),(946,p 0x2a890838f34910830e1882),(135,p 0x26890838d2c910830e1882)] ?_
  decide +kernel

theorem step6452 : Forces 13 101 7 [1,0,3,0,0,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step13629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13630⟩, True.intro⟩, step13631⟩, step13632⟩, step13633⟩, True.intro⟩, step13634⟩, step13635⟩, step13636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2527 : Forces 13 101 6 [1,0,3,0,0,0,5,0,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6452
  decide +kernel

end Pure13L101
