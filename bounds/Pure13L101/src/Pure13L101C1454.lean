import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3232 : Forces 13 101 6 [1,0,0,0,0,0,4,5,3,0,0,2] [] Required := by
  refine priced 10002 [(364,p 0x1964c52462903147329a27962882),(181,p 0x1964c524629031472a99e5962882),(61,p 0xcb2629231482689e5962882),(182,p 0xcb2629231482689e5922082),(848,p 0xc5ac59238e1882)] ?_
  decide +kernel

theorem step3233 : Forces 13 101 6 [1,0,0,0,0,0,4,0,3,5,0,2] [] Required := by
  refine priced 10002 [(254,p 0x19316a18b49931072a99e7962882),(355,p 0x19316a18b49529072279e5922082),(76,p 0x19316a18b49529071e79e5922082),(356,p 0x19316a18b49325071e79a4922082),(456,p 0x19316a18b49325071e79648e1882),(77,p 0x3c529438e1882)] ?_
  decide +kernel

theorem step8473 : Forces 13 101 7 [1,0,0,0,0,0,4,0,3,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

theorem step8474 : Forces 13 101 7 [1,6,0,0,0,0,4,0,3,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step40511 : Forces 13 101 9 [1,0,6,0,0,0,4,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step145013 : Forces 13 101 11 [1,8,6,0,0,0,4,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step223549 : Forces 13 101 12 [1,8,6,10,0,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step316995 : Forces 13 101 13 [1,8,6,10,11,0,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step316996 : Forces 13 101 13 [1,8,6,10,11,12,4,0,3,0,5,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step316997 : Forces 13 101 13 [1,8,6,10,11,0,4,12,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316998 : Forces 13 101 13 [1,8,6,10,11,0,4,0,3,12,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223550 : Forces 13 101 12 [1,8,6,10,11,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316996⟩, True.intro⟩, step316997⟩, True.intro⟩, step316998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223551 : Forces 13 101 12 [1,8,6,10,0,11,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step223552 : Forces 13 101 12 [1,8,6,10,0,0,4,11,3,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223553 : Forces 13 101 12 [1,8,6,10,0,0,4,0,3,11,5,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step145014 : Forces 13 101 11 [1,8,6,10,0,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223550⟩, step223551⟩, True.intro⟩, step223552⟩, True.intro⟩, step223553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223554 : Forces 13 101 12 [1,8,6,0,10,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step316999 : Forces 13 101 13 [1,8,6,11,10,0,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317000 : Forces 13 101 13 [1,8,6,11,10,12,4,0,3,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step317001 : Forces 13 101 13 [1,8,6,11,10,0,4,12,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step317002 : Forces 13 101 13 [1,8,6,11,10,0,4,0,3,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step223555 : Forces 13 101 12 [1,8,6,11,10,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step316999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317000⟩, True.intro⟩, step317001⟩, True.intro⟩, step317002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223556 : Forces 13 101 12 [1,8,6,0,10,11,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step223557 : Forces 13 101 12 [1,8,6,0,10,0,4,11,3,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223558 : Forces 13 101 12 [1,8,6,0,10,0,4,0,3,11,5,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step145015 : Forces 13 101 11 [1,8,6,0,10,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223555⟩, True.intro⟩, step223556⟩, True.intro⟩, step223557⟩, True.intro⟩, step223558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145016 : Forces 13 101 11 [1,8,6,0,0,10,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step145017 : Forces 13 101 11 [1,8,6,0,0,0,4,10,3,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step145018 : Forces 13 101 11 [1,8,6,0,0,0,4,0,3,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step84065 : Forces 13 101 10 [1,8,6,0,0,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step145013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145014⟩, step145015⟩, step145016⟩, True.intro⟩, step145017⟩, True.intro⟩, step145018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40512 : Forces 13 101 9 [1,8,6,0,0,0,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step84065
  decide +kernel

theorem step40513 : Forces 13 101 9 [1,0,6,8,0,0,4,0,3,0,5,2] [] Required := by
  refine priced 9999 [(122,p 0x32629264c41c9a639481ca3162882),(122,p 0x32629254941c99e394818a3162882),(366,p 0x32629254941c99e314814a3162882),(610,p 0x3262924c941c99e294814a3122082),(243,p 0x3262924c941c89e294814a3122082)] ?_
  decide +kernel

theorem step84066 : Forces 13 101 10 [1,0,6,0,8,0,4,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223559 : Forces 13 101 12 [1,9,6,0,8,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317003 : Forces 13 101 13 [1,9,6,11,8,0,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317004 : Forces 13 101 13 [1,9,6,11,8,12,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step317005 : Forces 13 101 13 [1,9,6,11,8,0,4,12,3,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step317006 : Forces 13 101 13 [1,9,6,11,8,0,4,0,3,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step223560 : Forces 13 101 12 [1,9,6,11,8,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step317003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317004⟩, True.intro⟩, step317005⟩, True.intro⟩, step317006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223561 : Forces 13 101 12 [1,9,6,0,8,11,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step223562 : Forces 13 101 12 [1,9,6,0,8,0,4,11,3,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step223563 : Forces 13 101 12 [1,9,6,0,8,0,4,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step145019 : Forces 13 101 11 [1,9,6,0,8,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223560⟩, True.intro⟩, step223561⟩, True.intro⟩, step223562⟩, True.intro⟩, step223563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84067 : Forces 13 101 10 [1,9,6,0,8,0,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step145019
  decide +kernel

theorem step84068 : Forces 13 101 10 [1,0,6,9,8,0,4,0,3,0,5,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step145020 : Forces 13 101 11 [1,0,6,0,8,9,4,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145021 : Forces 13 101 11 [1,10,6,0,8,9,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step145022 : Forces 13 101 11 [1,0,6,10,8,9,4,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145023 : Forces 13 101 11 [1,0,6,0,8,9,4,10,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step145024 : Forces 13 101 11 [1,0,6,0,8,9,4,0,3,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step84069 : Forces 13 101 10 [1,0,6,0,8,9,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step145020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145021⟩, True.intro⟩, step145022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145023⟩, True.intro⟩, step145024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84070 : Forces 13 101 10 [1,0,6,0,8,0,4,9,3,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84071 : Forces 13 101 10 [1,0,6,0,8,0,4,0,3,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40514 : Forces 13 101 9 [1,0,6,0,8,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step84066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84067⟩, True.intro⟩, step84068⟩, True.intro⟩, step84069⟩, True.intro⟩, step84070⟩, True.intro⟩, step84071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84072 : Forces 13 101 10 [1,0,6,0,0,8,4,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step223564 : Forces 13 101 12 [1,9,6,0,0,8,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223565 : Forces 13 101 12 [1,9,6,11,0,8,4,0,3,0,5,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262924c941c4a0c3c72902946),(556,p 0x193149264a0e25061e2948)] ?_
  decide +kernel

theorem step386449 : Forces 13 101 14 [1,9,6,0,11,8,4,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386450 : Forces 13 101 14 [1,9,6,13,11,8,4,0,3,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step386451 : Forces 13 101 14 [1,9,6,0,11,8,4,13,3,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step386452 : Forces 13 101 14 [1,9,6,0,11,8,4,0,3,13,5,2] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step317007 : Forces 13 101 13 [1,9,6,0,11,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386451⟩, True.intro⟩, step386452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223566 : Forces 13 101 12 [1,9,6,0,11,8,4,0,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step317007
  decide +kernel

theorem step223567 : Forces 13 101 12 [1,9,6,0,0,8,4,11,3,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step223568 : Forces 13 101 12 [1,9,6,0,0,8,4,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step145025 : Forces 13 101 11 [1,9,6,0,0,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223565⟩, step223566⟩, True.intro⟩, True.intro⟩, step223567⟩, True.intro⟩, step223568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84073 : Forces 13 101 10 [1,9,6,0,0,8,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step145025
  decide +kernel

theorem step84074 : Forces 13 101 10 [1,0,6,9,0,8,4,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step145026 : Forces 13 101 11 [1,0,6,0,9,8,4,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145027 : Forces 13 101 11 [1,10,6,0,9,8,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step145028 : Forces 13 101 11 [1,0,6,10,9,8,4,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145029 : Forces 13 101 11 [1,0,6,0,9,8,4,10,3,0,5,2] [] Required := by
  refine collision 4 6 6 9 17 ?_
  decide +kernel

theorem step145030 : Forces 13 101 11 [1,0,6,0,9,8,4,0,3,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step84075 : Forces 13 101 10 [1,0,6,0,9,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step145026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145027⟩, True.intro⟩, step145028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145029⟩, True.intro⟩, step145030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84076 : Forces 13 101 10 [1,0,6,0,0,8,4,9,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step84077 : Forces 13 101 10 [1,0,6,0,0,8,4,0,3,9,5,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step40515 : Forces 13 101 9 [1,0,6,0,0,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step84072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84073⟩, True.intro⟩, step84074⟩, step84075⟩, True.intro⟩, True.intro⟩, step84076⟩, True.intro⟩, step84077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40516 : Forces 13 101 9 [1,0,6,0,0,0,4,8,3,0,5,2] [] Required := by
  refine priced 10000 [(417,p 0x326292314818a3934cf1883162882),(416,p 0x326292314818a39344f1483162882),(834,p 0x3cb10840e1882)] ?_
  decide +kernel

theorem step40517 : Forces 13 101 9 [1,0,6,0,0,0,4,0,3,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step18318 : Forces 13 101 8 [1,0,6,0,0,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40512⟩, True.intro⟩, step40513⟩, step40514⟩, step40515⟩, True.intro⟩, step40516⟩, True.intro⟩, step40517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8475 : Forces 13 101 7 [1,0,6,0,0,0,4,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18318
  decide +kernel

theorem step40518 : Forces 13 101 9 [1,0,0,6,0,0,4,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step145031 : Forces 13 101 11 [1,8,0,6,0,0,4,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step223569 : Forces 13 101 12 [1,8,10,6,0,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step223570 : Forces 13 101 12 [1,8,10,6,11,0,4,0,3,0,5,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492a520e4c73143988),(666,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step223571 : Forces 13 101 12 [1,8,10,6,0,11,4,0,3,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step223572 : Forces 13 101 12 [1,8,10,6,0,0,4,11,3,0,5,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step223573 : Forces 13 101 12 [1,8,10,6,0,0,4,0,3,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step145032 : Forces 13 101 11 [1,8,10,6,0,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223570⟩, step223571⟩, True.intro⟩, step223572⟩, True.intro⟩, step223573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223574 : Forces 13 101 12 [1,8,0,6,10,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223575 : Forces 13 101 12 [1,8,11,6,10,0,4,0,3,0,5,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492a520e4c73143988),(666,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step223576 : Forces 13 101 12 [1,8,0,6,10,11,4,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step223577 : Forces 13 101 12 [1,8,0,6,10,0,4,11,3,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step223578 : Forces 13 101 12 [1,8,0,6,10,0,4,0,3,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step145033 : Forces 13 101 11 [1,8,0,6,10,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223575⟩, True.intro⟩, True.intro⟩, step223576⟩, True.intro⟩, step223577⟩, True.intro⟩, step223578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145034 : Forces 13 101 11 [1,8,0,6,0,10,4,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step223579 : Forces 13 101 12 [1,8,0,6,0,0,4,10,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step223580 : Forces 13 101 12 [1,8,11,6,0,0,4,10,3,0,5,2] [] Required := by
  refine collision 2 4 6 9 17 ?_
  decide +kernel

theorem step223581 : Forces 13 101 12 [1,8,0,6,11,0,4,10,3,0,5,2] [] Required := by
  refine collision 3 5 6 9 17 ?_
  decide +kernel

theorem step223582 : Forces 13 101 12 [1,8,0,6,0,11,4,10,3,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520628e29462649483c618830c2),(4,p 0x32629229481e31482c418820c2)] ?_
  decide +kernel

theorem step223583 : Forces 13 101 12 [1,8,0,6,0,0,4,10,3,11,5,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step145035 : Forces 13 101 11 [1,8,0,6,0,0,4,10,3,0,5,2] [] Required := by
  refine splitGap ?_ step223579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223580⟩, True.intro⟩, step223581⟩, step223582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145036 : Forces 13 101 11 [1,8,0,6,0,0,4,0,3,10,5,2] [] Required := by
  refine priced 10003 [(571,p 0x64a41c99e39482c418820c2),(858,p 0x54941c79e39482c418820c2)] ?_
  decide +kernel

theorem step84078 : Forces 13 101 10 [1,8,0,6,0,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step145031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145032⟩, True.intro⟩, step145033⟩, step145034⟩, True.intro⟩, step145035⟩, True.intro⟩, step145036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40519 : Forces 13 101 9 [1,8,0,6,0,0,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step84078
  decide +kernel

theorem step84079 : Forces 13 101 10 [1,0,8,6,0,0,4,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step223584 : Forces 13 101 12 [1,9,8,6,0,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step223585 : Forces 13 101 12 [1,9,8,6,11,0,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step223586 : Forces 13 101 12 [1,9,8,6,0,11,4,0,3,0,5,2] [] Required := by
  refine priced 10003 [(357,p 0xc98a495250712830f1ca40c51852882942),(1072,p 0x32629254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step223587 : Forces 13 101 12 [1,9,8,6,0,0,4,11,3,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step223588 : Forces 13 101 12 [1,9,8,6,0,0,4,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step145037 : Forces 13 101 11 [1,9,8,6,0,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223585⟩, step223586⟩, True.intro⟩, step223587⟩, True.intro⟩, step223588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84080 : Forces 13 101 10 [1,9,8,6,0,0,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step145037
  decide +kernel

theorem step84081 : Forces 13 101 10 [1,0,8,6,9,0,4,0,3,0,5,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84082 : Forces 13 101 10 [1,0,8,6,0,9,4,0,3,0,5,2] [] Required := by
  refine priced 10000 [(161,p 0x19314932520e25062639481ca3162882),(162,p 0x1931492a4a0e25061e314814a3122082),(483,p 0x193149264a0e25061e314814a3122082),(323,p 0xc98a493250710830f18a4122082),(484,p 0xc96a493250710830f18a4122082)] ?_
  decide +kernel

theorem step84083 : Forces 13 101 10 [1,0,8,6,0,0,4,9,3,0,5,2] [] Required := by
  refine priced 10002 [(444,p 0x19314918a40c51c9a2394818a3162882),(445,p 0xc98a48c5209a2394814a3162882),(667,p 0x14a50f14a50e1882),(111,p 0x1cc60a1082)] ?_
  decide +kernel

theorem step84084 : Forces 13 101 10 [1,0,8,6,0,0,4,0,3,9,5,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step40520 : Forces 13 101 9 [1,0,8,6,0,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step84079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84080⟩, True.intro⟩, True.intro⟩, step84081⟩, step84082⟩, True.intro⟩, step84083⟩, True.intro⟩, step84084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84085 : Forces 13 101 10 [1,0,0,6,8,0,4,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step223589 : Forces 13 101 12 [1,9,0,6,8,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223590 : Forces 13 101 12 [1,9,11,6,8,0,4,0,3,0,5,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492a520e4c73143988),(666,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step223591 : Forces 13 101 12 [1,9,0,6,8,11,4,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step223592 : Forces 13 101 12 [1,9,0,6,8,0,4,11,3,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223593 : Forces 13 101 12 [1,9,0,6,8,0,4,0,3,11,5,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145038 : Forces 13 101 11 [1,9,0,6,8,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223590⟩, True.intro⟩, True.intro⟩, step223591⟩, True.intro⟩, step223592⟩, True.intro⟩, step223593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84086 : Forces 13 101 10 [1,9,0,6,8,0,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step145038
  decide +kernel

theorem step84087 : Forces 13 101 10 [1,0,9,6,8,0,4,0,3,0,5,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84088 : Forces 13 101 10 [1,0,0,6,8,9,4,0,3,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x19314932620e31061482894107962882),(1271,p 0x64c52499283894185922082),(169,p 0x3262924c941c38a1082)] ?_
  decide +kernel

theorem step84089 : Forces 13 101 10 [1,0,0,6,8,0,4,9,3,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step84090 : Forces 13 101 10 [1,0,0,6,8,0,4,0,3,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step40521 : Forces 13 101 9 [1,0,0,6,8,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step84085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84086⟩, step84087⟩, True.intro⟩, True.intro⟩, step84088⟩, True.intro⟩, step84089⟩, True.intro⟩, step84090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40522 : Forces 13 101 9 [1,0,0,6,0,8,4,0,3,0,5,2] [] Required := by
  refine priced 10002 [(714,p 0x3262925c941c4a0c3c72906922082),(715,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step40523 : Forces 13 101 9 [1,0,0,6,0,0,4,8,3,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0x326292314818a3934c82907962882),(416,p 0x326292314818a3934472905962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step40524 : Forces 13 101 9 [1,0,0,6,0,0,4,0,3,8,5,2] [] Required := by
  refine priced 10000 [(263,p 0xc9883913c72905922082),(526,p 0x99283913c62905922082),(527,p 0x992838f3c62904922082),(263,p 0x990838f34529048a1082),(789,p 0x890838f2c529038a1082)] ?_
  decide +kernel

theorem step18319 : Forces 13 101 8 [1,0,0,6,0,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40519⟩, step40520⟩, True.intro⟩, step40521⟩, step40522⟩, True.intro⟩, step40523⟩, True.intro⟩, step40524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8476 : Forces 13 101 7 [1,0,0,6,0,0,4,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18319
  decide +kernel

theorem step40525 : Forces 13 101 9 [1,0,0,0,6,0,4,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step145039 : Forces 13 101 11 [1,8,0,0,6,0,4,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223594 : Forces 13 101 12 [1,8,10,0,6,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step317008 : Forces 13 101 13 [1,8,10,11,6,0,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317009 : Forces 13 101 13 [1,8,10,11,6,12,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step317010 : Forces 13 101 13 [1,8,10,11,6,0,4,12,3,0,5,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step317011 : Forces 13 101 13 [1,8,10,11,6,0,4,0,3,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step223595 : Forces 13 101 12 [1,8,10,11,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step317008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317009⟩, True.intro⟩, step317010⟩, True.intro⟩, step317011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317012 : Forces 13 101 13 [1,8,10,0,6,11,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317013 : Forces 13 101 13 [1,8,10,12,6,11,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step317014 : Forces 13 101 13 [1,8,10,0,6,11,4,12,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317015 : Forces 13 101 13 [1,8,10,0,6,11,4,0,3,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step223596 : Forces 13 101 12 [1,8,10,0,6,11,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step317012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317014⟩, True.intro⟩, step317015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223597 : Forces 13 101 12 [1,8,10,0,6,0,4,11,3,0,5,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step223598 : Forces 13 101 12 [1,8,10,0,6,0,4,0,3,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step145040 : Forces 13 101 11 [1,8,10,0,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223595⟩, True.intro⟩, step223596⟩, True.intro⟩, step223597⟩, True.intro⟩, step223598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223599 : Forces 13 101 12 [1,8,0,10,6,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step317016 : Forces 13 101 13 [1,8,11,10,6,0,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step317017 : Forces 13 101 13 [1,8,11,10,6,12,4,0,3,0,5,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step317018 : Forces 13 101 13 [1,8,11,10,6,0,4,12,3,0,5,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step317019 : Forces 13 101 13 [1,8,11,10,6,0,4,0,3,12,5,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step223600 : Forces 13 101 12 [1,8,11,10,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step317016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317017⟩, True.intro⟩, step317018⟩, True.intro⟩, step317019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317020 : Forces 13 101 13 [1,8,0,10,6,11,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317021 : Forces 13 101 13 [1,8,12,10,6,11,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step317022 : Forces 13 101 13 [1,8,0,10,6,11,4,12,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step317023 : Forces 13 101 13 [1,8,0,10,6,11,4,0,3,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step223601 : Forces 13 101 12 [1,8,0,10,6,11,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step317020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317022⟩, True.intro⟩, step317023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223602 : Forces 13 101 12 [1,8,0,10,6,0,4,11,3,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step223603 : Forces 13 101 12 [1,8,0,10,6,0,4,0,3,11,5,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step145041 : Forces 13 101 11 [1,8,0,10,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223600⟩, True.intro⟩, True.intro⟩, step223601⟩, True.intro⟩, step223602⟩, True.intro⟩, step223603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223604 : Forces 13 101 12 [1,8,0,0,6,10,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223605 : Forces 13 101 12 [1,8,11,0,6,10,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step317024 : Forces 13 101 13 [1,8,0,11,6,10,4,0,3,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step317025 : Forces 13 101 13 [1,8,12,11,6,10,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step317026 : Forces 13 101 13 [1,8,0,11,6,10,4,12,3,0,5,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step317027 : Forces 13 101 13 [1,8,0,11,6,10,4,0,3,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step223606 : Forces 13 101 12 [1,8,0,11,6,10,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step317024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step317025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317026⟩, True.intro⟩, step317027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223607 : Forces 13 101 12 [1,8,0,0,6,10,4,11,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step223608 : Forces 13 101 12 [1,8,0,0,6,10,4,0,3,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step145042 : Forces 13 101 11 [1,8,0,0,6,10,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223605⟩, step223606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223607⟩, True.intro⟩, step223608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145043 : Forces 13 101 11 [1,8,0,0,6,0,4,10,3,0,5,2] [] Required := by
  refine priced 50 [(1,p 0x19314918a40a51c992629134518828c2),(4,p 0x19314918a40a51c992628d2c518828c2),(2,p 0x18c61218c6),(2,p 0x18c6)] ?_
  decide +kernel

theorem step145044 : Forces 13 101 11 [1,8,0,0,6,0,4,0,3,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84091 : Forces 13 101 10 [1,8,0,0,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step145039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145040⟩, step145041⟩, True.intro⟩, step145042⟩, True.intro⟩, step145043⟩, True.intro⟩, step145044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40526 : Forces 13 101 9 [1,8,0,0,6,0,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step84091
  decide +kernel

theorem step84092 : Forces 13 101 10 [1,0,8,0,6,0,4,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223609 : Forces 13 101 12 [1,9,8,0,6,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223610 : Forces 13 101 12 [1,9,8,11,6,0,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step223611 : Forces 13 101 12 [1,9,8,0,6,11,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step223612 : Forces 13 101 12 [1,9,8,0,6,0,4,11,3,0,5,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step223613 : Forces 13 101 12 [1,9,8,0,6,0,4,0,3,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step145045 : Forces 13 101 11 [1,9,8,0,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223610⟩, True.intro⟩, step223611⟩, True.intro⟩, step223612⟩, True.intro⟩, step223613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84093 : Forces 13 101 10 [1,9,8,0,6,0,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step145045
  decide +kernel

theorem step84094 : Forces 13 101 10 [1,0,8,9,6,0,4,0,3,0,5,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step145046 : Forces 13 101 11 [1,0,8,0,6,9,4,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145047 : Forces 13 101 11 [1,10,8,0,6,9,4,0,3,0,5,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step145048 : Forces 13 101 11 [1,0,8,10,6,9,4,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145049 : Forces 13 101 11 [1,0,8,0,6,9,4,10,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step145050 : Forces 13 101 11 [1,0,8,0,6,9,4,0,3,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step84095 : Forces 13 101 10 [1,0,8,0,6,9,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step145046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145047⟩, True.intro⟩, step145048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145049⟩, True.intro⟩, step145050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84096 : Forces 13 101 10 [1,0,8,0,6,0,4,9,3,0,5,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84097 : Forces 13 101 10 [1,0,8,0,6,0,4,0,3,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40527 : Forces 13 101 9 [1,0,8,0,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step84092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84093⟩, True.intro⟩, step84094⟩, True.intro⟩, step84095⟩, True.intro⟩, step84096⟩, True.intro⟩, step84097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84098 : Forces 13 101 10 [1,0,0,8,6,0,4,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step223614 : Forces 13 101 12 [1,9,0,8,6,0,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223615 : Forces 13 101 12 [1,9,11,8,6,0,4,0,3,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x32629264a41c99262873103186),(2,p 0x1931492a4a0e4473143988),(1,p 0x1931492a4a0e3c73143188)] ?_
  decide +kernel

theorem step223616 : Forces 13 101 12 [1,9,0,8,6,11,4,0,3,0,5,2] [] Required := by
  refine priced 10001 [(400,p 0xc98a49931071483094144a083c718838c2),(267,p 0x193149264a0e2c418820c2),(533,p 0x193149264a0e24318818c2)] ?_
  decide +kernel

theorem step223617 : Forces 13 101 12 [1,9,0,8,6,0,4,11,3,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223618 : Forces 13 101 12 [1,9,0,8,6,0,4,0,3,11,5,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step145051 : Forces 13 101 11 [1,9,0,8,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223615⟩, True.intro⟩, True.intro⟩, step223616⟩, True.intro⟩, step223617⟩, True.intro⟩, step223618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84099 : Forces 13 101 10 [1,9,0,8,6,0,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step145051
  decide +kernel

theorem step84100 : Forces 13 101 10 [1,0,9,8,6,0,4,0,3,0,5,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84101 : Forces 13 101 10 [1,0,0,8,6,9,4,0,3,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x19314932620e31061482894107962882),(1271,p 0x64c52499283894185922082),(169,p 0x3262924c941c38a1082)] ?_
  decide +kernel

theorem step84102 : Forces 13 101 10 [1,0,0,8,6,0,4,9,3,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step84103 : Forces 13 101 10 [1,0,0,8,6,0,4,0,3,9,5,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step40528 : Forces 13 101 9 [1,0,0,8,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step84098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84099⟩, step84100⟩, True.intro⟩, True.intro⟩, step84101⟩, True.intro⟩, step84102⟩, True.intro⟩, step84103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84104 : Forces 13 101 10 [1,0,0,0,6,8,4,0,3,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step223619 : Forces 13 101 12 [1,9,0,0,6,8,4,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386453 : Forces 13 101 14 [1,9,11,0,6,8,4,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386454 : Forces 13 101 14 [1,9,11,13,6,8,4,0,3,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step386455 : Forces 13 101 14 [1,9,11,0,6,8,4,13,3,0,5,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step386456 : Forces 13 101 14 [1,9,11,0,6,8,4,0,3,13,5,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step317028 : Forces 13 101 13 [1,9,11,0,6,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386455⟩, True.intro⟩, step386456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223620 : Forces 13 101 12 [1,9,11,0,6,8,4,0,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step317028
  decide +kernel

theorem step223621 : Forces 13 101 12 [1,9,0,11,6,8,4,0,3,0,5,2] [] Required := by
  refine priced 10001 [(400,p 0xc98a49931071483094144a083c718838c2),(267,p 0x193149264a0e2c418820c2),(533,p 0x193149264a0e24318818c2)] ?_
  decide +kernel

theorem step223622 : Forces 13 101 12 [1,9,0,0,6,8,4,11,3,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223623 : Forces 13 101 12 [1,9,0,0,6,8,4,0,3,11,5,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step145052 : Forces 13 101 11 [1,9,0,0,6,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223620⟩, step223621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223622⟩, True.intro⟩, step223623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84105 : Forces 13 101 10 [1,9,0,0,6,8,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step145052
  decide +kernel

theorem step145053 : Forces 13 101 11 [1,0,9,0,6,8,4,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step386457 : Forces 13 101 14 [1,10,9,0,6,8,4,0,3,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386458 : Forces 13 101 14 [1,10,9,13,6,8,4,0,3,0,5,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step386459 : Forces 13 101 14 [1,10,9,0,6,8,4,13,3,0,5,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step386460 : Forces 13 101 14 [1,10,9,0,6,8,4,0,3,13,5,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step317029 : Forces 13 101 13 [1,10,9,0,6,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step386457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386459⟩, True.intro⟩, step386460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223624 : Forces 13 101 12 [1,10,9,0,6,8,4,0,3,0,5,2] [] Required := by
  refine advance 5 7 ?_ step317029
  decide +kernel

theorem step145054 : Forces 13 101 11 [1,10,9,0,6,8,4,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step223624
  decide +kernel

theorem step145055 : Forces 13 101 11 [1,0,9,10,6,8,4,0,3,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145056 : Forces 13 101 11 [1,0,9,0,6,8,4,10,3,0,5,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step145057 : Forces 13 101 11 [1,0,9,0,6,8,4,0,3,10,5,2] [] Required := by
  refine collision 4 7 8 11 18 ?_
  decide +kernel

theorem step84106 : Forces 13 101 10 [1,0,9,0,6,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step145053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145054⟩, True.intro⟩, step145055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145056⟩, True.intro⟩, step145057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84107 : Forces 13 101 10 [1,0,0,9,6,8,4,0,3,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x19314932620e31061482894107962882),(1271,p 0x64c52499283894185922082),(169,p 0x3262924c941c38a1082)] ?_
  decide +kernel

theorem step84108 : Forces 13 101 10 [1,0,0,0,6,8,4,9,3,0,5,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step84109 : Forces 13 101 10 [1,0,0,0,6,8,4,0,3,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step40529 : Forces 13 101 9 [1,0,0,0,6,8,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step84104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84105⟩, step84106⟩, step84107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84108⟩, True.intro⟩, step84109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40530 : Forces 13 101 9 [1,0,0,0,6,0,4,8,3,0,5,2] [] Required := by
  refine priced 9997 [(156,p 0x326292314818a39524c5227962882),(157,p 0x326292314818a39324c5227962882),(156,p 0x326292314818a39324c51e5962882),(312,p 0x19314918a41320c51e5962882),(156,p 0x19314918a41320c51e5922082)] ?_
  decide +kernel

theorem step40531 : Forces 13 101 9 [1,0,0,0,6,0,4,0,3,8,5,2] [] Required := by
  refine priced 10000 [(307,p 0xc96839324c51e7962882),(175,p 0xb9483911cc51e7962882),(44,p 0x990838f1cc51e58e1882),(1492,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step18320 : Forces 13 101 8 [1,0,0,0,6,0,4,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40526⟩, step40527⟩, step40528⟩, True.intro⟩, step40529⟩, True.intro⟩, step40530⟩, True.intro⟩, step40531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8477 : Forces 13 101 7 [1,0,0,0,6,0,4,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18320
  decide +kernel

end Pure13L101
