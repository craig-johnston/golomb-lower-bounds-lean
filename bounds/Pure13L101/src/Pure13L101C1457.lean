import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40554 : Forces 13 101 9 [1,0,5,0,0,0,7,0,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step145121 : Forces 13 101 11 [1,8,5,0,0,0,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step145122 : Forces 13 101 11 [1,8,5,10,0,0,7,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c52499283913c52902946),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step223692 : Forces 13 101 12 [1,8,5,0,10,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223693 : Forces 13 101 12 [1,8,5,11,10,0,7,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e4473143188),(556,p 0xc98a49325071e398a),(1111,p 0x9420318c)] ?_
  decide +kernel

theorem step317081 : Forces 13 101 13 [1,8,5,0,10,11,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440798 : Forces 13 101 16 [1,8,5,12,10,11,7,0,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440799 : Forces 13 101 16 [1,8,5,12,10,11,7,15,3,0,4,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step440800 : Forces 13 101 16 [1,8,5,12,10,11,7,0,3,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step423490 : Forces 13 101 15 [1,8,5,12,10,11,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step440798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440799⟩, True.intro⟩, step440800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386481 : Forces 13 101 14 [1,8,5,12,10,11,7,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step423490
  decide +kernel

theorem step317082 : Forces 13 101 13 [1,8,5,12,10,11,7,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step386481
  decide +kernel

theorem step448008 : Forces 13 101 17 [1,8,5,0,10,11,7,12,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448009 : Forces 13 101 17 [1,8,5,16,10,11,7,12,3,0,4,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step448010 : Forces 13 101 17 [1,8,5,0,10,11,7,12,3,16,4,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step440801 : Forces 13 101 16 [1,8,5,0,10,11,7,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step448008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423491 : Forces 13 101 15 [1,8,5,0,10,11,7,12,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440801
  decide +kernel

theorem step386482 : Forces 13 101 14 [1,8,5,0,10,11,7,12,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step423491
  decide +kernel

theorem step317083 : Forces 13 101 13 [1,8,5,0,10,11,7,12,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step386482
  decide +kernel

theorem step317084 : Forces 13 101 13 [1,8,5,0,10,11,7,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223694 : Forces 13 101 12 [1,8,5,0,10,11,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317083⟩, True.intro⟩, step317084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223695 : Forces 13 101 12 [1,8,5,0,10,0,7,11,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223696 : Forces 13 101 12 [1,8,5,0,10,0,7,0,3,11,4,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step145123 : Forces 13 101 11 [1,8,5,0,10,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223693⟩, True.intro⟩, step223694⟩, True.intro⟩, step223695⟩, True.intro⟩, step223696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223697 : Forces 13 101 12 [1,8,5,0,0,10,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step317085 : Forces 13 101 13 [1,8,5,11,0,10,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step440802 : Forces 13 101 16 [1,8,5,11,12,10,7,0,3,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440803 : Forces 13 101 16 [1,8,5,11,12,10,7,15,3,0,4,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step440804 : Forces 13 101 16 [1,8,5,11,12,10,7,0,3,15,4,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step423492 : Forces 13 101 15 [1,8,5,11,12,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step440802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440803⟩, True.intro⟩, step440804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386483 : Forces 13 101 14 [1,8,5,11,12,10,7,0,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step423492
  decide +kernel

theorem step317086 : Forces 13 101 13 [1,8,5,11,12,10,7,0,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step386483
  decide +kernel

theorem step317087 : Forces 13 101 13 [1,8,5,11,0,10,7,12,3,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step317088 : Forces 13 101 13 [1,8,5,11,0,10,7,0,3,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step223698 : Forces 13 101 12 [1,8,5,11,0,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317086⟩, True.intro⟩, True.intro⟩, step317087⟩, True.intro⟩, step317088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step317089 : Forces 13 101 13 [1,8,5,0,11,10,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317090 : Forces 13 101 13 [1,8,5,12,11,10,7,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step448011 : Forces 13 101 17 [1,8,5,0,11,10,7,12,3,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448012 : Forces 13 101 17 [1,8,5,16,11,10,7,12,3,0,4,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step448013 : Forces 13 101 17 [1,8,5,0,11,10,7,12,3,16,4,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step440805 : Forces 13 101 16 [1,8,5,0,11,10,7,12,3,0,4,2] [] Required := by
  refine splitGap ?_ step448011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423493 : Forces 13 101 15 [1,8,5,0,11,10,7,12,3,0,4,2] [] Required := by
  refine advance 7 9 ?_ step440805
  decide +kernel

theorem step386484 : Forces 13 101 14 [1,8,5,0,11,10,7,12,3,0,4,2] [] Required := by
  refine advance 0 3 ?_ step423493
  decide +kernel

theorem step317091 : Forces 13 101 13 [1,8,5,0,11,10,7,12,3,0,4,2] [] Required := by
  refine advance 1 3 ?_ step386484
  decide +kernel

theorem step317092 : Forces 13 101 13 [1,8,5,0,11,10,7,0,3,12,4,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step223699 : Forces 13 101 12 [1,8,5,0,11,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317091⟩, True.intro⟩, step317092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223700 : Forces 13 101 12 [1,8,5,0,0,10,7,11,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223701 : Forces 13 101 12 [1,8,5,0,0,10,7,0,3,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step145124 : Forces 13 101 11 [1,8,5,0,0,10,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223698⟩, step223699⟩, True.intro⟩, True.intro⟩, step223700⟩, True.intro⟩, step223701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145125 : Forces 13 101 11 [1,8,5,0,0,0,7,10,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step145126 : Forces 13 101 11 [1,8,5,0,0,0,7,0,3,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step84156 : Forces 13 101 10 [1,8,5,0,0,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145122⟩, step145123⟩, step145124⟩, True.intro⟩, step145125⟩, True.intro⟩, step145126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40555 : Forces 13 101 9 [1,8,5,0,0,0,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step84156
  decide +kernel

theorem step84157 : Forces 13 101 10 [1,0,5,8,0,0,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step84158 : Forces 13 101 10 [1,9,5,8,0,0,7,0,3,0,4,2] [] Required := by
  refine priced 10002 [(270,p 0x1931492a4a0e4cf18a40c51852882942),(811,p 0x64c52499283933c62902946),(541,p 0x64c524992838f3452902946),(540,p 0x25081a294a)] ?_
  decide +kernel

theorem step84159 : Forces 13 101 10 [1,0,5,8,9,0,7,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step84160 : Forces 13 101 10 [1,0,5,8,0,9,7,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step84161 : Forces 13 101 10 [1,0,5,8,0,0,7,9,3,0,4,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a40a51c9a2394818a3162882),(476,p 0x64c52499a294814a3122082),(239,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step84162 : Forces 13 101 10 [1,0,5,8,0,0,7,0,3,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step40556 : Forces 13 101 9 [1,0,5,8,0,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84158⟩, True.intro⟩, True.intro⟩, step84159⟩, step84160⟩, True.intro⟩, step84161⟩, True.intro⟩, step84162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84163 : Forces 13 101 10 [1,0,5,0,8,0,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223702 : Forces 13 101 12 [1,9,5,0,8,0,7,0,3,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223703 : Forces 13 101 12 [1,9,5,11,8,0,7,0,3,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step317093 : Forces 13 101 13 [1,9,5,0,8,11,7,0,3,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step317094 : Forces 13 101 13 [1,9,5,12,8,11,7,0,3,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step317095 : Forces 13 101 13 [1,9,5,0,8,11,7,12,3,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step317096 : Forces 13 101 13 [1,9,5,0,8,11,7,0,3,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step223704 : Forces 13 101 12 [1,9,5,0,8,11,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step317093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step317094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step317095⟩, True.intro⟩, step317096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223705 : Forces 13 101 12 [1,9,5,0,8,0,7,11,3,0,4,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223706 : Forces 13 101 12 [1,9,5,0,8,0,7,0,3,11,4,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step145127 : Forces 13 101 11 [1,9,5,0,8,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step223702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223703⟩, True.intro⟩, step223704⟩, True.intro⟩, step223705⟩, True.intro⟩, step223706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84164 : Forces 13 101 10 [1,9,5,0,8,0,7,0,3,0,4,2] [] Required := by
  refine advance 0 2 ?_ step145127
  decide +kernel

theorem step84165 : Forces 13 101 10 [1,0,5,9,8,0,7,0,3,0,4,2] [] Required := by
  refine priced 10005 [(313,p 0x19314932620e4c931439881cc3162882),(625,p 0xc98a495250726398a1cc4162882),(312,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step145128 : Forces 13 101 11 [1,0,5,0,8,9,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145129 : Forces 13 101 11 [1,10,5,0,8,9,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step145130 : Forces 13 101 11 [1,0,5,10,8,9,7,0,3,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step145131 : Forces 13 101 11 [1,0,5,0,8,9,7,10,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145132 : Forces 13 101 11 [1,0,5,0,8,9,7,0,3,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step84166 : Forces 13 101 10 [1,0,5,0,8,9,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145129⟩, True.intro⟩, step145130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145131⟩, True.intro⟩, step145132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84167 : Forces 13 101 10 [1,0,5,0,8,0,7,9,3,0,4,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84168 : Forces 13 101 10 [1,0,5,0,8,0,7,0,3,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40557 : Forces 13 101 9 [1,0,5,0,8,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84164⟩, True.intro⟩, step84165⟩, True.intro⟩, step84166⟩, True.intro⟩, step84167⟩, True.intro⟩, step84168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84169 : Forces 13 101 10 [1,0,5,0,0,8,7,0,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step84170 : Forces 13 101 10 [1,9,5,0,0,8,7,0,3,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step84171 : Forces 13 101 10 [1,0,5,9,0,8,7,0,3,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step145133 : Forces 13 101 11 [1,0,5,0,9,8,7,0,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step145134 : Forces 13 101 11 [1,10,5,0,9,8,7,0,3,0,4,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step145135 : Forces 13 101 11 [1,0,5,10,9,8,7,0,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step145136 : Forces 13 101 11 [1,0,5,0,9,8,7,10,3,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step145137 : Forces 13 101 11 [1,0,5,0,9,8,7,0,3,10,4,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step84172 : Forces 13 101 10 [1,0,5,0,9,8,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step145133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145134⟩, True.intro⟩, step145135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145136⟩, True.intro⟩, step145137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145138 : Forces 13 101 11 [1,0,5,0,0,8,7,9,3,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step145139 : Forces 13 101 11 [1,10,5,0,0,8,7,9,3,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step145140 : Forces 13 101 11 [1,0,5,10,0,8,7,9,3,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step145141 : Forces 13 101 11 [1,0,5,0,10,8,7,9,3,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x326292314814a38f1883162882),(333,p 0x326292314814a38d1883122082)] ?_
  decide +kernel

theorem step145142 : Forces 13 101 11 [1,0,5,0,0,8,7,9,3,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step84173 : Forces 13 101 10 [1,0,5,0,0,8,7,9,3,0,4,2] [] Required := by
  refine splitGap ?_ step145138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step145139⟩, True.intro⟩, step145140⟩, step145141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84174 : Forces 13 101 10 [1,0,5,0,0,8,7,0,3,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step40558 : Forces 13 101 9 [1,0,5,0,0,8,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step84169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84170⟩, True.intro⟩, step84171⟩, step84172⟩, True.intro⟩, True.intro⟩, step84173⟩, True.intro⟩, step84174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40559 : Forces 13 101 9 [1,0,5,0,0,0,7,8,3,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x326292314818a3934cf1883162882),(1,p 0x14a50f2c910830e1882)] ?_
  decide +kernel

theorem step40560 : Forces 13 101 9 [1,0,5,0,0,0,7,0,3,8,4,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step18327 : Forces 13 101 8 [1,0,5,0,0,0,7,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step40554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40555⟩, True.intro⟩, step40556⟩, step40557⟩, step40558⟩, True.intro⟩, step40559⟩, True.intro⟩, step40560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40561 : Forces 13 101 9 [1,0,5,0,0,0,0,7,3,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step40562 : Forces 13 101 9 [1,8,5,0,0,0,0,7,3,0,4,2] [] Required := by
  refine priced 10002 [(556,p 0x32629231482699e68c41852082902),(555,p 0x32629231482699e58a41842082102),(556,p 0x79a5922106),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step40563 : Forces 13 101 9 [1,0,5,8,0,0,0,7,3,0,4,2] [] Required := by
  refine priced 20 [(2,p 0x32629231482a9a2314818a3162882),(1,p 0x1118c60e1882)] ?_
  decide +kernel

theorem step40564 : Forces 13 101 9 [1,0,5,0,8,0,0,7,3,0,4,2] [] Required := by
  refine priced 4999 [(145,p 0x326292314832992628f1883162882),(290,p 0x326292314826990628d1883162882),(72,p 0x32629231482698e628d1483122082),(290,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step84175 : Forces 13 101 10 [1,0,5,0,0,8,0,7,3,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step84176 : Forces 13 101 10 [1,9,5,0,0,8,0,7,3,0,4,2] [] Required := by
  refine collision 0 2 7 9 10 ?_
  decide +kernel

theorem step84177 : Forces 13 101 10 [1,0,5,9,0,8,0,7,3,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e622394818a3162882),(555,p 0x19314918a41324e61e314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step84178 : Forces 13 101 10 [1,0,5,0,9,8,0,7,3,0,4,2] [] Required := by
  refine priced 28 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41324e612728d1883162882),(1,p 0x19314918a41324e612728d1883122082)] ?_
  decide +kernel

theorem step84179 : Forces 13 101 10 [1,0,5,0,0,8,9,7,3,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0xc98a48c520528e4cd1883122082),(555,p 0x64c52452903cd1483122082),(556,p 0x529434910830e1882),(277,p 0x34910830e1882)] ?_
  decide +kernel

theorem step84180 : Forces 13 101 10 [1,0,5,0,0,8,0,7,3,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step40565 : Forces 13 101 9 [1,0,5,0,0,8,0,7,3,0,4,2] [] Required := by
  refine splitGap ?_ step84175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84176⟩, True.intro⟩, step84177⟩, step84178⟩, True.intro⟩, step84179⟩, True.intro⟩, True.intro⟩, step84180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40566 : Forces 13 101 9 [1,0,5,0,0,0,8,7,3,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x326292314818a3934cf1883162882),(1,p 0x14a50f2c910830e1882)] ?_
  decide +kernel

theorem step40567 : Forces 13 101 9 [1,0,5,0,0,0,0,7,3,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step18328 : Forces 13 101 8 [1,0,5,0,0,0,0,7,3,0,4,2] [] Required := by
  refine splitGap ?_ step40561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40562⟩, True.intro⟩, step40563⟩, step40564⟩, step40565⟩, step40566⟩, True.intro⟩, True.intro⟩, step40567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18329 : Forces 13 101 8 [1,0,5,0,0,0,0,0,3,7,4,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step18330 : Forces 13 101 8 [1,0,0,5,0,0,0,0,3,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

end Pure13L101
