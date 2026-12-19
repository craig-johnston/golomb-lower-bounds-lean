import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30206 : Forces 13 101 9 [1,0,5,0,7,0,0,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step118082 : Forces 13 101 11 [1,8,5,0,7,0,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step118083 : Forces 13 101 11 [1,8,5,10,7,0,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step188230 : Forces 13 101 12 [1,8,5,0,7,10,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188231 : Forces 13 101 12 [1,8,5,11,7,10,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step275987 : Forces 13 101 13 [1,8,5,0,7,10,11,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275988 : Forces 13 101 13 [1,8,5,12,7,10,11,0,3,0,2,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step445443 : Forces 13 101 17 [1,8,5,0,7,10,11,12,3,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445444 : Forces 13 101 17 [1,8,5,16,7,10,11,12,3,0,2,4] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step445445 : Forces 13 101 17 [1,8,5,0,7,10,11,12,3,16,2,4] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step434849 : Forces 13 101 16 [1,8,5,0,7,10,11,12,3,0,2,4] [] Required := by
  refine splitGap ?_ step445443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445444⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410170 : Forces 13 101 15 [1,8,5,0,7,10,11,12,3,0,2,4] [] Required := by
  refine advance 7 9 ?_ step434849
  decide +kernel

theorem step361479 : Forces 13 101 14 [1,8,5,0,7,10,11,12,3,0,2,4] [] Required := by
  refine advance 0 3 ?_ step410170
  decide +kernel

theorem step275989 : Forces 13 101 13 [1,8,5,0,7,10,11,12,3,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361479
  decide +kernel

theorem step275990 : Forces 13 101 13 [1,8,5,0,7,10,11,0,3,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step188232 : Forces 13 101 12 [1,8,5,0,7,10,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step275987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275989⟩, True.intro⟩, step275990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188233 : Forces 13 101 12 [1,8,5,0,7,10,0,11,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step188234 : Forces 13 101 12 [1,8,5,0,7,10,0,0,3,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step118084 : Forces 13 101 11 [1,8,5,0,7,10,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188231⟩, True.intro⟩, True.intro⟩, step188232⟩, step188233⟩, True.intro⟩, step188234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188235 : Forces 13 101 12 [1,8,5,0,7,0,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188236 : Forces 13 101 12 [1,8,5,11,7,0,10,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275991 : Forces 13 101 13 [1,8,5,0,7,11,10,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275992 : Forces 13 101 13 [1,8,5,12,7,11,10,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step445446 : Forces 13 101 17 [1,8,5,0,7,11,10,12,3,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445447 : Forces 13 101 17 [1,8,5,16,7,11,10,12,3,0,2,4] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step445448 : Forces 13 101 17 [1,8,5,0,7,11,10,12,3,16,2,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step434850 : Forces 13 101 16 [1,8,5,0,7,11,10,12,3,0,2,4] [] Required := by
  refine splitGap ?_ step445446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410171 : Forces 13 101 15 [1,8,5,0,7,11,10,12,3,0,2,4] [] Required := by
  refine advance 7 9 ?_ step434850
  decide +kernel

theorem step361480 : Forces 13 101 14 [1,8,5,0,7,11,10,12,3,0,2,4] [] Required := by
  refine advance 0 3 ?_ step410171
  decide +kernel

theorem step275993 : Forces 13 101 13 [1,8,5,0,7,11,10,12,3,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361480
  decide +kernel

theorem step275994 : Forces 13 101 13 [1,8,5,0,7,11,10,0,3,12,2,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step188237 : Forces 13 101 12 [1,8,5,0,7,11,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step275991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275993⟩, True.intro⟩, step275994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188238 : Forces 13 101 12 [1,8,5,0,7,0,10,11,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step188239 : Forces 13 101 12 [1,8,5,0,7,0,10,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118085 : Forces 13 101 11 [1,8,5,0,7,0,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188236⟩, True.intro⟩, step188237⟩, True.intro⟩, step188238⟩, True.intro⟩, step188239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118086 : Forces 13 101 11 [1,8,5,0,7,0,0,10,3,0,2,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step118087 : Forces 13 101 11 [1,8,5,0,7,0,0,0,3,10,2,4] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step64004 : Forces 13 101 10 [1,8,5,0,7,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118083⟩, True.intro⟩, step118084⟩, step118085⟩, step118086⟩, True.intro⟩, step118087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30207 : Forces 13 101 9 [1,8,5,0,7,0,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64004
  decide +kernel

theorem step30208 : Forces 13 101 9 [1,0,5,8,7,0,0,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step64005 : Forces 13 101 10 [1,0,5,0,7,8,0,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step64006 : Forces 13 101 10 [1,9,5,0,7,8,0,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step64007 : Forces 13 101 10 [1,0,5,9,7,8,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step118088 : Forces 13 101 11 [1,0,5,0,7,8,9,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118089 : Forces 13 101 11 [1,10,5,0,7,8,9,0,3,0,2,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118090 : Forces 13 101 11 [1,0,5,10,7,8,9,0,3,0,2,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step118091 : Forces 13 101 11 [1,0,5,0,7,8,9,10,3,0,2,4] [] Required := by
  refine priced 10001 [(143,p 0x326292314816a38f18831a3082),(286,p 0x19314918a40f18831a3082),(142,p 0x19314918a40f1883162882),(572,p 0x19314916a40d14830e1882)] ?_
  decide +kernel

theorem step118092 : Forces 13 101 11 [1,0,5,0,7,8,9,0,3,10,2,4] [] Required := by
  refine collision 4 6 8 11 15 ?_
  decide +kernel

theorem step64008 : Forces 13 101 10 [1,0,5,0,7,8,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118089⟩, True.intro⟩, step118090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118091⟩, True.intro⟩, step118092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64009 : Forces 13 101 10 [1,0,5,0,7,8,0,9,3,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step64010 : Forces 13 101 10 [1,0,5,0,7,8,0,0,3,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step30209 : Forces 13 101 9 [1,0,5,0,7,8,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64006⟩, True.intro⟩, step64007⟩, True.intro⟩, True.intro⟩, step64008⟩, step64009⟩, True.intro⟩, step64010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64011 : Forces 13 101 10 [1,0,5,0,7,0,8,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188240 : Forces 13 101 12 [1,9,5,0,7,0,8,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188241 : Forces 13 101 12 [1,9,5,11,7,0,8,0,3,0,2,4] [] Required := by
  refine priced 40 [(2,p 0x32629264b41c99262873103986),(2,p 0x193149264a0e4473143188),(1,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step275995 : Forces 13 101 13 [1,9,5,0,7,11,8,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275996 : Forces 13 101 13 [1,9,5,12,7,11,8,0,3,0,2,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step275997 : Forces 13 101 13 [1,9,5,0,7,11,8,12,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step275998 : Forces 13 101 13 [1,9,5,0,7,11,8,0,3,12,2,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step188242 : Forces 13 101 12 [1,9,5,0,7,11,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step275995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275997⟩, True.intro⟩, step275998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188243 : Forces 13 101 12 [1,9,5,0,7,0,8,11,3,0,2,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step188244 : Forces 13 101 12 [1,9,5,0,7,0,8,0,3,11,2,4] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step118093 : Forces 13 101 11 [1,9,5,0,7,0,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188241⟩, True.intro⟩, step188242⟩, True.intro⟩, step188243⟩, True.intro⟩, step188244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64012 : Forces 13 101 10 [1,9,5,0,7,0,8,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118093
  decide +kernel

theorem step64013 : Forces 13 101 10 [1,0,5,9,7,0,8,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step118094 : Forces 13 101 11 [1,0,5,0,7,9,8,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118095 : Forces 13 101 11 [1,10,5,0,7,9,8,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step118096 : Forces 13 101 11 [1,0,5,10,7,9,8,0,3,0,2,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step118097 : Forces 13 101 11 [1,0,5,0,7,9,8,10,3,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step118098 : Forces 13 101 11 [1,0,5,0,7,9,8,0,3,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step64014 : Forces 13 101 10 [1,0,5,0,7,9,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118095⟩, True.intro⟩, step118096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118097⟩, True.intro⟩, step118098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64015 : Forces 13 101 10 [1,0,5,0,7,0,8,9,3,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step64016 : Forces 13 101 10 [1,0,5,0,7,0,8,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f1483162882),(1,p 0x4c941c88e628d1083122082),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step30210 : Forces 13 101 9 [1,0,5,0,7,0,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64012⟩, True.intro⟩, step64013⟩, True.intro⟩, step64014⟩, True.intro⟩, step64015⟩, True.intro⟩, step64016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30211 : Forces 13 101 9 [1,0,5,0,7,0,0,8,3,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step30212 : Forces 13 101 9 [1,0,5,0,7,0,0,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xca6990628f1483162882),(1,p 0x9a688e628d1083122082),(1,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step13912 : Forces 13 101 8 [1,0,5,0,7,0,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30207⟩, True.intro⟩, step30208⟩, True.intro⟩, step30209⟩, step30210⟩, step30211⟩, True.intro⟩, step30212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30213 : Forces 13 101 9 [1,0,5,0,0,7,0,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step118099 : Forces 13 101 11 [1,8,5,0,0,7,0,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step118100 : Forces 13 101 11 [1,8,5,10,0,7,0,0,3,0,2,4] [] Required := by
  refine priced 10002 [(714,p 0x1931492e992730f18a40c51852882942),(715,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step188245 : Forces 13 101 12 [1,8,5,0,10,7,0,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step188246 : Forces 13 101 12 [1,8,5,11,10,7,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step275999 : Forces 13 101 13 [1,8,5,0,10,7,11,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276000 : Forces 13 101 13 [1,8,5,12,10,7,11,0,3,0,2,4] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step445449 : Forces 13 101 17 [1,8,5,0,10,7,11,12,3,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445450 : Forces 13 101 17 [1,8,5,16,10,7,11,12,3,0,2,4] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step445451 : Forces 13 101 17 [1,8,5,0,10,7,11,12,3,16,2,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step434851 : Forces 13 101 16 [1,8,5,0,10,7,11,12,3,0,2,4] [] Required := by
  refine splitGap ?_ step445449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410172 : Forces 13 101 15 [1,8,5,0,10,7,11,12,3,0,2,4] [] Required := by
  refine advance 7 9 ?_ step434851
  decide +kernel

theorem step361481 : Forces 13 101 14 [1,8,5,0,10,7,11,12,3,0,2,4] [] Required := by
  refine advance 0 3 ?_ step410172
  decide +kernel

theorem step276001 : Forces 13 101 13 [1,8,5,0,10,7,11,12,3,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361481
  decide +kernel

theorem step276002 : Forces 13 101 13 [1,8,5,0,10,7,11,0,3,12,2,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step188247 : Forces 13 101 12 [1,8,5,0,10,7,11,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step275999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276001⟩, True.intro⟩, step276002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188248 : Forces 13 101 12 [1,8,5,0,10,7,0,11,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step188249 : Forces 13 101 12 [1,8,5,0,10,7,0,0,3,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step118101 : Forces 13 101 11 [1,8,5,0,10,7,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188246⟩, True.intro⟩, True.intro⟩, step188247⟩, step188248⟩, True.intro⟩, step188249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188250 : Forces 13 101 12 [1,8,5,0,0,7,10,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step188251 : Forces 13 101 12 [1,8,5,11,0,7,10,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step276003 : Forces 13 101 13 [1,8,5,0,11,7,10,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276004 : Forces 13 101 13 [1,8,5,12,11,7,10,0,3,0,2,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step445452 : Forces 13 101 17 [1,8,5,0,11,7,10,12,3,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445453 : Forces 13 101 17 [1,8,5,16,11,7,10,12,3,0,2,4] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step445454 : Forces 13 101 17 [1,8,5,0,11,7,10,12,3,16,2,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step434852 : Forces 13 101 16 [1,8,5,0,11,7,10,12,3,0,2,4] [] Required := by
  refine splitGap ?_ step445452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410173 : Forces 13 101 15 [1,8,5,0,11,7,10,12,3,0,2,4] [] Required := by
  refine advance 7 9 ?_ step434852
  decide +kernel

theorem step361482 : Forces 13 101 14 [1,8,5,0,11,7,10,12,3,0,2,4] [] Required := by
  refine advance 0 3 ?_ step410173
  decide +kernel

theorem step276005 : Forces 13 101 13 [1,8,5,0,11,7,10,12,3,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361482
  decide +kernel

theorem step276006 : Forces 13 101 13 [1,8,5,0,11,7,10,0,3,12,2,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step188252 : Forces 13 101 12 [1,8,5,0,11,7,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276005⟩, True.intro⟩, step276006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188253 : Forces 13 101 12 [1,8,5,0,0,7,10,11,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step188254 : Forces 13 101 12 [1,8,5,0,0,7,10,0,3,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step118102 : Forces 13 101 11 [1,8,5,0,0,7,10,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188251⟩, step188252⟩, True.intro⟩, True.intro⟩, step188253⟩, True.intro⟩, step188254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118103 : Forces 13 101 11 [1,8,5,0,0,7,0,10,3,0,2,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step118104 : Forces 13 101 11 [1,8,5,0,0,7,0,0,3,10,2,4] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step64017 : Forces 13 101 10 [1,8,5,0,0,7,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118100⟩, step118101⟩, True.intro⟩, step118102⟩, step118103⟩, True.intro⟩, step118104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30214 : Forces 13 101 9 [1,8,5,0,0,7,0,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64017
  decide +kernel

theorem step30215 : Forces 13 101 9 [1,0,5,8,0,7,0,0,3,0,2,4] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step64018 : Forces 13 101 10 [1,0,5,0,8,7,0,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step64019 : Forces 13 101 10 [1,9,5,0,8,7,0,0,3,0,2,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step64020 : Forces 13 101 10 [1,0,5,9,8,7,0,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step118105 : Forces 13 101 11 [1,0,5,0,8,7,9,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118106 : Forces 13 101 11 [1,10,5,0,8,7,9,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step118107 : Forces 13 101 11 [1,0,5,10,8,7,9,0,3,0,2,4] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step118108 : Forces 13 101 11 [1,0,5,0,8,7,9,10,3,0,2,4] [] Required := by
  refine priced 10001 [(143,p 0x326292314816a38f18831a3082),(286,p 0x19314918a40f18831a3082),(142,p 0x19314918a40f1883162882),(572,p 0x19314916a40d14830e1882)] ?_
  decide +kernel

theorem step118109 : Forces 13 101 11 [1,0,5,0,8,7,9,0,3,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step64021 : Forces 13 101 10 [1,0,5,0,8,7,9,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118106⟩, True.intro⟩, step118107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118108⟩, True.intro⟩, step118109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64022 : Forces 13 101 10 [1,0,5,0,8,7,0,9,3,0,2,4] [] Required := by
  refine priced 10001 [(159,p 0x19314918a41324e61272911c831a3082),(952,p 0x19314918a41324e610728d1883122082),(238,p 0xf1ce60a1082)] ?_
  decide +kernel

theorem step64023 : Forces 13 101 10 [1,0,5,0,8,7,0,0,3,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step30216 : Forces 13 101 9 [1,0,5,0,8,7,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64019⟩, True.intro⟩, step64020⟩, True.intro⟩, True.intro⟩, step64021⟩, step64022⟩, True.intro⟩, step64023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64024 : Forces 13 101 10 [1,0,5,0,0,7,8,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step64025 : Forces 13 101 10 [1,9,5,0,0,7,8,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step64026 : Forces 13 101 10 [1,0,5,9,0,7,8,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step118110 : Forces 13 101 11 [1,0,5,0,9,7,8,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118111 : Forces 13 101 11 [1,10,5,0,9,7,8,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step118112 : Forces 13 101 11 [1,0,5,10,9,7,8,0,3,0,2,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step118113 : Forces 13 101 11 [1,0,5,0,9,7,8,10,3,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step118114 : Forces 13 101 11 [1,0,5,0,9,7,8,0,3,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step64027 : Forces 13 101 10 [1,0,5,0,9,7,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118111⟩, True.intro⟩, step118112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118113⟩, True.intro⟩, step118114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64028 : Forces 13 101 10 [1,0,5,0,0,7,8,9,3,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step64029 : Forces 13 101 10 [1,0,5,0,0,7,8,0,3,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step30217 : Forces 13 101 9 [1,0,5,0,0,7,8,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64025⟩, True.intro⟩, step64026⟩, step64027⟩, True.intro⟩, True.intro⟩, step64028⟩, True.intro⟩, step64029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30218 : Forces 13 101 9 [1,0,5,0,0,7,0,8,3,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc44d1883122082)] ?_
  decide +kernel

theorem step30219 : Forces 13 101 9 [1,0,5,0,0,7,0,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f1483162882),(1,p 0x9a641cc3cd1083122082),(1,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step13913 : Forces 13 101 8 [1,0,5,0,0,7,0,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30214⟩, True.intro⟩, step30215⟩, step30216⟩, True.intro⟩, step30217⟩, step30218⟩, True.intro⟩, step30219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30220 : Forces 13 101 9 [1,0,5,0,0,0,7,0,3,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step118115 : Forces 13 101 11 [1,8,5,0,0,0,7,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step118116 : Forces 13 101 11 [1,8,5,10,0,0,7,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x64c52499283913c62902946)] ?_
  decide +kernel

theorem step188255 : Forces 13 101 12 [1,8,5,0,10,0,7,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188256 : Forces 13 101 12 [1,8,5,11,10,0,7,0,3,0,2,4] [] Required := by
  refine priced 40 [(2,p 0x32629264b41c99262873103986),(2,p 0x193149264a0e4473143188),(1,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step276007 : Forces 13 101 13 [1,8,5,0,10,11,7,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276008 : Forces 13 101 13 [1,8,5,12,10,11,7,0,3,0,2,4] [] Required := by
  refine priced 10002 [(417,p 0x64c5249928389418420a),(1250,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step445455 : Forces 13 101 17 [1,8,5,0,10,11,7,12,3,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445456 : Forces 13 101 17 [1,8,5,16,10,11,7,12,3,0,2,4] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step445457 : Forces 13 101 17 [1,8,5,0,10,11,7,12,3,16,2,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step434853 : Forces 13 101 16 [1,8,5,0,10,11,7,12,3,0,2,4] [] Required := by
  refine splitGap ?_ step445455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410174 : Forces 13 101 15 [1,8,5,0,10,11,7,12,3,0,2,4] [] Required := by
  refine advance 7 9 ?_ step434853
  decide +kernel

theorem step361483 : Forces 13 101 14 [1,8,5,0,10,11,7,12,3,0,2,4] [] Required := by
  refine advance 0 3 ?_ step410174
  decide +kernel

theorem step276009 : Forces 13 101 13 [1,8,5,0,10,11,7,12,3,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361483
  decide +kernel

theorem step276010 : Forces 13 101 13 [1,8,5,0,10,11,7,0,3,12,2,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step188257 : Forces 13 101 12 [1,8,5,0,10,11,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276008⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276009⟩, True.intro⟩, step276010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188258 : Forces 13 101 12 [1,8,5,0,10,0,7,11,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step188259 : Forces 13 101 12 [1,8,5,0,10,0,7,0,3,11,2,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118117 : Forces 13 101 11 [1,8,5,0,10,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188256⟩, True.intro⟩, step188257⟩, True.intro⟩, step188258⟩, True.intro⟩, step188259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118118 : Forces 13 101 11 [1,8,5,0,0,10,7,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e58a41842082102)] ?_
  decide +kernel

theorem step118119 : Forces 13 101 11 [1,8,5,0,0,0,7,10,3,0,2,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step118120 : Forces 13 101 11 [1,8,5,0,0,0,7,0,3,10,2,4] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step64030 : Forces 13 101 10 [1,8,5,0,0,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118116⟩, step118117⟩, step118118⟩, True.intro⟩, step118119⟩, True.intro⟩, step118120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30221 : Forces 13 101 9 [1,8,5,0,0,0,7,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step64030
  decide +kernel

theorem step30222 : Forces 13 101 9 [1,0,5,8,0,0,7,0,3,0,2,4] [] Required := by
  refine priced 9996 [(312,p 0x32629264b41c9a239481ca3162882),(313,p 0x3262924c941c89e314814a3122082),(625,p 0x325a924c941c89e294814a3122082),(312,p 0x192d49264a0e44f14a4122082)] ?_
  decide +kernel

theorem step64031 : Forces 13 101 10 [1,0,5,0,8,0,7,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step188260 : Forces 13 101 12 [1,9,5,0,8,0,7,0,3,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step188261 : Forces 13 101 12 [1,9,5,11,8,0,7,0,3,0,2,4] [] Required := by
  refine priced 40 [(2,p 0x32629264b41c99262873103986),(2,p 0x193149264a0e4473143188),(1,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step276011 : Forces 13 101 13 [1,9,5,0,8,11,7,0,3,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step276012 : Forces 13 101 13 [1,9,5,12,8,11,7,0,3,0,2,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step276013 : Forces 13 101 13 [1,9,5,0,8,11,7,12,3,0,2,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step276014 : Forces 13 101 13 [1,9,5,0,8,11,7,0,3,12,2,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step188262 : Forces 13 101 12 [1,9,5,0,8,11,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step276011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276013⟩, True.intro⟩, step276014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188263 : Forces 13 101 12 [1,9,5,0,8,0,7,11,3,0,2,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step188264 : Forces 13 101 12 [1,9,5,0,8,0,7,0,3,11,2,4] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step118121 : Forces 13 101 11 [1,9,5,0,8,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step188260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188261⟩, True.intro⟩, step188262⟩, True.intro⟩, step188263⟩, True.intro⟩, step188264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64032 : Forces 13 101 10 [1,9,5,0,8,0,7,0,3,0,2,4] [] Required := by
  refine advance 0 2 ?_ step118121
  decide +kernel

theorem step64033 : Forces 13 101 10 [1,0,5,9,8,0,7,0,3,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step118122 : Forces 13 101 11 [1,0,5,0,8,9,7,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118123 : Forces 13 101 11 [1,10,5,0,8,9,7,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step118124 : Forces 13 101 11 [1,0,5,10,8,9,7,0,3,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step118125 : Forces 13 101 11 [1,0,5,0,8,9,7,10,3,0,2,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step118126 : Forces 13 101 11 [1,0,5,0,8,9,7,0,3,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step64034 : Forces 13 101 10 [1,0,5,0,8,9,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118123⟩, True.intro⟩, step118124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118125⟩, True.intro⟩, step118126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64035 : Forces 13 101 10 [1,0,5,0,8,0,7,9,3,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step64036 : Forces 13 101 10 [1,0,5,0,8,0,7,0,3,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f1483162882),(1,p 0x4c941c88e628d1083122082),(1,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step30223 : Forces 13 101 9 [1,0,5,0,8,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64032⟩, True.intro⟩, step64033⟩, True.intro⟩, step64034⟩, True.intro⟩, step64035⟩, True.intro⟩, step64036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64037 : Forces 13 101 10 [1,0,5,0,0,8,7,0,3,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step64038 : Forces 13 101 10 [1,9,5,0,0,8,7,0,3,0,2,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step64039 : Forces 13 101 10 [1,0,5,9,0,8,7,0,3,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step118127 : Forces 13 101 11 [1,0,5,0,9,8,7,0,3,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step118128 : Forces 13 101 11 [1,10,5,0,9,8,7,0,3,0,2,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step118129 : Forces 13 101 11 [1,0,5,10,9,8,7,0,3,0,2,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step118130 : Forces 13 101 11 [1,0,5,0,9,8,7,10,3,0,2,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step118131 : Forces 13 101 11 [1,0,5,0,9,8,7,0,3,10,2,4] [] Required := by
  refine collision 5 7 8 11 15 ?_
  decide +kernel

theorem step64040 : Forces 13 101 10 [1,0,5,0,9,8,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step118127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118128⟩, True.intro⟩, step118129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118130⟩, True.intro⟩, step118131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64041 : Forces 13 101 10 [1,0,5,0,0,8,7,9,3,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step64042 : Forces 13 101 10 [1,0,5,0,0,8,7,0,3,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step30224 : Forces 13 101 9 [1,0,5,0,0,8,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step64037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64038⟩, True.intro⟩, step64039⟩, step64040⟩, True.intro⟩, True.intro⟩, step64041⟩, True.intro⟩, step64042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30225 : Forces 13 101 9 [1,0,5,0,0,0,7,8,3,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step30226 : Forces 13 101 9 [1,0,5,0,0,0,7,0,3,8,2,4] [] Required := by
  refine priced 18 [(1,p 0xc92839344f1483162882),(1,p 0x99283913cd1083122082),(1,p 0x26420e3cd14840e1882)] ?_
  decide +kernel

theorem step13914 : Forces 13 101 8 [1,0,5,0,0,0,7,0,3,0,2,4] [] Required := by
  refine splitGap ?_ step30220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30221⟩, True.intro⟩, step30222⟩, step30223⟩, step30224⟩, True.intro⟩, step30225⟩, True.intro⟩, step30226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13915 : Forces 13 101 8 [1,0,5,0,0,0,0,7,3,0,2,4] [] Required := by
  refine priced 10003 [(263,p 0x64c52462905d34cd1883162882),(526,p 0x64c52462904d344d1883162882),(264,p 0x64c52462904d33cb1483122082),(263,p 0x44f2c910830e1882),(263,p 0x3cd14a50e1882)] ?_
  decide +kernel

theorem step13916 : Forces 13 101 8 [1,0,5,0,0,0,0,0,3,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step2774 : Forces 13 101 6 [1,0,0,5,0,0,0,0,3,0,2,4] [] Required := by
  refine priced 16 [(1,p 0xc98a4974d33c72905962882),(1,p 0xc98a4974d33c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step13917 : Forces 13 101 8 [1,0,0,0,5,0,0,0,3,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
