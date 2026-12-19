import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7474 : Forces 13 101 7 [1,0,0,0,3,0,0,0,4,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step7475 : Forces 13 101 7 [1,6,0,0,3,0,0,0,4,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step36258 : Forces 13 101 9 [1,0,6,0,3,0,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step136857 : Forces 13 101 11 [1,8,6,0,3,0,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step136858 : Forces 13 101 11 [1,8,6,10,3,0,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step213565 : Forces 13 101 12 [1,8,6,0,3,10,0,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step213566 : Forces 13 101 12 [1,8,6,11,3,10,0,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step306227 : Forces 13 101 13 [1,8,6,0,3,10,11,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306228 : Forces 13 101 13 [1,8,6,12,3,10,11,0,4,0,5,2] [] Required := by
  refine collision 2 5 5 7 21 ?_
  decide +kernel

theorem step449957 : Forces 13 101 18 [1,8,6,0,3,10,11,12,4,0,5,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449958 : Forces 13 101 18 [1,8,6,17,3,10,11,12,4,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step449959 : Forces 13 101 18 [1,8,6,0,3,10,11,12,4,17,5,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step446951 : Forces 13 101 17 [1,8,6,0,3,10,11,12,4,0,5,2] [] Required := by
  refine splitGap ?_ step449957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439026 : Forces 13 101 16 [1,8,6,0,3,10,11,12,4,0,5,2] [] Required := by
  refine advance 7 9 ?_ step446951
  decide +kernel

theorem step419417 : Forces 13 101 15 [1,8,6,0,3,10,11,12,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step439026
  decide +kernel

theorem step379000 : Forces 13 101 14 [1,8,6,0,3,10,11,12,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step419417
  decide +kernel

theorem step306229 : Forces 13 101 13 [1,8,6,0,3,10,11,12,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step379000
  decide +kernel

theorem step306230 : Forces 13 101 13 [1,8,6,0,3,10,11,0,4,12,5,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step213567 : Forces 13 101 12 [1,8,6,0,3,10,11,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step306227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306229⟩, True.intro⟩, step306230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213568 : Forces 13 101 12 [1,8,6,0,3,10,0,11,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step213569 : Forces 13 101 12 [1,8,6,0,3,10,0,0,4,11,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136859 : Forces 13 101 11 [1,8,6,0,3,10,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step213565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213566⟩, True.intro⟩, True.intro⟩, step213567⟩, step213568⟩, True.intro⟩, step213569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213570 : Forces 13 101 12 [1,8,6,0,3,0,10,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213571 : Forces 13 101 12 [1,8,6,11,3,0,10,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213572 : Forces 13 101 12 [1,8,6,0,3,11,10,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step213573 : Forces 13 101 12 [1,8,6,0,3,0,10,11,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step213574 : Forces 13 101 12 [1,8,6,0,3,0,10,0,4,11,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136860 : Forces 13 101 11 [1,8,6,0,3,0,10,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step213570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213571⟩, True.intro⟩, step213572⟩, True.intro⟩, step213573⟩, True.intro⟩, step213574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136861 : Forces 13 101 11 [1,8,6,0,3,0,0,10,4,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step136862 : Forces 13 101 11 [1,8,6,0,3,0,0,0,4,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step76756 : Forces 13 101 10 [1,8,6,0,3,0,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step136857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136858⟩, True.intro⟩, step136859⟩, step136860⟩, step136861⟩, True.intro⟩, step136862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36259 : Forces 13 101 9 [1,8,6,0,3,0,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76756
  decide +kernel

theorem step36260 : Forces 13 101 9 [1,0,6,8,3,0,0,0,4,0,5,2] [] Required := by
  refine priced 10002 [(179,p 0x3262926534c8314398818c3162882),(516,p 0x193149329a6418a1cc4162882),(22,p 0x193149329a2398a18c4162882),(180,p 0x193149269a2398a18c4162882),(269,p 0x193149269a2398a18c4122082),(22,p 0x1931492699e318a18c4122082),(157,p 0x1929492689e318a18c4122082),(23,p 0x3252924d118c6122082)] ?_
  decide +kernel

theorem step76757 : Forces 13 101 10 [1,0,6,0,3,8,0,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step306231 : Forces 13 101 13 [1,9,6,0,3,8,0,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306232 : Forces 13 101 13 [1,9,6,12,3,8,0,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step379001 : Forces 13 101 14 [1,9,6,0,3,8,12,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379002 : Forces 13 101 14 [1,9,6,13,3,8,12,0,4,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step419418 : Forces 13 101 15 [1,9,6,0,3,8,12,13,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419419 : Forces 13 101 15 [1,9,6,14,3,8,12,13,4,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step419420 : Forces 13 101 15 [1,9,6,0,3,8,12,13,4,14,5,2] [] Required := by
  refine collision 6 8 8 12 25 ?_
  decide +kernel

theorem step379003 : Forces 13 101 14 [1,9,6,0,3,8,12,13,4,0,5,2] [] Required := by
  refine splitGap ?_ step419418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379004 : Forces 13 101 14 [1,9,6,0,3,8,12,0,4,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step306233 : Forces 13 101 13 [1,9,6,0,3,8,12,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step379001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379003⟩, True.intro⟩, step379004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306234 : Forces 13 101 13 [1,9,6,0,3,8,0,12,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step306235 : Forces 13 101 13 [1,9,6,0,3,8,0,0,4,12,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step213575 : Forces 13 101 12 [1,9,6,0,3,8,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step306231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306232⟩, True.intro⟩, True.intro⟩, step306233⟩, step306234⟩, True.intro⟩, step306235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136863 : Forces 13 101 11 [1,9,6,0,3,8,0,0,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step213575
  decide +kernel

theorem step76758 : Forces 13 101 10 [1,9,6,0,3,8,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136863
  decide +kernel

theorem step76759 : Forces 13 101 10 [1,0,6,9,3,8,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step136864 : Forces 13 101 11 [1,0,6,0,3,8,9,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136865 : Forces 13 101 11 [1,10,6,0,3,8,9,0,4,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step136866 : Forces 13 101 11 [1,0,6,10,3,8,9,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step136867 : Forces 13 101 11 [1,0,6,0,3,8,9,10,4,0,5,2] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step136868 : Forces 13 101 11 [1,0,6,0,3,8,9,0,4,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step76760 : Forces 13 101 10 [1,0,6,0,3,8,9,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step136864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136865⟩, True.intro⟩, step136866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136867⟩, True.intro⟩, step136868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76761 : Forces 13 101 10 [1,0,6,0,3,8,0,9,4,0,5,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step76762 : Forces 13 101 10 [1,0,6,0,3,8,0,0,4,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step36261 : Forces 13 101 9 [1,0,6,0,3,8,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step76757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76758⟩, True.intro⟩, step76759⟩, True.intro⟩, True.intro⟩, step76760⟩, step76761⟩, True.intro⟩, step76762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76763 : Forces 13 101 10 [1,0,6,0,3,0,8,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213576 : Forces 13 101 12 [1,9,6,0,3,0,8,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213577 : Forces 13 101 12 [1,9,6,11,3,0,8,0,4,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x32629264c41c99262873103186),(1,p 0x1931492a4a0e4483143988),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step306236 : Forces 13 101 13 [1,9,6,0,3,11,8,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306237 : Forces 13 101 13 [1,9,6,12,3,11,8,0,4,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step306238 : Forces 13 101 13 [1,9,6,0,3,11,8,12,4,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step306239 : Forces 13 101 13 [1,9,6,0,3,11,8,0,4,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step213578 : Forces 13 101 12 [1,9,6,0,3,11,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step306236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306238⟩, True.intro⟩, step306239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213579 : Forces 13 101 12 [1,9,6,0,3,0,8,11,4,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step213580 : Forces 13 101 12 [1,9,6,0,3,0,8,0,4,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step136869 : Forces 13 101 11 [1,9,6,0,3,0,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step213576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213577⟩, True.intro⟩, step213578⟩, True.intro⟩, step213579⟩, True.intro⟩, step213580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76764 : Forces 13 101 10 [1,9,6,0,3,0,8,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136869
  decide +kernel

theorem step76765 : Forces 13 101 10 [1,0,6,9,3,0,8,0,4,0,5,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step136870 : Forces 13 101 11 [1,0,6,0,3,9,8,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136871 : Forces 13 101 11 [1,10,6,0,3,9,8,0,4,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step136872 : Forces 13 101 11 [1,0,6,10,3,9,8,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step136873 : Forces 13 101 11 [1,0,6,0,3,9,8,10,4,0,5,2] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step136874 : Forces 13 101 11 [1,0,6,0,3,9,8,0,4,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step76766 : Forces 13 101 10 [1,0,6,0,3,9,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step136870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136871⟩, True.intro⟩, step136872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136873⟩, True.intro⟩, step136874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76767 : Forces 13 101 10 [1,0,6,0,3,0,8,9,4,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76768 : Forces 13 101 10 [1,0,6,0,3,0,8,0,4,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36262 : Forces 13 101 9 [1,0,6,0,3,0,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step76763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76764⟩, True.intro⟩, step76765⟩, True.intro⟩, step76766⟩, True.intro⟩, step76767⟩, True.intro⟩, step76768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36263 : Forces 13 101 9 [1,0,6,0,3,0,0,8,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step36264 : Forces 13 101 9 [1,0,6,0,3,0,0,0,4,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xaa678e628b14830e1882),(1,p 0x9a278c628b14830e1882)] ?_
  decide +kernel

theorem step16255 : Forces 13 101 8 [1,0,6,0,3,0,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step36258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36259⟩, True.intro⟩, step36260⟩, True.intro⟩, step36261⟩, step36262⟩, step36263⟩, True.intro⟩, step36264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7476 : Forces 13 101 7 [1,0,6,0,3,0,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16255
  decide +kernel

theorem step7477 : Forces 13 101 7 [1,0,0,6,3,0,0,0,4,0,5,2] [] Required := by
  refine priced 10001 [(357,p 0x64c524cae99062873106962882),(134,p 0x64c524caa98e62873106962882),(357,p 0x64c524ca698e62873106962882),(134,p 0x64c524ca678e62873105962882),(45,p 0x64c524aa678e62873105922082),(937,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step36265 : Forces 13 101 9 [1,0,0,0,3,6,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step36266 : Forces 13 101 9 [1,8,0,0,3,6,0,0,4,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step136875 : Forces 13 101 11 [1,0,8,0,3,6,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step306240 : Forces 13 101 13 [1,10,8,0,3,6,0,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step306241 : Forces 13 101 13 [1,10,8,12,3,6,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step306242 : Forces 13 101 13 [1,10,8,0,3,6,12,0,4,0,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step306243 : Forces 13 101 13 [1,10,8,0,3,6,0,12,4,0,5,2] [] Required := by
  refine priced 9999 [(455,p 0xc98a48c520a92730939478c41852082902),(454,p 0xc98a48c520992730939468c41852082902),(227,p 0x64c52488e73073942908)] ?_
  decide +kernel

theorem step306244 : Forces 13 101 13 [1,10,8,0,3,6,0,0,4,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step213581 : Forces 13 101 12 [1,10,8,0,3,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step306240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306241⟩, True.intro⟩, True.intro⟩, step306242⟩, step306243⟩, True.intro⟩, step306244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136876 : Forces 13 101 11 [1,10,8,0,3,6,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step213581
  decide +kernel

theorem step136877 : Forces 13 101 11 [1,0,8,10,3,6,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step136878 : Forces 13 101 11 [1,0,8,0,3,6,10,0,4,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x19314932520e250612828f1883162882),(397,p 0x64c524990838d14830e1882),(79,p 0x19314926420e14840e1882)] ?_
  decide +kernel

theorem step136879 : Forces 13 101 11 [1,0,8,0,3,6,0,10,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step136880 : Forces 13 101 11 [1,0,8,0,3,6,0,0,4,10,5,2] [] Required := by
  refine priced 10 [(1,p 0x55120e60e728d14830e1882),(1,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step76769 : Forces 13 101 10 [1,0,8,0,3,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step136875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136876⟩, True.intro⟩, step136877⟩, True.intro⟩, True.intro⟩, step136878⟩, step136879⟩, True.intro⟩, step136880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36267 : Forces 13 101 9 [1,0,8,0,3,6,0,0,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step76769
  decide +kernel

theorem step36268 : Forces 13 101 9 [1,0,0,8,3,6,0,0,4,0,5,2] [] Required := by
  refine priced 9998 [(952,p 0x32629265324e61072873906962882),(238,p 0xc98a4933c739848a1082),(953,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step36269 : Forces 13 101 9 [1,0,0,0,3,6,8,0,4,0,5,2] [] Required := by
  refine priced 10005 [(189,p 0x32629264c41c620c2d052679e3882),(283,p 0x32629264a41c4a0c25051e79a3082),(660,p 0xc98a49325071a48e1882),(849,p 0x38a1082),(283,p 0xa1082)] ?_
  decide +kernel

theorem step36270 : Forces 13 101 9 [1,0,0,0,3,6,0,8,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a49cc24e51a6962882)] ?_
  decide +kernel

theorem step36271 : Forces 13 101 9 [1,0,0,0,3,6,0,0,4,8,5,2] [] Required := by
  refine priced 10001 [(19,p 0xcb259cc28e52679e3882),(114,p 0xca649cc20e51e7962882),(492,p 0xca649cc20e51e5962882),(227,p 0x9a239cc1ce51a58e1882),(890,p 0x4d11ce61638e1882),(228,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step16256 : Forces 13 101 8 [1,0,0,0,3,6,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step36265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36266⟩, step36267⟩, step36268⟩, True.intro⟩, True.intro⟩, step36269⟩, step36270⟩, True.intro⟩, step36271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7478 : Forces 13 101 7 [1,0,0,0,3,6,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16256
  decide +kernel

theorem step36272 : Forces 13 101 9 [1,0,0,0,3,0,6,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step136881 : Forces 13 101 11 [1,8,0,0,3,0,6,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step213582 : Forces 13 101 12 [1,8,10,0,3,0,6,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213583 : Forces 13 101 12 [1,8,10,11,3,0,6,0,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x32629264a41c99262873103186),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step306245 : Forces 13 101 13 [1,8,10,0,3,11,6,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step306246 : Forces 13 101 13 [1,8,10,12,3,11,6,0,4,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xc98a49931071483094144a08),(4,p 0x32629254941c420c)] ?_
  decide +kernel

theorem step306247 : Forces 13 101 13 [1,8,10,0,3,11,6,12,4,0,5,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step306248 : Forces 13 101 13 [1,8,10,0,3,11,6,0,4,12,5,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step213584 : Forces 13 101 12 [1,8,10,0,3,11,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step306245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306247⟩, True.intro⟩, step306248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213585 : Forces 13 101 12 [1,8,10,0,3,0,6,11,4,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c520628e4c931488e41862083102),(625,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step213586 : Forces 13 101 12 [1,8,10,0,3,0,6,0,4,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step136882 : Forces 13 101 11 [1,8,10,0,3,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step213582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213583⟩, True.intro⟩, step213584⟩, True.intro⟩, step213585⟩, True.intro⟩, step213586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213587 : Forces 13 101 12 [1,8,0,10,3,0,6,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step213588 : Forces 13 101 12 [1,8,11,10,3,0,6,0,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x32629264a41c99262873103186),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step306249 : Forces 13 101 13 [1,8,0,10,3,11,6,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306250 : Forces 13 101 13 [1,8,12,10,3,11,6,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step306251 : Forces 13 101 13 [1,8,0,10,3,11,6,12,4,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step306252 : Forces 13 101 13 [1,8,0,10,3,11,6,0,4,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step213589 : Forces 13 101 12 [1,8,0,10,3,11,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step306249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306251⟩, True.intro⟩, step306252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213590 : Forces 13 101 12 [1,8,0,10,3,0,6,11,4,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520528e4c9314398834518828c2),(541,p 0xc98a48c520528e4c931439882c518828c2),(270,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step213591 : Forces 13 101 12 [1,8,0,10,3,0,6,0,4,11,5,2] [] Required := by
  refine priced 10004 [(417,p 0x325a0e4c831439882c518828c2),(1250,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step136883 : Forces 13 101 11 [1,8,0,10,3,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step213587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213588⟩, True.intro⟩, True.intro⟩, step213589⟩, True.intro⟩, step213590⟩, True.intro⟩, step213591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213592 : Forces 13 101 12 [1,8,0,0,3,10,6,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step213593 : Forces 13 101 12 [1,8,11,0,3,10,6,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step306253 : Forces 13 101 13 [1,8,0,11,3,10,6,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step306254 : Forces 13 101 13 [1,8,12,11,3,10,6,0,4,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xc98a49931071483094144a08),(4,p 0x32629254941c420c)] ?_
  decide +kernel

theorem step306255 : Forces 13 101 13 [1,8,0,11,3,10,6,12,4,0,5,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step306256 : Forces 13 101 13 [1,8,0,11,3,10,6,0,4,12,5,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step213594 : Forces 13 101 12 [1,8,0,11,3,10,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step306253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306255⟩, True.intro⟩, step306256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213595 : Forces 13 101 12 [1,8,0,0,3,10,6,11,4,0,5,2] [] Required := by
  refine priced 10002 [(222,p 0x326292314818a39134518828c2),(445,p 0x326292314818a3912c518828c2),(222,p 0x3262922d4814a3912c518828c2)] ?_
  decide +kernel

theorem step213596 : Forces 13 101 12 [1,8,0,0,3,10,6,0,4,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step136884 : Forces 13 101 11 [1,8,0,0,3,10,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step213592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213593⟩, step213594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step213595⟩, True.intro⟩, step213596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136885 : Forces 13 101 11 [1,8,0,0,3,0,6,10,4,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51ca9262913c518828c2),(1,p 0x19314918a40c51c992628f34518828c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step136886 : Forces 13 101 11 [1,8,0,0,3,0,6,0,4,10,5,2] [] Required := by
  refine priced 10001 [(294,p 0x64c41c992628f2c518828c2),(1177,p 0x4c941c78e628d2c318818c2),(294,p 0x4c941c78e628b2c318818c2)] ?_
  decide +kernel

theorem step76770 : Forces 13 101 10 [1,8,0,0,3,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step136881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136882⟩, step136883⟩, True.intro⟩, step136884⟩, True.intro⟩, step136885⟩, True.intro⟩, step136886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36273 : Forces 13 101 9 [1,8,0,0,3,0,6,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76770
  decide +kernel

theorem step76771 : Forces 13 101 10 [1,0,8,0,3,0,6,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step213597 : Forces 13 101 12 [1,9,8,0,3,0,6,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step213598 : Forces 13 101 12 [1,9,8,11,3,0,6,0,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x32629264a41c99262873103186),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step213599 : Forces 13 101 12 [1,9,8,0,3,11,6,0,4,0,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step213600 : Forces 13 101 12 [1,9,8,0,3,0,6,11,4,0,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step213601 : Forces 13 101 12 [1,9,8,0,3,0,6,0,4,11,5,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step136887 : Forces 13 101 11 [1,9,8,0,3,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step213597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213598⟩, True.intro⟩, step213599⟩, True.intro⟩, step213600⟩, True.intro⟩, step213601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76772 : Forces 13 101 10 [1,9,8,0,3,0,6,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136887
  decide +kernel

theorem step76773 : Forces 13 101 10 [1,0,8,9,3,0,6,0,4,0,5,2] [] Required := by
  refine priced 400 [(1,p 0x193149324a0e4c9314498820c31e3882),(28,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a495250726418a1cc4162882),(10,p 0xc98a493250722398a18c4162882),(2,p 0xc98a49325071e398a18c4162882),(10,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step136888 : Forces 13 101 11 [1,0,8,0,3,9,6,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136889 : Forces 13 101 11 [1,10,8,0,3,9,6,0,4,0,5,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step136890 : Forces 13 101 11 [1,0,8,10,3,9,6,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step136891 : Forces 13 101 11 [1,0,8,0,3,9,6,10,4,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x326292314814a38f1883162882),(397,p 0xc98a48d14830e1882),(79,p 0x32629214840e1882)] ?_
  decide +kernel

theorem step136892 : Forces 13 101 11 [1,0,8,0,3,9,6,0,4,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step76774 : Forces 13 101 10 [1,0,8,0,3,9,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step136888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136889⟩, True.intro⟩, step136890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136891⟩, True.intro⟩, step136892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76775 : Forces 13 101 10 [1,0,8,0,3,0,6,9,4,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x19314918a40c51c992628f1883162882),(454,p 0x19314918a40a51c992628f1883162882)] ?_
  decide +kernel

theorem step76776 : Forces 13 101 10 [1,0,8,0,3,0,6,0,4,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step36274 : Forces 13 101 9 [1,0,8,0,3,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step76771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76772⟩, True.intro⟩, step76773⟩, True.intro⟩, step76774⟩, True.intro⟩, step76775⟩, True.intro⟩, step76776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36275 : Forces 13 101 9 [1,0,0,8,3,0,6,0,4,0,5,2] [] Required := by
  refine priced 10003 [(233,p 0x32629264a41c99262873107962882),(465,p 0x32629264a41c99062873106962882),(232,p 0x32629254941c78e62873105922082),(233,p 0x3262924c941c78e628631058e1882)] ?_
  decide +kernel

theorem step76777 : Forces 13 101 10 [1,0,0,0,3,8,6,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step306257 : Forces 13 101 13 [1,9,0,0,3,8,6,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step379005 : Forces 13 101 14 [1,9,12,0,3,8,6,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step379006 : Forces 13 101 14 [1,9,12,13,3,8,6,0,4,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step379007 : Forces 13 101 14 [1,9,12,0,3,8,6,13,4,0,5,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step379008 : Forces 13 101 14 [1,9,12,0,3,8,6,0,4,13,5,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step306258 : Forces 13 101 13 [1,9,12,0,3,8,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step379005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379007⟩, True.intro⟩, step379008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306259 : Forces 13 101 13 [1,9,0,12,3,8,6,0,4,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x64c524c9483894184a0a3c518828c2),(1,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step306260 : Forces 13 101 13 [1,9,0,0,3,8,6,12,4,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520628e294614a2913c618830c2),(555,p 0xc94a48d1c318818c2)] ?_
  decide +kernel

theorem step306261 : Forces 13 101 13 [1,9,0,0,3,8,6,0,4,12,5,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step213602 : Forces 13 101 12 [1,9,0,0,3,8,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step306257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306258⟩, step306259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306260⟩, True.intro⟩, step306261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136893 : Forces 13 101 11 [1,9,0,0,3,8,6,0,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step213602
  decide +kernel

theorem step76778 : Forces 13 101 10 [1,9,0,0,3,8,6,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136893
  decide +kernel

theorem step76779 : Forces 13 101 10 [1,0,9,0,3,8,6,0,4,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x19314932520e250612828f1c83162882),(417,p 0x64c524992838d14830e1882),(208,p 0x193149264a0e14840e1882),(1250,p 0xa1082)] ?_
  decide +kernel

theorem step76780 : Forces 13 101 10 [1,0,0,9,3,8,6,0,4,0,5,2] [] Required := by
  refine priced 10004 [(323,p 0x19314932620e250612828941079a3082),(752,p 0x64c52499283884185922082),(269,p 0x3262924c941c48a1082),(860,p 0xa1082)] ?_
  decide +kernel

theorem step76781 : Forces 13 101 10 [1,0,0,0,3,8,6,9,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step76782 : Forces 13 101 10 [1,0,0,0,3,8,6,0,4,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step36276 : Forces 13 101 9 [1,0,0,0,3,8,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step76777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76778⟩, step76779⟩, step76780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76781⟩, True.intro⟩, step76782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36277 : Forces 13 101 9 [1,0,0,0,3,0,6,8,4,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5922082),(1945,p 0x38a1082)] ?_
  decide +kernel

theorem step36278 : Forces 13 101 9 [1,0,0,0,3,0,6,0,4,8,5,2] [] Required := by
  refine priced 10000 [(192,p 0xc98839320c51e5962882),(770,p 0xa92838f1cc51e58e1882),(256,p 0x990838f18c51658e1882),(961,p 0x990838f18c51638e1882),(257,p 0x1638a1082)] ?_
  decide +kernel

theorem step16257 : Forces 13 101 8 [1,0,0,0,3,0,6,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step36272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36273⟩, step36274⟩, step36275⟩, True.intro⟩, step36276⟩, True.intro⟩, step36277⟩, True.intro⟩, step36278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7479 : Forces 13 101 7 [1,0,0,0,3,0,6,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16257
  decide +kernel

theorem step7480 : Forces 13 101 7 [1,0,0,0,3,0,0,6,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step7481 : Forces 13 101 7 [1,0,0,0,3,0,0,0,4,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x1955320c51e7962882),(3,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step2960 : Forces 13 101 6 [1,0,0,0,3,0,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step7474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7475⟩, step7476⟩, step7477⟩, True.intro⟩, step7478⟩, step7479⟩, step7480⟩, True.intro⟩, step7481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2961 : Forces 13 101 6 [1,0,0,0,3,0,0,0,0,4,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d320c51e5962882),(1,p 0x3262d46534d11cc51a4922082),(1,p 0x3262d44d344f18c51638e1882)] ?_
  decide +kernel

theorem step16258 : Forces 13 101 8 [1,5,0,0,3,0,0,0,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
