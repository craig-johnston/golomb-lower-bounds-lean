import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29582 : Forces 13 101 9 [1,0,3,0,5,0,0,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step29583 : Forces 13 101 9 [1,8,3,0,5,0,0,0,7,0,2,4] [] Required := by
  refine priced 10004 [(455,p 0x32629265344731468c41852082902),(909,p 0x3262924d33c731458a41842082102),(454,p 0x294a2279a318a),(2273,p 0x89e318c)] ?_
  decide +kernel

theorem step29584 : Forces 13 101 9 [1,0,3,8,5,0,0,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step63040 : Forces 13 101 10 [1,0,3,0,5,8,0,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step63041 : Forces 13 101 10 [1,9,3,0,5,8,0,0,7,0,2,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step63042 : Forces 13 101 10 [1,0,3,9,5,8,0,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step116761 : Forces 13 101 11 [1,0,3,0,5,8,9,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116762 : Forces 13 101 11 [1,10,3,0,5,8,9,0,7,0,2,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step116763 : Forces 13 101 11 [1,0,3,10,5,8,9,0,7,0,2,4] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step116764 : Forces 13 101 11 [1,0,3,0,5,8,9,10,7,0,2,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step116765 : Forces 13 101 11 [1,0,3,0,5,8,9,0,7,10,2,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63043 : Forces 13 101 10 [1,0,3,0,5,8,9,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step116761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116762⟩, True.intro⟩, step116763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116764⟩, True.intro⟩, step116765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63044 : Forces 13 101 10 [1,0,3,0,5,8,0,9,7,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63045 : Forces 13 101 10 [1,0,3,0,5,8,0,0,7,9,2,4] [] Required := by
  refine priced 10000 [(48,p 0x65728e612729120831a3082),(104,p 0x65728e612728f1c831a3082),(48,p 0x65728e610728f1c831a3082),(19,p 0x65720e610728f1c83162882),(200,p 0x65720e610728d1883162882),(200,p 0x65520e610728d1883162882),(19,p 0x5d520e610728d1883162882),(19,p 0x5d120e60e728d1483162882),(57,p 0x5d120e60e728b1483122082),(38,p 0x55120e60e728b1483122082),(19,p 0x2a890730b1483122082),(915,p 0x2288e730910830e1882)] ?_
  decide +kernel

theorem step29585 : Forces 13 101 9 [1,0,3,0,5,8,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63041⟩, True.intro⟩, step63042⟩, True.intro⟩, True.intro⟩, step63043⟩, step63044⟩, True.intro⟩, step63045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63046 : Forces 13 101 10 [1,0,3,0,5,0,8,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step186421 : Forces 13 101 12 [1,9,3,0,5,0,8,0,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186422 : Forces 13 101 12 [1,9,3,11,5,0,8,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step409837 : Forces 13 101 15 [1,9,3,0,5,11,8,0,7,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409838 : Forces 13 101 15 [1,9,3,14,5,11,8,0,7,0,2,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step434749 : Forces 13 101 16 [1,9,3,0,5,11,8,14,7,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434750 : Forces 13 101 16 [1,9,3,15,5,11,8,14,7,0,2,4] [] Required := by
  refine collision 0 5 5 8 33 ?_
  decide +kernel

theorem step434751 : Forces 13 101 16 [1,9,3,0,5,11,8,14,7,15,2,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step409839 : Forces 13 101 15 [1,9,3,0,5,11,8,14,7,0,2,4] [] Required := by
  refine splitGap ?_ step434749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409840 : Forces 13 101 15 [1,9,3,0,5,11,8,0,7,14,2,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step360998 : Forces 13 101 14 [1,9,3,0,5,11,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step409837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409839⟩, True.intro⟩, step409840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274942 : Forces 13 101 13 [1,9,3,0,5,11,8,0,7,0,2,4] [] Required := by
  refine advance 0 3 ?_ step360998
  decide +kernel

theorem step186423 : Forces 13 101 12 [1,9,3,0,5,11,8,0,7,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274942
  decide +kernel

theorem step409841 : Forces 13 101 15 [1,9,3,0,5,0,8,11,7,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409842 : Forces 13 101 15 [1,9,3,14,5,0,8,11,7,0,2,4] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step409843 : Forces 13 101 15 [1,9,3,0,5,14,8,11,7,0,2,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step409844 : Forces 13 101 15 [1,9,3,0,5,0,8,11,7,14,2,4] [] Required := by
  refine priced 10000 [(714,p 0x44831458a41852082902),(1429,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step360999 : Forces 13 101 14 [1,9,3,0,5,0,8,11,7,0,2,4] [] Required := by
  refine splitGap ?_ step409841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409842⟩, True.intro⟩, step409843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274943 : Forces 13 101 13 [1,9,3,0,5,0,8,11,7,0,2,4] [] Required := by
  refine advance 0 3 ?_ step360999
  decide +kernel

theorem step186424 : Forces 13 101 12 [1,9,3,0,5,0,8,11,7,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274943
  decide +kernel

theorem step186425 : Forces 13 101 12 [1,9,3,0,5,0,8,0,7,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116766 : Forces 13 101 11 [1,9,3,0,5,0,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step186421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186422⟩, True.intro⟩, step186423⟩, True.intro⟩, step186424⟩, True.intro⟩, step186425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63047 : Forces 13 101 10 [1,9,3,0,5,0,8,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116766
  decide +kernel

theorem step63048 : Forces 13 101 10 [1,0,3,9,5,0,8,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step116767 : Forces 13 101 11 [1,0,3,0,5,9,8,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116768 : Forces 13 101 11 [1,10,3,0,5,9,8,0,7,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step116769 : Forces 13 101 11 [1,0,3,10,5,9,8,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116770 : Forces 13 101 11 [1,0,3,0,5,9,8,10,7,0,2,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step116771 : Forces 13 101 11 [1,0,3,0,5,9,8,0,7,10,2,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step63049 : Forces 13 101 10 [1,0,3,0,5,9,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step116767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116768⟩, True.intro⟩, step116769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116770⟩, True.intro⟩, step116771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63050 : Forces 13 101 10 [1,0,3,0,5,0,8,9,7,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63051 : Forces 13 101 10 [1,0,3,0,5,0,8,0,7,9,2,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step29586 : Forces 13 101 9 [1,0,3,0,5,0,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63047⟩, True.intro⟩, step63048⟩, True.intro⟩, step63049⟩, True.intro⟩, step63050⟩, True.intro⟩, step63051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29587 : Forces 13 101 9 [1,0,3,0,5,0,0,8,7,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step29588 : Forces 13 101 9 [1,0,3,0,5,0,0,0,7,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step13619 : Forces 13 101 8 [1,0,3,0,5,0,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step29582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29583⟩, True.intro⟩, step29584⟩, True.intro⟩, step29585⟩, step29586⟩, step29587⟩, True.intro⟩, step29588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13620 : Forces 13 101 8 [1,0,3,0,5,0,0,0,0,7,2,4] [] Required := by
  refine priced 8 [(1,p 0x329a288e628b14830e1882),(1,p 0x2a9a278c628b14830e1882)] ?_
  decide +kernel

end Pure13L101
