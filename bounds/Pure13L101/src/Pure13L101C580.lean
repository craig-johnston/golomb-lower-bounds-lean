import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13645 : Forces 13 101 8 [1,0,3,0,0,0,0,0,5,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step13646 : Forces 13 101 8 [1,7,3,0,0,0,0,0,5,0,2,4] [] Required := by
  refine priced 25 [(4,p 0x64b5249a679a58a41842082102),(1,p 0x64b5249a279a2108),(6,p 0x2279a294a),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step13647 : Forces 13 101 8 [1,0,3,7,0,0,0,0,5,0,2,4] [] Required := by
  refine priced 9998 [(169,p 0x64c524ba69a239481ca3162882),(424,p 0x64c524aa699e314818a3122082),(170,p 0x64c5249a699e314818a3122082),(423,p 0x64c5249a689a314814a3122082),(424,p 0x64b5249a679a294814a3122082)] ?_
  decide +kernel

theorem step29666 : Forces 13 101 9 [1,0,3,0,7,0,0,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step29667 : Forces 13 101 9 [1,8,3,0,7,0,0,0,5,0,2,4] [] Required := by
  refine priced 10004 [(455,p 0x32629265344731468c41852082902),(909,p 0x3262924d33c731458a41842082102),(454,p 0x294a2279a318a),(2273,p 0x89e318c)] ?_
  decide +kernel

theorem step29668 : Forces 13 101 9 [1,0,3,8,7,0,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step63179 : Forces 13 101 10 [1,0,3,0,7,8,0,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step186437 : Forces 13 101 12 [1,9,3,0,7,8,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step186438 : Forces 13 101 12 [1,9,3,11,7,8,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step409854 : Forces 13 101 15 [1,9,3,0,7,8,11,0,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409855 : Forces 13 101 15 [1,9,3,14,7,8,11,0,5,0,2,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step409856 : Forces 13 101 15 [1,9,3,0,7,8,11,14,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step409857 : Forces 13 101 15 [1,9,3,0,7,8,11,0,5,14,2,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step361003 : Forces 13 101 14 [1,9,3,0,7,8,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step409854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409856⟩, True.intro⟩, step409857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274947 : Forces 13 101 13 [1,9,3,0,7,8,11,0,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361003
  decide +kernel

theorem step186439 : Forces 13 101 12 [1,9,3,0,7,8,11,0,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274947
  decide +kernel

theorem step186440 : Forces 13 101 12 [1,9,3,0,7,8,0,11,5,0,2,4] [] Required := by
  refine priced 50 [(5,p 0xc98a48c520992730839468c41852082902),(1,p 0x192d491e39cc),(8,p 0x39ce)] ?_
  decide +kernel

theorem step186441 : Forces 13 101 12 [1,9,3,0,7,8,0,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116840 : Forces 13 101 11 [1,9,3,0,7,8,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step186437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186438⟩, True.intro⟩, True.intro⟩, step186439⟩, step186440⟩, True.intro⟩, step186441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63180 : Forces 13 101 10 [1,9,3,0,7,8,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116840
  decide +kernel

theorem step63181 : Forces 13 101 10 [1,0,3,9,7,8,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step116841 : Forces 13 101 11 [1,0,3,0,7,8,9,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step274948 : Forces 13 101 13 [1,10,3,0,7,8,9,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274949 : Forces 13 101 13 [1,10,3,12,7,8,9,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step274950 : Forces 13 101 13 [1,10,3,0,7,8,9,12,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step274951 : Forces 13 101 13 [1,10,3,0,7,8,9,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186442 : Forces 13 101 12 [1,10,3,0,7,8,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step274948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274950⟩, True.intro⟩, step274951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116842 : Forces 13 101 11 [1,10,3,0,7,8,9,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186442
  decide +kernel

theorem step116843 : Forces 13 101 11 [1,0,3,10,7,8,9,0,5,0,2,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step116844 : Forces 13 101 11 [1,0,3,0,7,8,9,10,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step116845 : Forces 13 101 11 [1,0,3,0,7,8,9,0,5,10,2,4] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step63182 : Forces 13 101 10 [1,0,3,0,7,8,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step116841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116842⟩, True.intro⟩, step116843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116844⟩, True.intro⟩, step116845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63183 : Forces 13 101 10 [1,0,3,0,7,8,0,9,5,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63184 : Forces 13 101 10 [1,0,3,0,7,8,0,0,5,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step29669 : Forces 13 101 9 [1,0,3,0,7,8,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63180⟩, True.intro⟩, step63181⟩, True.intro⟩, True.intro⟩, step63182⟩, step63183⟩, True.intro⟩, step63184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63185 : Forces 13 101 10 [1,0,3,0,7,0,8,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step186443 : Forces 13 101 12 [1,9,3,0,7,0,8,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186444 : Forces 13 101 12 [1,9,3,11,7,0,8,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step409858 : Forces 13 101 15 [1,9,3,0,7,11,8,0,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409859 : Forces 13 101 15 [1,9,3,14,7,11,8,0,5,0,2,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step409860 : Forces 13 101 15 [1,9,3,0,7,11,8,14,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step409861 : Forces 13 101 15 [1,9,3,0,7,11,8,0,5,14,2,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step361004 : Forces 13 101 14 [1,9,3,0,7,11,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step409858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409860⟩, True.intro⟩, step409861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274952 : Forces 13 101 13 [1,9,3,0,7,11,8,0,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361004
  decide +kernel

theorem step186445 : Forces 13 101 12 [1,9,3,0,7,11,8,0,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274952
  decide +kernel

theorem step409862 : Forces 13 101 15 [1,9,3,0,7,0,8,11,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409863 : Forces 13 101 15 [1,9,3,14,7,0,8,11,5,0,2,4] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step434759 : Forces 13 101 16 [1,9,3,0,7,14,8,11,5,0,2,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434760 : Forces 13 101 16 [1,9,3,15,7,14,8,11,5,0,2,4] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step434761 : Forces 13 101 16 [1,9,3,0,7,14,8,11,5,15,2,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step409864 : Forces 13 101 15 [1,9,3,0,7,14,8,11,5,0,2,4] [] Required := by
  refine splitGap ?_ step434759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409865 : Forces 13 101 15 [1,9,3,0,7,0,8,11,5,14,2,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361005 : Forces 13 101 14 [1,9,3,0,7,0,8,11,5,0,2,4] [] Required := by
  refine splitGap ?_ step409862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409863⟩, True.intro⟩, step409864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274953 : Forces 13 101 13 [1,9,3,0,7,0,8,11,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361005
  decide +kernel

theorem step186446 : Forces 13 101 12 [1,9,3,0,7,0,8,11,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274953
  decide +kernel

theorem step186447 : Forces 13 101 12 [1,9,3,0,7,0,8,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116846 : Forces 13 101 11 [1,9,3,0,7,0,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step186443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186444⟩, True.intro⟩, step186445⟩, True.intro⟩, step186446⟩, True.intro⟩, step186447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63186 : Forces 13 101 10 [1,9,3,0,7,0,8,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116846
  decide +kernel

theorem step63187 : Forces 13 101 10 [1,0,3,9,7,0,8,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step116847 : Forces 13 101 11 [1,0,3,0,7,9,8,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step274954 : Forces 13 101 13 [1,10,3,0,7,9,8,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274955 : Forces 13 101 13 [1,10,3,12,7,9,8,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step274956 : Forces 13 101 13 [1,10,3,0,7,9,8,12,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step274957 : Forces 13 101 13 [1,10,3,0,7,9,8,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186448 : Forces 13 101 12 [1,10,3,0,7,9,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step274954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274956⟩, True.intro⟩, step274957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116848 : Forces 13 101 11 [1,10,3,0,7,9,8,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186448
  decide +kernel

theorem step116849 : Forces 13 101 11 [1,0,3,10,7,9,8,0,5,0,2,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step116850 : Forces 13 101 11 [1,0,3,0,7,9,8,10,5,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116851 : Forces 13 101 11 [1,0,3,0,7,9,8,0,5,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step63188 : Forces 13 101 10 [1,0,3,0,7,9,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step116847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116848⟩, True.intro⟩, step116849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116850⟩, True.intro⟩, step116851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63189 : Forces 13 101 10 [1,0,3,0,7,0,8,9,5,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63190 : Forces 13 101 10 [1,0,3,0,7,0,8,0,5,9,2,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step29670 : Forces 13 101 9 [1,0,3,0,7,0,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63186⟩, True.intro⟩, step63187⟩, True.intro⟩, step63188⟩, True.intro⟩, step63189⟩, True.intro⟩, step63190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29671 : Forces 13 101 9 [1,0,3,0,7,0,0,8,5,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step29672 : Forces 13 101 9 [1,0,3,0,7,0,0,0,5,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step13648 : Forces 13 101 8 [1,0,3,0,7,0,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step29666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29667⟩, True.intro⟩, step29668⟩, True.intro⟩, step29669⟩, step29670⟩, step29671⟩, True.intro⟩, step29672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29673 : Forces 13 101 9 [1,0,3,0,0,7,0,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step116852 : Forces 13 101 11 [1,8,3,0,0,7,0,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step116853 : Forces 13 101 11 [1,8,3,10,0,7,0,0,5,0,2,4] [] Required := by
  refine priced 10002 [(1053,p 0x1931492a990730f18a40a51852882942),(526,p 0x325a924d31ce61a2948),(1579,p 0x2239ce)] ?_
  decide +kernel

theorem step116854 : Forces 13 101 11 [1,8,3,0,10,7,0,0,5,0,2,4] [] Required := by
  refine priced 10001 [(882,p 0x1931492e992730739468c41852082902),(589,p 0x325a924cf1ce6122106),(1764,p 0x2239ce),(883,p 0x39ce)] ?_
  decide +kernel

theorem step116855 : Forces 13 101 11 [1,8,3,0,0,7,10,0,5,0,2,4] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e21061e68a41842082102),(834,p 0x193149264a0e21061e58841842082102),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step116856 : Forces 13 101 11 [1,8,3,0,0,7,0,10,5,0,2,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e68a41842082102),(2,p 0x1ce7162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step116857 : Forces 13 101 11 [1,8,3,0,0,7,0,0,5,10,2,4] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step63191 : Forces 13 101 10 [1,8,3,0,0,7,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step116852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116853⟩, step116854⟩, True.intro⟩, step116855⟩, step116856⟩, True.intro⟩, step116857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29674 : Forces 13 101 9 [1,8,3,0,0,7,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63191
  decide +kernel

theorem step29675 : Forces 13 101 9 [1,0,3,8,0,7,0,0,5,0,2,4] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step63192 : Forces 13 101 10 [1,0,3,0,8,7,0,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step186449 : Forces 13 101 12 [1,9,3,0,8,7,0,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step186450 : Forces 13 101 12 [1,9,3,11,8,7,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step409866 : Forces 13 101 15 [1,9,3,0,8,7,11,0,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409867 : Forces 13 101 15 [1,9,3,14,8,7,11,0,5,0,2,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step445383 : Forces 13 101 17 [1,9,3,0,8,7,11,14,5,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445384 : Forces 13 101 17 [1,9,3,16,8,7,11,14,5,0,2,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step445385 : Forces 13 101 17 [1,9,3,0,8,7,11,14,5,16,2,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step434762 : Forces 13 101 16 [1,9,3,0,8,7,11,14,5,0,2,4] [] Required := by
  refine splitGap ?_ step445383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409868 : Forces 13 101 15 [1,9,3,0,8,7,11,14,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step434762
  decide +kernel

theorem step409869 : Forces 13 101 15 [1,9,3,0,8,7,11,0,5,14,2,4] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step361006 : Forces 13 101 14 [1,9,3,0,8,7,11,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step409866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409868⟩, True.intro⟩, step409869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274958 : Forces 13 101 13 [1,9,3,0,8,7,11,0,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361006
  decide +kernel

theorem step186451 : Forces 13 101 12 [1,9,3,0,8,7,11,0,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274958
  decide +kernel

theorem step186452 : Forces 13 101 12 [1,9,3,0,8,7,0,11,5,0,2,4] [] Required := by
  refine priced 50 [(5,p 0xc98a48c520992730839468c41852082902),(1,p 0x192d491e39cc),(8,p 0x39ce)] ?_
  decide +kernel

theorem step186453 : Forces 13 101 12 [1,9,3,0,8,7,0,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116858 : Forces 13 101 11 [1,9,3,0,8,7,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step186449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186450⟩, True.intro⟩, True.intro⟩, step186451⟩, step186452⟩, True.intro⟩, step186453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63193 : Forces 13 101 10 [1,9,3,0,8,7,0,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116858
  decide +kernel

theorem step63194 : Forces 13 101 10 [1,0,3,9,8,7,0,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step116859 : Forces 13 101 11 [1,0,3,0,8,7,9,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step274959 : Forces 13 101 13 [1,10,3,0,8,7,9,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274960 : Forces 13 101 13 [1,10,3,12,8,7,9,0,5,0,2,4] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step450563 : Forces 13 101 19 [1,10,3,0,8,7,9,12,5,0,2,4] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450564 : Forces 13 101 19 [1,10,3,18,8,7,9,12,5,0,2,4] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step450565 : Forces 13 101 19 [1,10,3,0,8,7,9,12,5,18,2,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step449478 : Forces 13 101 18 [1,10,3,0,8,7,9,12,5,0,2,4] [] Required := by
  refine splitGap ?_ step450563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445386 : Forces 13 101 17 [1,10,3,0,8,7,9,12,5,0,2,4] [] Required := by
  refine advance 7 9 ?_ step449478
  decide +kernel

theorem step434763 : Forces 13 101 16 [1,10,3,0,8,7,9,12,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step445386
  decide +kernel

theorem step409870 : Forces 13 101 15 [1,10,3,0,8,7,9,12,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step434763
  decide +kernel

theorem step361007 : Forces 13 101 14 [1,10,3,0,8,7,9,12,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409870
  decide +kernel

theorem step274961 : Forces 13 101 13 [1,10,3,0,8,7,9,12,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361007
  decide +kernel

theorem step274962 : Forces 13 101 13 [1,10,3,0,8,7,9,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186454 : Forces 13 101 12 [1,10,3,0,8,7,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step274959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274961⟩, True.intro⟩, step274962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116860 : Forces 13 101 11 [1,10,3,0,8,7,9,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186454
  decide +kernel

theorem step116861 : Forces 13 101 11 [1,0,3,10,8,7,9,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116862 : Forces 13 101 11 [1,0,3,0,8,7,9,10,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step116863 : Forces 13 101 11 [1,0,3,0,8,7,9,0,5,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step63195 : Forces 13 101 10 [1,0,3,0,8,7,9,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step116859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116860⟩, True.intro⟩, step116861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116862⟩, True.intro⟩, step116863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63196 : Forces 13 101 10 [1,0,3,0,8,7,0,9,5,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63197 : Forces 13 101 10 [1,0,3,0,8,7,0,0,5,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step29676 : Forces 13 101 9 [1,0,3,0,8,7,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63193⟩, True.intro⟩, step63194⟩, True.intro⟩, True.intro⟩, step63195⟩, step63196⟩, True.intro⟩, step63197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63198 : Forces 13 101 10 [1,0,3,0,0,7,8,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step186455 : Forces 13 101 12 [1,9,3,0,0,7,8,0,5,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step186456 : Forces 13 101 12 [1,9,3,11,0,7,8,0,5,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x325a924c941c420c3c62902946),(1,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step409871 : Forces 13 101 15 [1,9,3,0,11,7,8,0,5,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409872 : Forces 13 101 15 [1,9,3,14,11,7,8,0,5,0,2,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step445387 : Forces 13 101 17 [1,9,3,0,11,7,8,14,5,0,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445388 : Forces 13 101 17 [1,9,3,16,11,7,8,14,5,0,2,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step445389 : Forces 13 101 17 [1,9,3,0,11,7,8,14,5,16,2,4] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step434764 : Forces 13 101 16 [1,9,3,0,11,7,8,14,5,0,2,4] [] Required := by
  refine splitGap ?_ step445387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409873 : Forces 13 101 15 [1,9,3,0,11,7,8,14,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step434764
  decide +kernel

theorem step409874 : Forces 13 101 15 [1,9,3,0,11,7,8,0,5,14,2,4] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step361008 : Forces 13 101 14 [1,9,3,0,11,7,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step409871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409873⟩, True.intro⟩, step409874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274963 : Forces 13 101 13 [1,9,3,0,11,7,8,0,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step361008
  decide +kernel

theorem step186457 : Forces 13 101 12 [1,9,3,0,11,7,8,0,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step274963
  decide +kernel

theorem step186458 : Forces 13 101 12 [1,9,3,0,0,7,8,11,5,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step186459 : Forces 13 101 12 [1,9,3,0,0,7,8,0,5,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116864 : Forces 13 101 11 [1,9,3,0,0,7,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step186455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186456⟩, step186457⟩, True.intro⟩, True.intro⟩, step186458⟩, True.intro⟩, step186459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63199 : Forces 13 101 10 [1,9,3,0,0,7,8,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116864
  decide +kernel

theorem step63200 : Forces 13 101 10 [1,0,3,9,0,7,8,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step116865 : Forces 13 101 11 [1,0,3,0,9,7,8,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step274964 : Forces 13 101 13 [1,10,3,0,9,7,8,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274965 : Forces 13 101 13 [1,10,3,12,9,7,8,0,5,0,2,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step450566 : Forces 13 101 19 [1,10,3,0,9,7,8,12,5,0,2,4] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450567 : Forces 13 101 19 [1,10,3,18,9,7,8,12,5,0,2,4] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step450568 : Forces 13 101 19 [1,10,3,0,9,7,8,12,5,18,2,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step449479 : Forces 13 101 18 [1,10,3,0,9,7,8,12,5,0,2,4] [] Required := by
  refine splitGap ?_ step450566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445390 : Forces 13 101 17 [1,10,3,0,9,7,8,12,5,0,2,4] [] Required := by
  refine advance 7 9 ?_ step449479
  decide +kernel

theorem step434765 : Forces 13 101 16 [1,10,3,0,9,7,8,12,5,0,2,4] [] Required := by
  refine advance 4 6 ?_ step445390
  decide +kernel

theorem step409875 : Forces 13 101 15 [1,10,3,0,9,7,8,12,5,0,2,4] [] Required := by
  refine advance 5 7 ?_ step434765
  decide +kernel

theorem step361009 : Forces 13 101 14 [1,10,3,0,9,7,8,12,5,0,2,4] [] Required := by
  refine advance 0 3 ?_ step409875
  decide +kernel

theorem step274966 : Forces 13 101 13 [1,10,3,0,9,7,8,12,5,0,2,4] [] Required := by
  refine advance 1 3 ?_ step361009
  decide +kernel

theorem step274967 : Forces 13 101 13 [1,10,3,0,9,7,8,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186460 : Forces 13 101 12 [1,10,3,0,9,7,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step274964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274966⟩, True.intro⟩, step274967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116866 : Forces 13 101 11 [1,10,3,0,9,7,8,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186460
  decide +kernel

theorem step116867 : Forces 13 101 11 [1,0,3,10,9,7,8,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116868 : Forces 13 101 11 [1,0,3,0,9,7,8,10,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step116869 : Forces 13 101 11 [1,0,3,0,9,7,8,0,5,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step63201 : Forces 13 101 10 [1,0,3,0,9,7,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step116865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116866⟩, True.intro⟩, step116867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116868⟩, True.intro⟩, step116869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63202 : Forces 13 101 10 [1,0,3,0,0,7,8,9,5,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63203 : Forces 13 101 10 [1,0,3,0,0,7,8,0,5,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step29677 : Forces 13 101 9 [1,0,3,0,0,7,8,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63199⟩, True.intro⟩, step63200⟩, step63201⟩, True.intro⟩, True.intro⟩, step63202⟩, True.intro⟩, step63203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29678 : Forces 13 101 9 [1,0,3,0,0,7,0,8,5,0,2,4] [] Required := by
  refine priced 10000 [(238,p 0x32629231482e49cc4cd1883162882),(238,p 0x32629231482649cc44d1883162882),(238,p 0x3262922d482649cc3cd1883122082),(476,p 0x32629229482649cc3cd1483122082),(477,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step29679 : Forces 13 101 9 [1,0,3,0,0,7,0,0,5,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step13649 : Forces 13 101 8 [1,0,3,0,0,7,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step29673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29674⟩, True.intro⟩, step29675⟩, step29676⟩, True.intro⟩, step29677⟩, step29678⟩, True.intro⟩, step29679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29680 : Forces 13 101 9 [1,0,3,0,0,0,7,0,5,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step29681 : Forces 13 101 9 [1,8,3,0,0,0,7,0,5,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58a41842082102),(1666,p 0x21081a294a)] ?_
  decide +kernel

theorem step29682 : Forces 13 101 9 [1,0,3,8,0,0,7,0,5,0,2,4] [] Required := by
  refine priced 10003 [(103,p 0x32629264c41c9a639481ca3162882),(420,p 0x32629254941c99e394818a3162882),(271,p 0x32629254941c99e294814a3122082),(421,p 0x3262924c941c99e294814a3122082),(234,p 0x3262924c941c79a294814a3122082),(65,p 0x992838f14a50e1882)] ?_
  decide +kernel

theorem step63204 : Forces 13 101 10 [1,0,3,0,8,0,7,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step63205 : Forces 13 101 10 [1,9,3,0,8,0,7,0,5,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step63206 : Forces 13 101 10 [1,0,3,9,8,0,7,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step116870 : Forces 13 101 11 [1,0,3,0,8,9,7,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step274968 : Forces 13 101 13 [1,10,3,0,8,9,7,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274969 : Forces 13 101 13 [1,10,3,12,8,9,7,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step274970 : Forces 13 101 13 [1,10,3,0,8,9,7,12,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step274971 : Forces 13 101 13 [1,10,3,0,8,9,7,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186461 : Forces 13 101 12 [1,10,3,0,8,9,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step274968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274970⟩, True.intro⟩, step274971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116871 : Forces 13 101 11 [1,10,3,0,8,9,7,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186461
  decide +kernel

theorem step116872 : Forces 13 101 11 [1,0,3,10,8,9,7,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116873 : Forces 13 101 11 [1,0,3,0,8,9,7,10,5,0,2,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step116874 : Forces 13 101 11 [1,0,3,0,8,9,7,0,5,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step63207 : Forces 13 101 10 [1,0,3,0,8,9,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step116870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116871⟩, True.intro⟩, step116872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116873⟩, True.intro⟩, step116874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63208 : Forces 13 101 10 [1,0,3,0,8,0,7,9,5,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63209 : Forces 13 101 10 [1,0,3,0,8,0,7,0,5,9,2,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step29683 : Forces 13 101 9 [1,0,3,0,8,0,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63205⟩, True.intro⟩, step63206⟩, True.intro⟩, step63207⟩, True.intro⟩, step63208⟩, True.intro⟩, step63209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63210 : Forces 13 101 10 [1,0,3,0,0,8,7,0,5,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step63211 : Forces 13 101 10 [1,9,3,0,0,8,7,0,5,0,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step63212 : Forces 13 101 10 [1,0,3,9,0,8,7,0,5,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step116875 : Forces 13 101 11 [1,0,3,0,9,8,7,0,5,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step274972 : Forces 13 101 13 [1,10,3,0,9,8,7,0,5,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step274973 : Forces 13 101 13 [1,10,3,12,9,8,7,0,5,0,2,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step274974 : Forces 13 101 13 [1,10,3,0,9,8,7,12,5,0,2,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step274975 : Forces 13 101 13 [1,10,3,0,9,8,7,0,5,12,2,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step186462 : Forces 13 101 12 [1,10,3,0,9,8,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step274972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274974⟩, True.intro⟩, step274975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116876 : Forces 13 101 11 [1,10,3,0,9,8,7,0,5,0,2,4] [] Required := by
  refine advance 0 2 ?_ step186462
  decide +kernel

theorem step116877 : Forces 13 101 11 [1,0,3,10,9,8,7,0,5,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116878 : Forces 13 101 11 [1,0,3,0,9,8,7,10,5,0,2,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step116879 : Forces 13 101 11 [1,0,3,0,9,8,7,0,5,10,2,4] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step63213 : Forces 13 101 10 [1,0,3,0,9,8,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step116875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116876⟩, True.intro⟩, step116877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116878⟩, True.intro⟩, step116879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63214 : Forces 13 101 10 [1,0,3,0,0,8,7,9,5,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63215 : Forces 13 101 10 [1,0,3,0,0,8,7,0,5,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step29684 : Forces 13 101 9 [1,0,3,0,0,8,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step63210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63211⟩, True.intro⟩, step63212⟩, step63213⟩, True.intro⟩, True.intro⟩, step63214⟩, True.intro⟩, step63215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29685 : Forces 13 101 9 [1,0,3,0,0,0,7,8,5,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step29686 : Forces 13 101 9 [1,0,3,0,0,0,7,0,5,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step13650 : Forces 13 101 8 [1,0,3,0,0,0,7,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step29680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29681⟩, True.intro⟩, step29682⟩, step29683⟩, step29684⟩, True.intro⟩, step29685⟩, True.intro⟩, step29686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13651 : Forces 13 101 8 [1,0,3,0,0,0,0,7,5,0,2,4] [] Required := by
  refine priced 10003 [(263,p 0x64c52462905d34cd1883162882),(526,p 0x64c52462904d344d1883162882),(264,p 0x64c52462904d33cb1483122082),(263,p 0x44f2c910830e1882),(263,p 0x3cd14a50e1882)] ?_
  decide +kernel

theorem step13652 : Forces 13 101 8 [1,0,3,0,0,0,0,0,5,7,2,4] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step6454 : Forces 13 101 7 [1,0,3,0,0,0,0,0,5,0,2,4] [] Required := by
  refine splitGap ?_ step13645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13646⟩, True.intro⟩, step13647⟩, step13648⟩, step13649⟩, step13650⟩, step13651⟩, True.intro⟩, step13652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2529 : Forces 13 101 6 [1,0,3,0,0,0,0,0,5,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6454
  decide +kernel

theorem step2530 : Forces 13 101 6 [1,0,3,0,0,0,0,0,0,5,2,4] [] Required := by
  refine priced 10000 [(714,p 0x65955144d1883122082),(1429,p 0x55144f34b10830e1882)] ?_
  decide +kernel

theorem step838 : Forces 13 101 5 [1,0,0,3,0,0,0,0,0,0,2,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5996594d34472905962882),(1,p 0xc98c5996534d13c62904922082),(1,p 0xc98c5994d344f34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
