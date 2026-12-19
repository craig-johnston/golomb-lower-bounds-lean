import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6133 : Forces 13 101 7 [1,0,4,0,0,0,0,0,2,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step6134 : Forces 13 101 7 [1,6,4,0,0,0,0,0,2,0,5,3] [] Required := by
  refine priced 10003 [(286,p 0x64c524ba699e68a41852082902),(285,p 0x64c524ba699e68a41842082102),(286,p 0x64c524aa699e68a41842082102),(572,p 0x64c5249a679e58a41842082102),(1142,p 0x2279a294a),(286,p 0x1a294a)] ?_
  decide +kernel

theorem step6135 : Forces 13 101 7 [1,0,4,6,0,0,0,0,2,0,5,3] [] Required := by
  refine priced 10000 [(493,p 0x64c524ca699e394818a3162882),(132,p 0x64c524aa699e394818a3162882),(33,p 0x64c524aa699e314818a3162882),(164,p 0x64c524aa699e314814a3122082),(296,p 0x64c524aa699a314814a3122082),(198,p 0x3262924d344d18a4122082),(197,p 0x113cd14a50e1882),(658,p 0x39ce)] ?_
  decide +kernel

theorem step13141 : Forces 13 101 8 [1,0,4,0,6,0,0,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step13142 : Forces 13 101 8 [1,7,4,0,6,0,0,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13143 : Forces 13 101 8 [1,0,4,7,6,0,0,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step61236 : Forces 13 101 10 [1,0,4,0,6,7,0,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step61237 : Forces 13 101 10 [1,9,4,0,6,7,0,0,2,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61238 : Forces 13 101 10 [1,0,4,9,6,7,0,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step113985 : Forces 13 101 11 [1,0,4,0,6,7,9,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step269707 : Forces 13 101 13 [1,10,4,0,6,7,9,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269708 : Forces 13 101 13 [1,10,4,12,6,7,9,0,2,0,5,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step269709 : Forces 13 101 13 [1,10,4,0,6,7,9,12,2,0,5,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269710 : Forces 13 101 13 [1,10,4,0,6,7,9,0,2,12,5,3] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step181918 : Forces 13 101 12 [1,10,4,0,6,7,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269709⟩, True.intro⟩, step269710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113986 : Forces 13 101 11 [1,10,4,0,6,7,9,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step181918
  decide +kernel

theorem step113987 : Forces 13 101 11 [1,0,4,10,6,7,9,0,2,0,5,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step113988 : Forces 13 101 11 [1,0,4,0,6,7,9,10,2,0,5,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step113989 : Forces 13 101 11 [1,0,4,0,6,7,9,0,2,10,5,3] [] Required := by
  refine priced 10 [(1,p 0x13250710830b1483122082),(1,p 0x13250710830b14830e1882)] ?_
  decide +kernel

theorem step61239 : Forces 13 101 10 [1,0,4,0,6,7,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step113985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113986⟩, True.intro⟩, step113987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113988⟩, True.intro⟩, step113989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61240 : Forces 13 101 10 [1,0,4,0,6,7,0,9,2,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step61241 : Forces 13 101 10 [1,0,4,0,6,7,0,0,2,9,5,3] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step28728 : Forces 13 101 9 [1,0,4,0,6,7,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61237⟩, True.intro⟩, step61238⟩, True.intro⟩, True.intro⟩, step61239⟩, step61240⟩, True.intro⟩, step61241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13144 : Forces 13 101 8 [1,0,4,0,6,7,0,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28728
  decide +kernel

theorem step61242 : Forces 13 101 10 [1,0,4,0,6,0,7,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step181919 : Forces 13 101 12 [1,9,4,0,6,0,7,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181920 : Forces 13 101 12 [1,9,4,11,6,0,7,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step269711 : Forces 13 101 13 [1,9,4,0,6,11,7,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269712 : Forces 13 101 13 [1,9,4,12,6,11,7,0,2,0,5,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step269713 : Forces 13 101 13 [1,9,4,0,6,11,7,12,2,0,5,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269714 : Forces 13 101 13 [1,9,4,0,6,11,7,0,2,12,5,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step181921 : Forces 13 101 12 [1,9,4,0,6,11,7,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269713⟩, True.intro⟩, step269714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181922 : Forces 13 101 12 [1,9,4,0,6,0,7,11,2,0,5,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181923 : Forces 13 101 12 [1,9,4,0,6,0,7,0,2,11,5,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step113990 : Forces 13 101 11 [1,9,4,0,6,0,7,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step181919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181920⟩, True.intro⟩, step181921⟩, True.intro⟩, step181922⟩, True.intro⟩, step181923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61243 : Forces 13 101 10 [1,9,4,0,6,0,7,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step113990
  decide +kernel

theorem step61244 : Forces 13 101 10 [1,0,4,9,6,0,7,0,2,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step61245 : Forces 13 101 10 [1,0,4,0,6,9,7,0,2,0,5,3] [] Required := by
  refine priced 50 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x193149325a0e250612828f1c83162882),(1,p 0x19314932520e250612828f1c83162882),(3,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step61246 : Forces 13 101 10 [1,0,4,0,6,0,7,9,2,0,5,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61247 : Forces 13 101 10 [1,0,4,0,6,0,7,0,2,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28729 : Forces 13 101 9 [1,0,4,0,6,0,7,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61243⟩, True.intro⟩, step61244⟩, True.intro⟩, step61245⟩, True.intro⟩, step61246⟩, True.intro⟩, step61247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13145 : Forces 13 101 8 [1,0,4,0,6,0,7,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28729
  decide +kernel

theorem step13146 : Forces 13 101 8 [1,0,4,0,6,0,0,7,2,0,5,3] [] Required := by
  refine priced 9999 [(89,p 0x326292314832a9262911883162882),(179,p 0x326292314832a92628d1883162882),(89,p 0x32629231482a992628d1883162882),(625,p 0x326292314826990628d1883162882),(89,p 0x4d118c50e1882)] ?_
  decide +kernel

theorem step13147 : Forces 13 101 8 [1,0,4,0,6,0,0,0,2,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step6136 : Forces 13 101 7 [1,0,4,0,6,0,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13142⟩, True.intro⟩, step13143⟩, True.intro⟩, step13144⟩, step13145⟩, step13146⟩, True.intro⟩, step13147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13148 : Forces 13 101 8 [1,0,4,0,0,6,0,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step13149 : Forces 13 101 8 [1,7,4,0,0,6,0,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13150 : Forces 13 101 8 [1,0,4,7,0,6,0,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step61248 : Forces 13 101 10 [1,0,4,0,7,6,0,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step61249 : Forces 13 101 10 [1,9,4,0,7,6,0,0,2,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61250 : Forces 13 101 10 [1,0,4,9,7,6,0,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step113991 : Forces 13 101 11 [1,0,4,0,7,6,9,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step113992 : Forces 13 101 11 [1,10,4,0,7,6,9,0,2,0,5,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113993 : Forces 13 101 11 [1,0,4,10,7,6,9,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step113994 : Forces 13 101 11 [1,0,4,0,7,6,9,10,2,0,5,3] [] Required := by
  refine priced 10002 [(411,p 0x326292314814a38d1883162882),(222,p 0x19314918a40d1883162882),(126,p 0x19314916a40d1483162882),(159,p 0x192d4914a40b1483162882),(633,p 0x18a50910830e1882),(31,p 0x294a0e1882)] ?_
  decide +kernel

theorem step113995 : Forces 13 101 11 [1,0,4,0,7,6,9,0,2,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step61251 : Forces 13 101 10 [1,0,4,0,7,6,9,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step113991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113992⟩, True.intro⟩, step113993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113994⟩, True.intro⟩, step113995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61252 : Forces 13 101 10 [1,0,4,0,7,6,0,9,2,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step61253 : Forces 13 101 10 [1,0,4,0,7,6,0,0,2,9,5,3] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step28730 : Forces 13 101 9 [1,0,4,0,7,6,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61249⟩, True.intro⟩, step61250⟩, True.intro⟩, True.intro⟩, step61251⟩, step61252⟩, True.intro⟩, step61253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13151 : Forces 13 101 8 [1,0,4,0,7,6,0,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28730
  decide +kernel

theorem step61254 : Forces 13 101 10 [1,0,4,0,0,6,7,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step61255 : Forces 13 101 10 [1,9,4,0,0,6,7,0,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61256 : Forces 13 101 10 [1,0,4,9,0,6,7,0,2,0,5,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step113996 : Forces 13 101 11 [1,0,4,0,9,6,7,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step113997 : Forces 13 101 11 [1,10,4,0,9,6,7,0,2,0,5,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step113998 : Forces 13 101 11 [1,0,4,10,9,6,7,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step113999 : Forces 13 101 11 [1,0,4,0,9,6,7,10,2,0,5,3] [] Required := by
  refine priced 40 [(4,p 0xc98a48f1483122082),(2,p 0xc98a48b10830e1882),(1,p 0xc94a48910830e1882)] ?_
  decide +kernel

theorem step114000 : Forces 13 101 11 [1,0,4,0,9,6,7,0,2,10,5,3] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step61257 : Forces 13 101 10 [1,0,4,0,9,6,7,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step113996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113997⟩, True.intro⟩, step113998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113999⟩, True.intro⟩, step114000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61258 : Forces 13 101 10 [1,0,4,0,0,6,7,9,2,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x3262923cb1483122082),(1,p 0x3252923cb14830e1882)] ?_
  decide +kernel

theorem step61259 : Forces 13 101 10 [1,0,4,0,0,6,7,0,2,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step28731 : Forces 13 101 9 [1,0,4,0,0,6,7,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61255⟩, True.intro⟩, step61256⟩, step61257⟩, True.intro⟩, True.intro⟩, step61258⟩, True.intro⟩, step61259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13152 : Forces 13 101 8 [1,0,4,0,0,6,7,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28731
  decide +kernel

theorem step13153 : Forces 13 101 8 [1,0,4,0,0,6,0,7,2,0,5,3] [] Required := by
  refine priced 10004 [(732,p 0x32629231482649cc4cd1883162882),(488,p 0x32629229482649cc3cb1083122082),(609,p 0xa1082)] ?_
  decide +kernel

theorem step13154 : Forces 13 101 8 [1,0,4,0,0,6,0,0,2,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step6137 : Forces 13 101 7 [1,0,4,0,0,6,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13149⟩, True.intro⟩, step13150⟩, step13151⟩, True.intro⟩, step13152⟩, step13153⟩, True.intro⟩, step13154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13155 : Forces 13 101 8 [1,0,4,0,0,0,6,0,2,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step13156 : Forces 13 101 8 [1,7,4,0,0,0,6,0,2,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step13157 : Forces 13 101 8 [1,0,4,7,0,0,6,0,2,0,5,3] [] Required := by
  refine priced 10000 [(169,p 0x32629264c41c9a639481ca31e3882),(170,p 0x32629264b41c9a239481ca3162882),(1017,p 0x3262924c941c89e294814a3122082),(127,p 0x264a0e18c60e1882)] ?_
  decide +kernel

theorem step61260 : Forces 13 101 10 [1,0,4,0,7,0,6,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step181924 : Forces 13 101 12 [1,9,4,0,7,0,6,0,2,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181925 : Forces 13 101 12 [1,9,4,11,7,0,6,0,2,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269715 : Forces 13 101 13 [1,9,4,0,7,11,6,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269716 : Forces 13 101 13 [1,9,4,12,7,11,6,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step269717 : Forces 13 101 13 [1,9,4,0,7,11,6,12,2,0,5,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269718 : Forces 13 101 13 [1,9,4,0,7,11,6,0,2,12,5,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step181926 : Forces 13 101 12 [1,9,4,0,7,11,6,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269717⟩, True.intro⟩, step269718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181927 : Forces 13 101 12 [1,9,4,0,7,0,6,11,2,0,5,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181928 : Forces 13 101 12 [1,9,4,0,7,0,6,0,2,11,5,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114001 : Forces 13 101 11 [1,9,4,0,7,0,6,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step181924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181925⟩, True.intro⟩, step181926⟩, True.intro⟩, step181927⟩, True.intro⟩, step181928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61261 : Forces 13 101 10 [1,9,4,0,7,0,6,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step114001
  decide +kernel

theorem step61262 : Forces 13 101 10 [1,0,4,9,7,0,6,0,2,0,5,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step61263 : Forces 13 101 10 [1,0,4,0,7,9,6,0,2,0,5,3] [] Required := by
  refine priced 50 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x193149325a0e250612828f1c83162882),(1,p 0x19314932520e250612828f1c83162882),(3,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step61264 : Forces 13 101 10 [1,0,4,0,7,0,6,9,2,0,5,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61265 : Forces 13 101 10 [1,0,4,0,7,0,6,0,2,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28732 : Forces 13 101 9 [1,0,4,0,7,0,6,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61261⟩, True.intro⟩, step61262⟩, True.intro⟩, step61263⟩, True.intro⟩, step61264⟩, True.intro⟩, step61265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13158 : Forces 13 101 8 [1,0,4,0,7,0,6,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28732
  decide +kernel

theorem step61266 : Forces 13 101 10 [1,0,4,0,0,7,6,0,2,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step61267 : Forces 13 101 10 [1,9,4,0,0,7,6,0,2,0,5,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61268 : Forces 13 101 10 [1,0,4,9,0,7,6,0,2,0,5,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step114002 : Forces 13 101 11 [1,0,4,0,9,7,6,0,2,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step269719 : Forces 13 101 13 [1,10,4,0,9,7,6,0,2,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269720 : Forces 13 101 13 [1,10,4,12,9,7,6,0,2,0,5,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step269721 : Forces 13 101 13 [1,10,4,0,9,7,6,12,2,0,5,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269722 : Forces 13 101 13 [1,10,4,0,9,7,6,0,2,12,5,3] [] Required := by
  refine collision 4 7 8 12 22 ?_
  decide +kernel

theorem step181929 : Forces 13 101 12 [1,10,4,0,9,7,6,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step269719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269721⟩, True.intro⟩, step269722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114003 : Forces 13 101 11 [1,10,4,0,9,7,6,0,2,0,5,3] [] Required := by
  refine advance 0 2 ?_ step181929
  decide +kernel

theorem step114004 : Forces 13 101 11 [1,0,4,10,9,7,6,0,2,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step114005 : Forces 13 101 11 [1,0,4,0,9,7,6,10,2,0,5,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step114006 : Forces 13 101 11 [1,0,4,0,9,7,6,0,2,10,5,3] [] Required := by
  refine priced 10 [(1,p 0x13250710830b1483122082),(1,p 0x13250710830b14830e1882)] ?_
  decide +kernel

theorem step61269 : Forces 13 101 10 [1,0,4,0,9,7,6,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step114002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114003⟩, True.intro⟩, step114004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114005⟩, True.intro⟩, step114006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61270 : Forces 13 101 10 [1,0,4,0,0,7,6,9,2,0,5,3] [] Required := by
  refine priced 10003 [(435,p 0x19314918a40c51c628c4d120831a3082),(652,p 0x629434b10830e1882),(217,p 0x62942c910830e1882),(218,p 0x5a942c910830e1882),(217,p 0x16a50b10840e1882)] ?_
  decide +kernel

theorem step61271 : Forces 13 101 10 [1,0,4,0,0,7,6,0,2,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step28733 : Forces 13 101 9 [1,0,4,0,0,7,6,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step61266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61267⟩, True.intro⟩, step61268⟩, step61269⟩, True.intro⟩, True.intro⟩, step61270⟩, True.intro⟩, step61271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13159 : Forces 13 101 8 [1,0,4,0,0,7,6,0,2,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28733
  decide +kernel

theorem step13160 : Forces 13 101 8 [1,0,4,0,0,0,6,7,2,0,5,3] [] Required := by
  refine priced 5000 [(254,p 0x326292314818a3954cf1c83162882),(117,p 0x326292314818a39344b1483162882),(293,p 0x14a5112c910830e1882),(215,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step13161 : Forces 13 101 8 [1,0,4,0,0,0,6,0,2,7,5,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step6138 : Forces 13 101 7 [1,0,4,0,0,0,6,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step13155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13156⟩, True.intro⟩, step13157⟩, step13158⟩, step13159⟩, True.intro⟩, step13160⟩, True.intro⟩, step13161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6139 : Forces 13 101 7 [1,0,4,0,0,0,0,6,2,0,5,3] [] Required := by
  refine collision 7 9 10 12 8 ?_
  decide +kernel

theorem step6140 : Forces 13 101 7 [1,0,4,0,0,0,0,0,2,6,5,3] [] Required := by
  refine collision 8 10 10 12 8 ?_
  decide +kernel

theorem step2365 : Forces 13 101 6 [1,0,4,0,0,0,0,0,2,0,5,3] [] Required := by
  refine splitGap ?_ step6133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6134⟩, True.intro⟩, step6135⟩, step6136⟩, step6137⟩, step6138⟩, step6139⟩, True.intro⟩, step6140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step779 : Forces 13 101 5 [1,0,0,4,0,0,0,0,2,0,0,3] [] Required := by
  refine priced 10000 [(303,p 0x32c98a4995533c72906962882),(152,p 0x32c98a4994d33c72905962882),(151,p 0x32c98a4974d33c72905962882),(152,p 0x32c98a4974d33c72905922082),(454,p 0x32c98a4954d33c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2366 : Forces 13 101 6 [1,0,0,0,4,0,0,0,2,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d320c51e5962882),(1,p 0x32c98a4934d11cc51a4922082),(1,p 0xc98a51344f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
