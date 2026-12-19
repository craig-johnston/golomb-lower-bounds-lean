import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20967 : Forces 13 101 8 [3,0,1,0,0,0,0,0,5,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step20968 : Forces 13 101 8 [3,7,1,0,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(185,p 0x64c524ca689e68a41842082102),(185,p 0x64c5249a689e68a41842082102),(186,p 0x64c5249a689e58a41842082102),(555,p 0x64c5249a689a58a41842082102),(185,p 0x64b52499e79a58a41842082102),(371,p 0x64b52499e79a58841842082102),(2777,p 0x2279a294a)] ?_
  decide +kernel

theorem step20969 : Forces 13 101 8 [3,0,1,7,0,0,0,0,5,0,4,2] [] Required := by
  refine priced 10004 [(198,p 0x64c524cb2ba2414820a31a3082),(39,p 0x64c524cae99e39481ca3162882),(237,p 0x64c524baa89e314818a3162882),(40,p 0x64c524ba689e314818a3122082),(277,p 0x64c5249a689e314814a3122082),(39,p 0x64c5249a689a314814a3122082),(296,p 0x64a5249a289a294814a3122082),(317,p 0x3252924d144d14a4122082)] ?_
  decide +kernel

theorem step48065 : Forces 13 101 9 [3,0,1,0,7,0,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step48066 : Forces 13 101 9 [3,8,1,0,7,0,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x32629265344831468c41852082902),(666,p 0x1931492699e398a2c520c2104),(1334,p 0x89e318c),(666,p 0x1e318c)] ?_
  decide +kernel

theorem step48067 : Forces 13 101 9 [3,0,1,8,7,0,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step98315 : Forces 13 101 10 [3,0,1,0,7,8,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step251196 : Forces 13 101 12 [3,9,1,0,7,8,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step251197 : Forces 13 101 12 [3,9,1,11,7,8,0,0,5,0,4,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step431768 : Forces 13 101 15 [3,9,1,0,7,8,11,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431769 : Forces 13 101 15 [3,9,1,14,7,8,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step431770 : Forces 13 101 15 [3,9,1,0,7,8,11,14,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step431771 : Forces 13 101 15 [3,9,1,0,7,8,11,0,5,14,4,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step403222 : Forces 13 101 14 [3,9,1,0,7,8,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step431768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431770⟩, True.intro⟩, step431771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347839 : Forces 13 101 13 [3,9,1,0,7,8,11,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step403222
  decide +kernel

theorem step251198 : Forces 13 101 12 [3,9,1,0,7,8,11,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step347839
  decide +kernel

theorem step251199 : Forces 13 101 12 [3,9,1,0,7,8,0,11,5,0,4,2] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c520a92730839468c41852082902),(357,p 0xc98a48c520a92730839468c41852082102),(357,p 0xc98a48b520992730839468c41852082102),(715,p 0x39ce)] ?_
  decide +kernel

theorem step251200 : Forces 13 101 12 [3,9,1,0,7,8,0,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step164245 : Forces 13 101 11 [3,9,1,0,7,8,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step251196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251197⟩, True.intro⟩, True.intro⟩, step251198⟩, step251199⟩, True.intro⟩, step251200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98316 : Forces 13 101 10 [3,9,1,0,7,8,0,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step164245
  decide +kernel

theorem step98317 : Forces 13 101 10 [3,0,1,9,7,8,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step164246 : Forces 13 101 11 [3,0,1,0,7,8,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step347840 : Forces 13 101 13 [3,10,1,0,7,8,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step347841 : Forces 13 101 13 [3,10,1,12,7,8,9,0,5,0,4,2] [] Required := by
  refine collision 0 2 2 4 13 ?_
  decide +kernel

theorem step347842 : Forces 13 101 13 [3,10,1,0,7,8,9,12,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step347843 : Forces 13 101 13 [3,10,1,0,7,8,9,0,5,12,4,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step251201 : Forces 13 101 12 [3,10,1,0,7,8,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step347840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347842⟩, True.intro⟩, step347843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164247 : Forces 13 101 11 [3,10,1,0,7,8,9,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step251201
  decide +kernel

theorem step164248 : Forces 13 101 11 [3,0,1,10,7,8,9,0,5,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step164249 : Forces 13 101 11 [3,0,1,0,7,8,9,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step164250 : Forces 13 101 11 [3,0,1,0,7,8,9,0,5,10,4,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step98318 : Forces 13 101 10 [3,0,1,0,7,8,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step164246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step164247⟩, True.intro⟩, step164248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164249⟩, True.intro⟩, step164250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98319 : Forces 13 101 10 [3,0,1,0,7,8,0,9,5,0,4,2] [] Required := by
  refine priced 10000 [(1000,p 0x19314918a41324e612728d1883162882),(111,p 0xc98a4911ce60e1882),(333,p 0x14a50f1ce60e1882)] ?_
  decide +kernel

theorem step98320 : Forces 13 101 10 [3,0,1,0,7,8,0,0,5,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step48068 : Forces 13 101 9 [3,0,1,0,7,8,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step98315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98316⟩, True.intro⟩, step98317⟩, True.intro⟩, True.intro⟩, step98318⟩, step98319⟩, True.intro⟩, step98320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98321 : Forces 13 101 10 [3,0,1,0,7,0,8,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step98322 : Forces 13 101 10 [3,9,1,0,7,0,8,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e44731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step98323 : Forces 13 101 10 [3,0,1,9,7,0,8,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step98324 : Forces 13 101 10 [3,0,1,0,7,9,8,0,5,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x19314932520e250612828f1c831a2882),(454,p 0xc98a493250710830b1483121882),(455,p 0xc98a493250710830b14830e1882)] ?_
  decide +kernel

theorem step98325 : Forces 13 101 10 [3,0,1,0,7,0,8,9,5,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98326 : Forces 13 101 10 [3,0,1,0,7,0,8,0,5,9,4,2] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step48069 : Forces 13 101 9 [3,0,1,0,7,0,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step98321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98322⟩, True.intro⟩, step98323⟩, True.intro⟩, step98324⟩, True.intro⟩, step98325⟩, True.intro⟩, step98326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48070 : Forces 13 101 9 [3,0,1,0,7,0,0,8,5,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48071 : Forces 13 101 9 [3,0,1,0,7,0,0,0,5,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step20970 : Forces 13 101 8 [3,0,1,0,7,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step48065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48066⟩, True.intro⟩, step48067⟩, True.intro⟩, step48068⟩, step48069⟩, step48070⟩, True.intro⟩, step48071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48072 : Forces 13 101 9 [3,0,1,0,0,7,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step48073 : Forces 13 101 9 [3,8,1,0,0,7,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(435,p 0x32629265324e61e68c41852082902),(869,p 0x3262924d320e61e58a41842082102),(218,p 0xc94a4933c73986922106),(1304,p 0x44739c294a)] ?_
  decide +kernel

theorem step48074 : Forces 13 101 9 [3,0,1,8,0,7,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1250,p 0x32629255324e61e314818a3122082),(313,p 0x3252924d11ce61a294814a3122082),(312,p 0x44739c1884)] ?_
  decide +kernel

theorem step98327 : Forces 13 101 10 [3,0,1,0,8,7,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step251202 : Forces 13 101 12 [3,9,1,0,8,7,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step251203 : Forces 13 101 12 [3,9,1,11,8,7,0,0,5,0,4,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step431772 : Forces 13 101 15 [3,9,1,0,8,7,11,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431773 : Forces 13 101 15 [3,9,1,14,8,7,11,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step449180 : Forces 13 101 17 [3,9,1,0,8,7,11,14,5,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449181 : Forces 13 101 17 [3,9,1,16,8,7,11,14,5,0,4,2] [] Required := by
  refine collision 2 5 6 8 25 ?_
  decide +kernel

theorem step449182 : Forces 13 101 17 [3,9,1,0,8,7,11,14,5,16,4,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step444378 : Forces 13 101 16 [3,9,1,0,8,7,11,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step449180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431774 : Forces 13 101 15 [3,9,1,0,8,7,11,14,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step444378
  decide +kernel

theorem step431775 : Forces 13 101 15 [3,9,1,0,8,7,11,0,5,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step403223 : Forces 13 101 14 [3,9,1,0,8,7,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step431772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431774⟩, True.intro⟩, step431775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347844 : Forces 13 101 13 [3,9,1,0,8,7,11,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step403223
  decide +kernel

theorem step251204 : Forces 13 101 12 [3,9,1,0,8,7,11,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step347844
  decide +kernel

theorem step251205 : Forces 13 101 12 [3,9,1,0,8,7,0,11,5,0,4,2] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c520a92730839468c41852082902),(357,p 0xc98a48c520a92730839468c41852082102),(357,p 0xc98a48b520992730839468c41852082102),(715,p 0x39ce)] ?_
  decide +kernel

theorem step251206 : Forces 13 101 12 [3,9,1,0,8,7,0,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step164251 : Forces 13 101 11 [3,9,1,0,8,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step251202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251203⟩, True.intro⟩, True.intro⟩, step251204⟩, step251205⟩, True.intro⟩, step251206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98328 : Forces 13 101 10 [3,9,1,0,8,7,0,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step164251
  decide +kernel

theorem step98329 : Forces 13 101 10 [3,0,1,9,8,7,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step164252 : Forces 13 101 11 [3,0,1,0,8,7,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step347845 : Forces 13 101 13 [3,10,1,0,8,7,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step347846 : Forces 13 101 13 [3,10,1,12,8,7,9,0,5,0,4,2] [] Required := by
  refine collision 0 2 2 4 13 ?_
  decide +kernel

theorem step347847 : Forces 13 101 13 [3,10,1,0,8,7,9,12,5,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52068c41852082102)] ?_
  decide +kernel

theorem step347848 : Forces 13 101 13 [3,10,1,0,8,7,9,0,5,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step251207 : Forces 13 101 12 [3,10,1,0,8,7,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step347845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347847⟩, True.intro⟩, step347848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164253 : Forces 13 101 11 [3,10,1,0,8,7,9,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step251207
  decide +kernel

theorem step164254 : Forces 13 101 11 [3,0,1,10,8,7,9,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step164255 : Forces 13 101 11 [3,0,1,0,8,7,9,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step164256 : Forces 13 101 11 [3,0,1,0,8,7,9,0,5,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step98330 : Forces 13 101 10 [3,0,1,0,8,7,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step164252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step164253⟩, True.intro⟩, step164254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164255⟩, True.intro⟩, step164256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98331 : Forces 13 101 10 [3,0,1,0,8,7,0,9,5,0,4,2] [] Required := by
  refine priced 10000 [(1000,p 0x19314918a41324e612728d1883162882),(111,p 0xc98a4911ce60e1882),(333,p 0x14a50f1ce60e1882)] ?_
  decide +kernel

theorem step98332 : Forces 13 101 10 [3,0,1,0,8,7,0,0,5,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step48075 : Forces 13 101 9 [3,0,1,0,8,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step98327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98328⟩, True.intro⟩, step98329⟩, True.intro⟩, True.intro⟩, step98330⟩, step98331⟩, True.intro⟩, step98332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98333 : Forces 13 101 10 [3,0,1,0,0,7,8,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step98334 : Forces 13 101 10 [3,9,1,0,0,7,8,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step98335 : Forces 13 101 10 [3,0,1,9,0,7,8,0,5,0,4,2] [] Required := by
  refine priced 10005 [(109,p 0x19314932620e2d0626494824a31e3882),(217,p 0x193149264a0e25061e314818a3162082),(1196,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step164257 : Forces 13 101 11 [3,0,1,0,9,7,8,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step347849 : Forces 13 101 13 [3,10,1,0,9,7,8,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step347850 : Forces 13 101 13 [3,10,1,12,9,7,8,0,5,0,4,2] [] Required := by
  refine collision 0 2 2 4 13 ?_
  decide +kernel

theorem step347851 : Forces 13 101 13 [3,10,1,0,9,7,8,12,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48a52068c41842082102),(1,p 0x3262922c520c2104)] ?_
  decide +kernel

theorem step347852 : Forces 13 101 13 [3,10,1,0,9,7,8,0,5,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step251208 : Forces 13 101 12 [3,10,1,0,9,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step347849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347851⟩, True.intro⟩, step347852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164258 : Forces 13 101 11 [3,10,1,0,9,7,8,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step251208
  decide +kernel

theorem step164259 : Forces 13 101 11 [3,0,1,10,9,7,8,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step164260 : Forces 13 101 11 [3,0,1,0,9,7,8,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step164261 : Forces 13 101 11 [3,0,1,0,9,7,8,0,5,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step98336 : Forces 13 101 10 [3,0,1,0,9,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step164257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step164258⟩, True.intro⟩, step164259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164260⟩, True.intro⟩, step164261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98337 : Forces 13 101 10 [3,0,1,0,0,7,8,9,5,0,4,2] [] Required := by
  refine priced 10003 [(556,p 0x64c524629044d1883162882),(555,p 0x3262923cb1483122082),(556,p 0x62943c910830e1882)] ?_
  decide +kernel

theorem step98338 : Forces 13 101 10 [3,0,1,0,0,7,8,0,5,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step48076 : Forces 13 101 9 [3,0,1,0,0,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step98333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98334⟩, True.intro⟩, step98335⟩, step98336⟩, True.intro⟩, True.intro⟩, step98337⟩, True.intro⟩, step98338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48077 : Forces 13 101 9 [3,0,1,0,0,7,0,8,5,0,4,2] [] Required := by
  refine priced 10001 [(167,p 0x32629231482649cc4cd1883162882),(500,p 0x32629231482649cc4cd1883162082),(166,p 0x32629231482649cc3cd1883162082),(334,p 0x32629229482649cc3cb1483122082),(166,p 0x294a2239cc2c910830e1882)] ?_
  decide +kernel

theorem step48078 : Forces 13 101 9 [3,0,1,0,0,7,0,0,5,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step20971 : Forces 13 101 8 [3,0,1,0,0,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step48072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48073⟩, True.intro⟩, step48074⟩, step48075⟩, True.intro⟩, step48076⟩, step48077⟩, True.intro⟩, step48078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20972 : Forces 13 101 8 [3,0,1,0,0,0,7,0,5,0,4,2] [] Required := by
  refine priced 9998 [(312,p 0x64c524c9683934cf1c83162882),(313,p 0x64c52499283933cb1483122082),(469,p 0x64c52499283913cb1483122082),(312,p 0x64c52499283913cb1483121882),(156,p 0x10840d14a50e1882),(313,p 0x3452941884)] ?_
  decide +kernel

theorem step20973 : Forces 13 101 8 [3,0,1,0,0,0,0,7,5,0,4,2] [] Required := by
  refine priced 10000 [(909,p 0x64c524629055344d1883162882),(227,p 0x3252924d13491083122082),(228,p 0x44f18a50e1882)] ?_
  decide +kernel

theorem step20974 : Forces 13 101 8 [3,0,1,0,0,0,0,0,5,7,4,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step9441 : Forces 13 101 7 [3,0,1,0,0,0,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step20967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20968⟩, True.intro⟩, step20969⟩, step20970⟩, step20971⟩, step20972⟩, step20973⟩, True.intro⟩, step20974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3633 : Forces 13 101 6 [3,0,1,0,0,0,0,0,5,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9441
  decide +kernel

theorem step3634 : Forces 13 101 6 [3,0,1,0,0,0,0,0,0,5,4,2] [] Required := by
  refine priced 10000 [(48,p 0x6595d54d120831a3082),(104,p 0x6595d54cf1c831a3082),(48,p 0x6595d544f1c831a3082),(19,p 0x6595d144f1c83162882),(200,p 0x6595d144d1883162882),(200,p 0x65955144d1883162882),(19,p 0x65755144d1883162882),(19,p 0x6574513cd1483162882),(57,p 0x6574513cb1483122082),(38,p 0x6554513cb1483122082),(19,p 0x55545134b1483122082),(915,p 0x55144f34910830e1882)] ?_
  decide +kernel

theorem step271 : Forces 13 101 4 [0,3,1,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 10001 [(251,p 0x65965955344d18830c410b),(171,p 0x6596594d344d18830c410b),(251,p 0x6596554d13cb14830a410b),(164,p 0x6596534d13cb14830a4109),(178,p 0x6595534d13cb1083084109),(98,p 0x65955345134b1083084109),(7,p 0x65955345134b1083084107),(171,p 0x6595534513491083084107),(181,p 0xcb2aa689e6884207),(101,p 0xcb29a689e6884207),(4,p 0x32ca68a278c5287),(177,p 0x32ba68a278c5287),(321,p 0x62d625291e68a5287),(1988,p 0x3)] ?_
  decide +kernel

theorem step272 : Forces 13 101 4 [0,0,1,3,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6596594d344729029462cb),(1,p 0x32cb29a689e3148249),(1,p 0x32ca69a279a29481c7),(6,p 0x3)] ?_
  decide +kernel

theorem step273 : Forces 13 101 4 [0,0,1,0,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(88,p 0x6596595d324c51e390634d),(175,p 0x6596595d324c51a31062cb),(88,p 0x65965955324c51a31062cb),(175,p 0x65965955320c51a31062cb),(88,p 0x6596554d120c51a31062cb),(877,p 0x65955344f1cc51629061c7),(351,p 0x32aa689e318c1c7),(790,p 0x16b583)] ?_
  decide +kernel

theorem step274 : Forces 13 101 4 [0,0,1,0,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x6596554c939889a3106249),(1,p 0x6594d33c739869221061c7)] ?_
  decide +kernel

theorem step275 : Forces 13 101 4 [0,0,1,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x6595d32507227962906247)] ?_
  decide +kernel

theorem step276 : Forces 13 101 4 [0,0,1,0,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 101 [(2,p 0x65964c4a0aa689a310634b),(3,p 0x65964c4a0aa689a31062c9),(2,p 0x65964c4a09a689a31062c9),(4,p 0x6594c94a09a27962906247),(1,p 0x6594c94a08a269221061c7),(6,p 0x6594c94a089a69221061c7),(1,p 0x16b583)] ?_
  decide +kernel

theorem step277 : Forces 13 101 4 [0,0,1,0,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(204,p 0x6593149329a699a31062c9),(204,p 0x65931492e9a699a31062c9),(204,p 0x65931492e9a679a29062c9),(102,p 0x6593149269a679629062c9),(102,p 0x6593149269a279629062c9),(102,p 0x6593149269a27962906249),(306,p 0x65931492699e7962906249),(205,p 0x65931492699e7962106247),(204,p 0x316b2679e314a1c7),(204,p 0x2d6b0c6303),(3469,p 0x3)] ?_
  decide +kernel

theorem step278 : Forces 13 101 4 [0,0,1,0,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10001 [(123,p 0x64c5a8cb2aa289e390634d),(124,p 0x64c5a8cb2aa289a31062cb),(123,p 0x64c5a8caeaa289a31062cb),(124,p 0x64c5a8caaaa289629062cb),(123,p 0x64c5a8caa8a28962906249),(618,p 0x64c5a8caa8a27962906247),(493,p 0x64c5a8aa28a269221061c7)] ?_
  decide +kernel

end Pure13L101
