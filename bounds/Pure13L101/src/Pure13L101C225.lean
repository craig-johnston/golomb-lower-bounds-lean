import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4589 : Forces 13 101 7 [1,0,2,0,0,0,0,0,5,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step4590 : Forces 13 101 7 [1,6,2,0,0,0,0,0,5,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4591 : Forces 13 101 7 [1,0,2,6,0,0,0,0,5,0,4,3] [] Required := by
  refine priced 9999 [(333,p 0x64c524ca699e394818a3162882),(334,p 0x64c524ca699a314818a3162882),(333,p 0x64c524aa699a314818a3162882),(333,p 0x64b5249a689a294814a3122082),(1000,p 0x1e318c)] ?_
  decide +kernel

theorem step25092 : Forces 13 101 9 [1,0,2,0,6,0,0,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step25093 : Forces 13 101 9 [1,8,2,0,6,0,0,0,5,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629265344731468a41852082902),(1,p 0x89e318c),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step25094 : Forces 13 101 9 [1,0,2,8,6,0,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step55595 : Forces 13 101 10 [1,0,2,0,6,8,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step55596 : Forces 13 101 10 [1,9,2,0,6,8,0,0,5,0,4,3] [] Required := by
  refine priced 4999 [(147,p 0x19314932992730939478e41862083102),(294,p 0x1931492a990730739468c41852082902),(1618,p 0x294a2239ce)] ?_
  decide +kernel

theorem step55597 : Forces 13 101 10 [1,0,2,9,6,8,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107376 : Forces 13 101 11 [1,0,2,0,6,8,9,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step432951 : Forces 13 101 16 [1,10,2,0,6,8,9,0,5,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432952 : Forces 13 101 16 [1,10,2,15,6,8,9,0,5,0,4,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step444752 : Forces 13 101 17 [1,10,2,0,6,8,9,15,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444753 : Forces 13 101 17 [1,10,2,16,6,8,9,15,5,0,4,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step444754 : Forces 13 101 17 [1,10,2,0,6,8,9,15,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432953 : Forces 13 101 16 [1,10,2,0,6,8,9,15,5,0,4,3] [] Required := by
  refine splitGap ?_ step444752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432954 : Forces 13 101 16 [1,10,2,0,6,8,9,0,5,15,4,3] [] Required := by
  refine priced 4 [(1,p 0x132507162906)] ?_
  decide +kernel

theorem step405871 : Forces 13 101 15 [1,10,2,0,6,8,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step432951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432953⟩, True.intro⟩, step432954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352968 : Forces 13 101 14 [1,10,2,0,6,8,9,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step405871
  decide +kernel

theorem step261943 : Forces 13 101 13 [1,10,2,0,6,8,9,0,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352968
  decide +kernel

theorem step173680 : Forces 13 101 12 [1,10,2,0,6,8,9,0,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261943
  decide +kernel

theorem step107377 : Forces 13 101 11 [1,10,2,0,6,8,9,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173680
  decide +kernel

theorem step107378 : Forces 13 101 11 [1,0,2,10,6,8,9,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107379 : Forces 13 101 11 [1,0,2,0,6,8,9,10,5,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107380 : Forces 13 101 11 [1,0,2,0,6,8,9,0,5,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55598 : Forces 13 101 10 [1,0,2,0,6,8,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step107376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107377⟩, True.intro⟩, step107378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107379⟩, True.intro⟩, step107380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55599 : Forces 13 101 10 [1,0,2,0,6,8,0,9,5,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step55600 : Forces 13 101 10 [1,0,2,0,6,8,0,0,5,9,4,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step25095 : Forces 13 101 9 [1,0,2,0,6,8,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step55595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55596⟩, True.intro⟩, step55597⟩, True.intro⟩, True.intro⟩, step55598⟩, step55599⟩, True.intro⟩, step55600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55601 : Forces 13 101 10 [1,0,2,0,6,0,8,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55602 : Forces 13 101 10 [1,9,2,0,6,0,8,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step55603 : Forces 13 101 10 [1,0,2,9,6,0,8,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step107381 : Forces 13 101 11 [1,0,2,0,6,9,8,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step405872 : Forces 13 101 15 [1,10,2,0,6,9,8,0,5,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405873 : Forces 13 101 15 [1,10,2,14,6,9,8,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444755 : Forces 13 101 17 [1,10,2,0,6,9,8,14,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444756 : Forces 13 101 17 [1,10,2,16,6,9,8,14,5,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step444757 : Forces 13 101 17 [1,10,2,0,6,9,8,14,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432955 : Forces 13 101 16 [1,10,2,0,6,9,8,14,5,0,4,3] [] Required := by
  refine splitGap ?_ step444755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405874 : Forces 13 101 15 [1,10,2,0,6,9,8,14,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step432955
  decide +kernel

theorem step405875 : Forces 13 101 15 [1,10,2,0,6,9,8,0,5,14,4,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step352969 : Forces 13 101 14 [1,10,2,0,6,9,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step405872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405874⟩, True.intro⟩, step405875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261944 : Forces 13 101 13 [1,10,2,0,6,9,8,0,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352969
  decide +kernel

theorem step173681 : Forces 13 101 12 [1,10,2,0,6,9,8,0,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261944
  decide +kernel

theorem step107382 : Forces 13 101 11 [1,10,2,0,6,9,8,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173681
  decide +kernel

theorem step107383 : Forces 13 101 11 [1,0,2,10,6,9,8,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107384 : Forces 13 101 11 [1,0,2,0,6,9,8,10,5,0,4,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step107385 : Forces 13 101 11 [1,0,2,0,6,9,8,0,5,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step55604 : Forces 13 101 10 [1,0,2,0,6,9,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step107381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107382⟩, True.intro⟩, step107383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107384⟩, True.intro⟩, step107385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55605 : Forces 13 101 10 [1,0,2,0,6,0,8,9,5,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step55606 : Forces 13 101 10 [1,0,2,0,6,0,8,0,5,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25096 : Forces 13 101 9 [1,0,2,0,6,0,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step55601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55602⟩, True.intro⟩, step55603⟩, True.intro⟩, step55604⟩, True.intro⟩, step55605⟩, True.intro⟩, step55606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25097 : Forces 13 101 9 [1,0,2,0,6,0,0,8,5,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x32629231482a990628d1883162882),(1,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step25098 : Forces 13 101 9 [1,0,2,0,6,0,0,0,5,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step11360 : Forces 13 101 8 [1,0,2,0,6,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step25092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25093⟩, True.intro⟩, step25094⟩, True.intro⟩, step25095⟩, step25096⟩, step25097⟩, True.intro⟩, step25098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4592 : Forces 13 101 7 [1,0,2,0,6,0,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11360
  decide +kernel

theorem step25099 : Forces 13 101 9 [1,0,2,0,0,6,0,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step261945 : Forces 13 101 13 [1,8,2,0,0,6,0,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step261946 : Forces 13 101 13 [1,8,2,12,0,6,0,0,5,0,4,3] [] Required := by
  refine priced 5 [(1,p 0x64b5249a239cc3452902946),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step261947 : Forces 13 101 13 [1,8,2,0,12,6,0,0,5,0,4,3] [] Required := by
  refine priced 9999 [(714,p 0x1931492e992730739468c41852082902),(1429,p 0x2e52924cf1ce6122106),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step352970 : Forces 13 101 14 [1,8,2,0,0,6,12,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step352971 : Forces 13 101 14 [1,8,2,13,0,6,12,0,5,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xc96a49321071a2948),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step405876 : Forces 13 101 15 [1,8,2,0,13,6,12,0,5,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405877 : Forces 13 101 15 [1,8,2,14,13,6,12,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x19314926420e),(5000,p 0x4210)] ?_
  decide +kernel

theorem step405878 : Forces 13 101 15 [1,8,2,0,13,6,12,14,5,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step405879 : Forces 13 101 15 [1,8,2,0,13,6,12,0,5,14,4,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step352972 : Forces 13 101 14 [1,8,2,0,13,6,12,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step405876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405878⟩, True.intro⟩, step405879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352973 : Forces 13 101 14 [1,8,2,0,0,6,12,13,5,0,4,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step352974 : Forces 13 101 14 [1,8,2,0,0,6,12,0,5,13,4,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step261948 : Forces 13 101 13 [1,8,2,0,0,6,12,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step352970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352971⟩, step352972⟩, True.intro⟩, True.intro⟩, step352973⟩, True.intro⟩, step352974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352975 : Forces 13 101 14 [1,8,2,0,0,6,0,12,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step352976 : Forces 13 101 14 [1,8,2,13,0,6,0,12,5,0,4,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730f18a40c51852882942)] ?_
  decide +kernel

theorem step352977 : Forces 13 101 14 [1,8,2,0,13,6,0,12,5,0,4,3] [] Required := by
  refine priced 10001 [(909,p 0xc98a48c520992730739468c41852082902),(455,p 0xc94a48f1ce6122106)] ?_
  decide +kernel

theorem step405880 : Forces 13 101 15 [1,8,2,0,0,6,13,12,5,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step405881 : Forces 13 101 15 [1,8,2,14,0,6,13,12,5,0,4,3] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step432956 : Forces 13 101 16 [1,8,2,0,14,6,13,12,5,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432957 : Forces 13 101 16 [1,8,2,15,14,6,13,12,5,0,4,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step432958 : Forces 13 101 16 [1,8,2,0,14,6,13,12,5,15,4,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step405882 : Forces 13 101 15 [1,8,2,0,14,6,13,12,5,0,4,3] [] Required := by
  refine splitGap ?_ step432956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405883 : Forces 13 101 15 [1,8,2,0,0,6,13,12,5,14,4,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step352978 : Forces 13 101 14 [1,8,2,0,0,6,13,12,5,0,4,3] [] Required := by
  refine splitGap ?_ step405880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405881⟩, step405882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352979 : Forces 13 101 14 [1,8,2,0,0,6,0,12,5,13,4,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step261949 : Forces 13 101 13 [1,8,2,0,0,6,0,12,5,0,4,3] [] Required := by
  refine splitGap ?_ step352975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352976⟩, step352977⟩, True.intro⟩, step352978⟩, True.intro⟩, True.intro⟩, step352979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261950 : Forces 13 101 13 [1,8,2,0,0,6,0,0,5,12,4,3] [] Required := by
  refine priced 4 [(1,p 0x4cf1ce61a48841842082102),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step173682 : Forces 13 101 12 [1,8,2,0,0,6,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step261945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step261946⟩, step261947⟩, True.intro⟩, step261948⟩, step261949⟩, True.intro⟩, step261950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107386 : Forces 13 101 11 [1,8,2,0,0,6,0,0,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step173682
  decide +kernel

theorem step55607 : Forces 13 101 10 [1,8,2,0,0,6,0,0,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step107386
  decide +kernel

theorem step25100 : Forces 13 101 9 [1,8,2,0,0,6,0,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step55607
  decide +kernel

theorem step25101 : Forces 13 101 9 [1,0,2,8,0,6,0,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1333,p 0x32629255324e61e314818a3122082),(334,p 0xb52899e39cc18a5122082)] ?_
  decide +kernel

theorem step55608 : Forces 13 101 10 [1,0,2,0,8,6,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step352980 : Forces 13 101 14 [1,9,2,0,8,6,0,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step352981 : Forces 13 101 14 [1,9,2,13,8,6,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step432959 : Forces 13 101 16 [1,9,2,0,8,6,13,0,5,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432960 : Forces 13 101 16 [1,9,2,15,8,6,13,0,5,0,4,3] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step444758 : Forces 13 101 17 [1,9,2,0,8,6,13,15,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444759 : Forces 13 101 17 [1,9,2,16,8,6,13,15,5,0,4,3] [] Required := by
  refine collision 0 4 6 8 28 ?_
  decide +kernel

theorem step444760 : Forces 13 101 17 [1,9,2,0,8,6,13,15,5,16,4,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step432961 : Forces 13 101 16 [1,9,2,0,8,6,13,15,5,0,4,3] [] Required := by
  refine splitGap ?_ step444758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432962 : Forces 13 101 16 [1,9,2,0,8,6,13,0,5,15,4,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step405884 : Forces 13 101 15 [1,9,2,0,8,6,13,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step432959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432961⟩, True.intro⟩, step432962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352982 : Forces 13 101 14 [1,9,2,0,8,6,13,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step405884
  decide +kernel

theorem step352983 : Forces 13 101 14 [1,9,2,0,8,6,0,13,5,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468c41852082902),(1,p 0xa52839ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step352984 : Forces 13 101 14 [1,9,2,0,8,6,0,0,5,13,4,3] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce6162106)] ?_
  decide +kernel

theorem step261951 : Forces 13 101 13 [1,9,2,0,8,6,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step352980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step352981⟩, True.intro⟩, True.intro⟩, step352982⟩, step352983⟩, True.intro⟩, step352984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173683 : Forces 13 101 12 [1,9,2,0,8,6,0,0,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step261951
  decide +kernel

theorem step107387 : Forces 13 101 11 [1,9,2,0,8,6,0,0,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step173683
  decide +kernel

theorem step55609 : Forces 13 101 10 [1,9,2,0,8,6,0,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step107387
  decide +kernel

theorem step55610 : Forces 13 101 10 [1,0,2,9,8,6,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step107388 : Forces 13 101 11 [1,0,2,0,8,6,9,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step444761 : Forces 13 101 17 [1,10,2,0,8,6,9,0,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444762 : Forces 13 101 17 [1,10,2,16,8,6,9,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449325 : Forces 13 101 18 [1,10,2,0,8,6,9,16,5,0,4,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449326 : Forces 13 101 18 [1,10,2,17,8,6,9,16,5,0,4,3] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step449327 : Forces 13 101 18 [1,10,2,0,8,6,9,16,5,17,4,3] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step444763 : Forces 13 101 17 [1,10,2,0,8,6,9,16,5,0,4,3] [] Required := by
  refine splitGap ?_ step449325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444764 : Forces 13 101 17 [1,10,2,0,8,6,9,0,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432963 : Forces 13 101 16 [1,10,2,0,8,6,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step444761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444763⟩, True.intro⟩, step444764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405885 : Forces 13 101 15 [1,10,2,0,8,6,9,0,5,0,4,3] [] Required := by
  refine advance 5 7 ?_ step432963
  decide +kernel

theorem step352985 : Forces 13 101 14 [1,10,2,0,8,6,9,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step405885
  decide +kernel

theorem step261952 : Forces 13 101 13 [1,10,2,0,8,6,9,0,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352985
  decide +kernel

theorem step173684 : Forces 13 101 12 [1,10,2,0,8,6,9,0,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261952
  decide +kernel

theorem step107389 : Forces 13 101 11 [1,10,2,0,8,6,9,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173684
  decide +kernel

theorem step107390 : Forces 13 101 11 [1,0,2,10,8,6,9,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107391 : Forces 13 101 11 [1,0,2,0,8,6,9,10,5,0,4,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step107392 : Forces 13 101 11 [1,0,2,0,8,6,9,0,5,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step55611 : Forces 13 101 10 [1,0,2,0,8,6,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step107388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107389⟩, True.intro⟩, step107390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107391⟩, True.intro⟩, step107392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55612 : Forces 13 101 10 [1,0,2,0,8,6,0,9,5,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step55613 : Forces 13 101 10 [1,0,2,0,8,6,0,0,5,9,4,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step25102 : Forces 13 101 9 [1,0,2,0,8,6,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step55608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55609⟩, True.intro⟩, step55610⟩, True.intro⟩, True.intro⟩, step55611⟩, step55612⟩, True.intro⟩, step55613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55614 : Forces 13 101 10 [1,0,2,0,0,6,8,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55615 : Forces 13 101 10 [1,9,2,0,0,6,8,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step55616 : Forces 13 101 10 [1,0,2,9,0,6,8,0,5,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step107393 : Forces 13 101 11 [1,0,2,0,9,6,8,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step444765 : Forces 13 101 17 [1,10,2,0,9,6,8,0,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444766 : Forces 13 101 17 [1,10,2,16,9,6,8,0,5,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x64c524c9283894184a0a)] ?_
  decide +kernel

theorem step449328 : Forces 13 101 18 [1,10,2,0,9,6,8,16,5,0,4,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449329 : Forces 13 101 18 [1,10,2,17,9,6,8,16,5,0,4,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step449330 : Forces 13 101 18 [1,10,2,0,9,6,8,16,5,17,4,3] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step444767 : Forces 13 101 17 [1,10,2,0,9,6,8,16,5,0,4,3] [] Required := by
  refine splitGap ?_ step449328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444768 : Forces 13 101 17 [1,10,2,0,9,6,8,0,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432964 : Forces 13 101 16 [1,10,2,0,9,6,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step444765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444767⟩, True.intro⟩, step444768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405886 : Forces 13 101 15 [1,10,2,0,9,6,8,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step432964
  decide +kernel

theorem step352986 : Forces 13 101 14 [1,10,2,0,9,6,8,0,5,0,4,3] [] Required := by
  refine advance 5 7 ?_ step405886
  decide +kernel

theorem step261953 : Forces 13 101 13 [1,10,2,0,9,6,8,0,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352986
  decide +kernel

theorem step173685 : Forces 13 101 12 [1,10,2,0,9,6,8,0,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261953
  decide +kernel

theorem step107394 : Forces 13 101 11 [1,10,2,0,9,6,8,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173685
  decide +kernel

theorem step107395 : Forces 13 101 11 [1,0,2,10,9,6,8,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107396 : Forces 13 101 11 [1,0,2,0,9,6,8,10,5,0,4,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step107397 : Forces 13 101 11 [1,0,2,0,9,6,8,0,5,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step55617 : Forces 13 101 10 [1,0,2,0,9,6,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step107393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107394⟩, True.intro⟩, step107395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107396⟩, True.intro⟩, step107397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55618 : Forces 13 101 10 [1,0,2,0,0,6,8,9,5,0,4,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step55619 : Forces 13 101 10 [1,0,2,0,0,6,8,0,5,9,4,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step25103 : Forces 13 101 9 [1,0,2,0,0,6,8,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step55614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55615⟩, True.intro⟩, step55616⟩, step55617⟩, True.intro⟩, True.intro⟩, step55618⟩, True.intro⟩, step55619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25104 : Forces 13 101 9 [1,0,2,0,0,6,0,8,5,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d1883122082),(1,p 0x32629229482649cc3cd1883122082),(1,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step25105 : Forces 13 101 9 [1,0,2,0,0,6,0,0,5,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step11361 : Forces 13 101 8 [1,0,2,0,0,6,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step25099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25100⟩, True.intro⟩, step25101⟩, step25102⟩, True.intro⟩, step25103⟩, step25104⟩, True.intro⟩, step25105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4593 : Forces 13 101 7 [1,0,2,0,0,6,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11361
  decide +kernel

theorem step25106 : Forces 13 101 9 [1,0,2,0,0,0,6,0,5,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step25107 : Forces 13 101 9 [1,8,2,0,0,0,6,0,5,0,4,3] [] Required := by
  refine priced 10000 [(435,p 0x3262924c941c99e58a41842082102),(869,p 0x3262924c941c79e58a41842082102),(435,p 0x325a924c941c79a58841842082102),(2174,p 0x21081a294a)] ?_
  decide +kernel

theorem step25108 : Forces 13 101 9 [1,0,2,8,0,0,6,0,5,0,4,3] [] Required := by
  refine priced 10002 [(190,p 0x32629264b41c9a239481ca3162882),(245,p 0x32629254941c9a239481ca3162882),(108,p 0x3262924c941c99e314814a3122082),(544,p 0x3262924c941c99e294814a3122082),(109,p 0x3262924c941c89e294814a3122082),(217,p 0x325a924c941c796294814a3122082),(109,p 0x192d49264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step55620 : Forces 13 101 10 [1,0,2,0,8,0,6,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step55621 : Forces 13 101 10 [1,9,2,0,8,0,6,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step55622 : Forces 13 101 10 [1,0,2,9,8,0,6,0,5,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step107398 : Forces 13 101 11 [1,0,2,0,8,9,6,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step405887 : Forces 13 101 15 [1,10,2,0,8,9,6,0,5,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step405888 : Forces 13 101 15 [1,10,2,14,8,9,6,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444769 : Forces 13 101 17 [1,10,2,0,8,9,6,14,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444770 : Forces 13 101 17 [1,10,2,16,8,9,6,14,5,0,4,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step444771 : Forces 13 101 17 [1,10,2,0,8,9,6,14,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432965 : Forces 13 101 16 [1,10,2,0,8,9,6,14,5,0,4,3] [] Required := by
  refine splitGap ?_ step444769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405889 : Forces 13 101 15 [1,10,2,0,8,9,6,14,5,0,4,3] [] Required := by
  refine advance 5 7 ?_ step432965
  decide +kernel

theorem step405890 : Forces 13 101 15 [1,10,2,0,8,9,6,0,5,14,4,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step352987 : Forces 13 101 14 [1,10,2,0,8,9,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step405887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step405888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405889⟩, True.intro⟩, step405890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261954 : Forces 13 101 13 [1,10,2,0,8,9,6,0,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352987
  decide +kernel

theorem step173686 : Forces 13 101 12 [1,10,2,0,8,9,6,0,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261954
  decide +kernel

theorem step107399 : Forces 13 101 11 [1,10,2,0,8,9,6,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173686
  decide +kernel

theorem step107400 : Forces 13 101 11 [1,0,2,10,8,9,6,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107401 : Forces 13 101 11 [1,0,2,0,8,9,6,10,5,0,4,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step107402 : Forces 13 101 11 [1,0,2,0,8,9,6,0,5,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step55623 : Forces 13 101 10 [1,0,2,0,8,9,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step107398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107399⟩, True.intro⟩, step107400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107401⟩, True.intro⟩, step107402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55624 : Forces 13 101 10 [1,0,2,0,8,0,6,9,5,0,4,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step55625 : Forces 13 101 10 [1,0,2,0,8,0,6,0,5,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25109 : Forces 13 101 9 [1,0,2,0,8,0,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step55620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55621⟩, True.intro⟩, step55622⟩, True.intro⟩, step55623⟩, True.intro⟩, step55624⟩, True.intro⟩, step55625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55626 : Forces 13 101 10 [1,0,2,0,0,8,6,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step55627 : Forces 13 101 10 [1,9,2,0,0,8,6,0,5,0,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e58a41842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step55628 : Forces 13 101 10 [1,0,2,9,0,8,6,0,5,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step107403 : Forces 13 101 11 [1,0,2,0,9,8,6,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step432966 : Forces 13 101 16 [1,10,2,0,9,8,6,0,5,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step432967 : Forces 13 101 16 [1,10,2,15,9,8,6,0,5,0,4,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step444772 : Forces 13 101 17 [1,10,2,0,9,8,6,15,5,0,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444773 : Forces 13 101 17 [1,10,2,16,9,8,6,15,5,0,4,3] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step444774 : Forces 13 101 17 [1,10,2,0,9,8,6,15,5,16,4,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step432968 : Forces 13 101 16 [1,10,2,0,9,8,6,15,5,0,4,3] [] Required := by
  refine splitGap ?_ step444772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432969 : Forces 13 101 16 [1,10,2,0,9,8,6,0,5,15,4,3] [] Required := by
  refine priced 4 [(1,p 0x132507162906)] ?_
  decide +kernel

theorem step405891 : Forces 13 101 15 [1,10,2,0,9,8,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step432966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432968⟩, True.intro⟩, step432969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352988 : Forces 13 101 14 [1,10,2,0,9,8,6,0,5,0,4,3] [] Required := by
  refine advance 5 7 ?_ step405891
  decide +kernel

theorem step261955 : Forces 13 101 13 [1,10,2,0,9,8,6,0,5,0,4,3] [] Required := by
  refine advance 0 3 ?_ step352988
  decide +kernel

theorem step173687 : Forces 13 101 12 [1,10,2,0,9,8,6,0,5,0,4,3] [] Required := by
  refine advance 1 3 ?_ step261955
  decide +kernel

theorem step107404 : Forces 13 101 11 [1,10,2,0,9,8,6,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step173687
  decide +kernel

theorem step107405 : Forces 13 101 11 [1,0,2,10,9,8,6,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step107406 : Forces 13 101 11 [1,0,2,0,9,8,6,10,5,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x326292314814a38f1c83162882),(834,p 0x2d4a0e1882)] ?_
  decide +kernel

theorem step107407 : Forces 13 101 11 [1,0,2,0,9,8,6,0,5,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step55629 : Forces 13 101 10 [1,0,2,0,9,8,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step107403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step107404⟩, True.intro⟩, step107405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107406⟩, True.intro⟩, step107407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55630 : Forces 13 101 10 [1,0,2,0,0,8,6,9,5,0,4,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step55631 : Forces 13 101 10 [1,0,2,0,0,8,6,0,5,9,4,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step25110 : Forces 13 101 9 [1,0,2,0,0,8,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step55626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step55627⟩, True.intro⟩, step55628⟩, step55629⟩, True.intro⟩, True.intro⟩, step55630⟩, True.intro⟩, step55631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25111 : Forces 13 101 9 [1,0,2,0,0,0,6,8,5,0,4,3] [] Required := by
  refine priced 10004 [(192,p 0x326292314818a3934cf1c83162882),(385,p 0x326292314814a39344d1883162882),(385,p 0x326292314814a39344b1483122082),(769,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step25112 : Forces 13 101 9 [1,0,2,0,0,0,6,0,5,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step11362 : Forces 13 101 8 [1,0,2,0,0,0,6,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step25106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25107⟩, True.intro⟩, step25108⟩, step25109⟩, step25110⟩, True.intro⟩, step25111⟩, True.intro⟩, step25112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4594 : Forces 13 101 7 [1,0,2,0,0,0,6,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11362
  decide +kernel

theorem step4595 : Forces 13 101 7 [1,0,2,0,0,0,0,6,5,0,4,3] [] Required := by
  refine priced 9999 [(714,p 0x64c52462904d344d1883162882),(397,p 0x64c52462904d33cd1483122082),(79,p 0x113cb10840e1882),(318,p 0x44f14a50e1882),(79,p 0x41ce14a50e1882)] ?_
  decide +kernel

theorem step4596 : Forces 13 101 7 [1,0,2,0,0,0,0,0,5,6,4,3] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step1609 : Forces 13 101 6 [1,0,2,0,0,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step4589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4590⟩, True.intro⟩, step4591⟩, step4592⟩, step4593⟩, step4594⟩, step4595⟩, True.intro⟩, step4596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1610 : Forces 13 101 6 [1,0,2,0,0,0,0,0,0,5,4,3] [] Required := by
  refine priced 10000 [(714,p 0x65955144d1883122082),(1429,p 0x55144f34b10830e1882)] ?_
  decide +kernel

theorem step92 : Forces 13 101 4 [1,0,0,2,0,0,0,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196596594d34472905962882),(1,p 0x196596534d13c62904922082),(1,p 0x196594d344f34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
