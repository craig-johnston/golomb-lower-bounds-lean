import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34336 : Forces 13 101 9 [1,0,3,0,6,0,0,0,4,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step132873 : Forces 13 101 11 [1,8,3,0,6,0,0,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step132874 : Forces 13 101 11 [1,8,3,10,6,0,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step376149 : Forces 13 101 14 [1,8,3,0,6,10,0,0,4,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step376150 : Forces 13 101 14 [1,8,3,13,6,10,0,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step417513 : Forces 13 101 15 [1,8,3,0,6,10,13,0,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417514 : Forces 13 101 15 [1,8,3,14,6,10,13,0,4,0,5,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step438177 : Forces 13 101 16 [1,8,3,0,6,10,13,14,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438178 : Forces 13 101 16 [1,8,3,15,6,10,13,14,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step449824 : Forces 13 101 18 [1,8,3,0,6,10,13,14,4,15,5,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449825 : Forces 13 101 18 [1,8,3,17,6,10,13,14,4,15,5,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step446443 : Forces 13 101 17 [1,8,3,0,6,10,13,14,4,15,5,2] [] Required := by
  refine splitGap ?_ step449824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438179 : Forces 13 101 16 [1,8,3,0,6,10,13,14,4,15,5,2] [] Required := by
  refine advance 4 6 ?_ step446443
  decide +kernel

theorem step417515 : Forces 13 101 15 [1,8,3,0,6,10,13,14,4,0,5,2] [] Required := by
  refine splitGap ?_ step438177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417516 : Forces 13 101 15 [1,8,3,0,6,10,13,0,4,14,5,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step376151 : Forces 13 101 14 [1,8,3,0,6,10,13,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step417513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417515⟩, True.intro⟩, step417516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417517 : Forces 13 101 15 [1,8,3,0,6,10,0,13,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417518 : Forces 13 101 15 [1,8,3,14,6,10,0,13,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438180 : Forces 13 101 16 [1,8,3,0,6,10,14,13,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438181 : Forces 13 101 16 [1,8,3,15,6,10,14,13,4,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step438182 : Forces 13 101 16 [1,8,3,0,6,10,14,13,4,15,5,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step417519 : Forces 13 101 15 [1,8,3,0,6,10,14,13,4,0,5,2] [] Required := by
  refine splitGap ?_ step438180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417520 : Forces 13 101 15 [1,8,3,0,6,10,0,13,4,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x990730739468c41852082902)] ?_
  decide +kernel

theorem step376152 : Forces 13 101 14 [1,8,3,0,6,10,0,13,4,0,5,2] [] Required := by
  refine splitGap ?_ step417517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417518⟩, True.intro⟩, True.intro⟩, step417519⟩, True.intro⟩, True.intro⟩, step417520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376153 : Forces 13 101 14 [1,8,3,0,6,10,0,0,4,13,5,2] [] Required := by
  refine priced 2 [(1,p 0x4cf1ce6122106)] ?_
  decide +kernel

theorem step301493 : Forces 13 101 13 [1,8,3,0,6,10,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step376149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376150⟩, True.intro⟩, True.intro⟩, step376151⟩, step376152⟩, True.intro⟩, step376153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209203 : Forces 13 101 12 [1,8,3,0,6,10,0,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step301493
  decide +kernel

theorem step132875 : Forces 13 101 11 [1,8,3,0,6,10,0,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step209203
  decide +kernel

theorem step132876 : Forces 13 101 11 [1,8,3,0,6,0,10,0,4,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step132877 : Forces 13 101 11 [1,8,3,0,6,0,0,10,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c831468c41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step132878 : Forces 13 101 11 [1,8,3,0,6,0,0,0,4,10,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step73444 : Forces 13 101 10 [1,8,3,0,6,0,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step132873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132874⟩, True.intro⟩, step132875⟩, step132876⟩, step132877⟩, True.intro⟩, step132878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34337 : Forces 13 101 9 [1,8,3,0,6,0,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step73444
  decide +kernel

theorem step34338 : Forces 13 101 9 [1,0,3,8,6,0,0,0,4,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step73445 : Forces 13 101 10 [1,0,3,0,6,8,0,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step209204 : Forces 13 101 12 [1,9,3,0,6,8,0,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step209205 : Forces 13 101 12 [1,9,3,11,6,8,0,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step438183 : Forces 13 101 16 [1,9,3,0,6,8,11,0,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438184 : Forces 13 101 16 [1,9,3,15,6,8,11,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438185 : Forces 13 101 16 [1,9,3,0,6,8,11,15,4,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step438186 : Forces 13 101 16 [1,9,3,0,6,8,11,0,4,15,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step417521 : Forces 13 101 15 [1,9,3,0,6,8,11,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step438183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438185⟩, True.intro⟩, step438186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376154 : Forces 13 101 14 [1,9,3,0,6,8,11,0,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step417521
  decide +kernel

theorem step301494 : Forces 13 101 13 [1,9,3,0,6,8,11,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376154
  decide +kernel

theorem step209206 : Forces 13 101 12 [1,9,3,0,6,8,11,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301494
  decide +kernel

theorem step209207 : Forces 13 101 12 [1,9,3,0,6,8,0,11,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839468c41852082902),(1,p 0xa52839ce),(1,p 0x39ce)] ?_
  decide +kernel

theorem step209208 : Forces 13 101 12 [1,9,3,0,6,8,0,0,4,11,5,2] [] Required := by
  refine priced 9998 [(833,p 0x2a990730739468a41852082902),(2500,p 0x44739c2108),(2500,p 0x2239ce)] ?_
  decide +kernel

theorem step132879 : Forces 13 101 11 [1,9,3,0,6,8,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step209204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209205⟩, True.intro⟩, True.intro⟩, step209206⟩, step209207⟩, True.intro⟩, step209208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73446 : Forces 13 101 10 [1,9,3,0,6,8,0,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132879
  decide +kernel

theorem step73447 : Forces 13 101 10 [1,0,3,9,6,8,0,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step132880 : Forces 13 101 11 [1,0,3,0,6,8,9,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132881 : Forces 13 101 11 [1,10,3,0,6,8,9,0,4,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step132882 : Forces 13 101 11 [1,0,3,10,6,8,9,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132883 : Forces 13 101 11 [1,0,3,0,6,8,9,10,4,0,5,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step132884 : Forces 13 101 11 [1,0,3,0,6,8,9,0,4,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step73448 : Forces 13 101 10 [1,0,3,0,6,8,9,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step132880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132881⟩, True.intro⟩, step132882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132883⟩, True.intro⟩, step132884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73449 : Forces 13 101 10 [1,0,3,0,6,8,0,9,4,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73450 : Forces 13 101 10 [1,0,3,0,6,8,0,0,4,9,5,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step34339 : Forces 13 101 9 [1,0,3,0,6,8,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step73445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73446⟩, True.intro⟩, step73447⟩, True.intro⟩, True.intro⟩, step73448⟩, step73449⟩, True.intro⟩, step73450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73451 : Forces 13 101 10 [1,0,3,0,6,0,8,0,4,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209209 : Forces 13 101 12 [1,9,3,0,6,0,8,0,4,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209210 : Forces 13 101 12 [1,9,3,11,6,0,8,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417522 : Forces 13 101 15 [1,9,3,0,6,11,8,0,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417523 : Forces 13 101 15 [1,9,3,14,6,11,8,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438187 : Forces 13 101 16 [1,9,3,0,6,11,8,14,4,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438188 : Forces 13 101 16 [1,9,3,15,6,11,8,14,4,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438189 : Forces 13 101 16 [1,9,3,0,6,11,8,14,4,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step417524 : Forces 13 101 15 [1,9,3,0,6,11,8,14,4,0,5,2] [] Required := by
  refine splitGap ?_ step438187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417525 : Forces 13 101 15 [1,9,3,0,6,11,8,0,4,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step376155 : Forces 13 101 14 [1,9,3,0,6,11,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step417522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417524⟩, True.intro⟩, step417525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301495 : Forces 13 101 13 [1,9,3,0,6,11,8,0,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376155
  decide +kernel

theorem step209211 : Forces 13 101 12 [1,9,3,0,6,11,8,0,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301495
  decide +kernel

theorem step417526 : Forces 13 101 15 [1,9,3,0,6,0,8,11,4,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417527 : Forces 13 101 15 [1,9,3,14,6,0,8,11,4,0,5,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step446444 : Forces 13 101 17 [1,9,3,0,6,14,8,11,4,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446445 : Forces 13 101 17 [1,9,3,16,6,14,8,11,4,0,5,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step446446 : Forces 13 101 17 [1,9,3,0,6,14,8,11,4,16,5,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step438190 : Forces 13 101 16 [1,9,3,0,6,14,8,11,4,0,5,2] [] Required := by
  refine splitGap ?_ step446444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417528 : Forces 13 101 15 [1,9,3,0,6,14,8,11,4,0,5,2] [] Required := by
  refine advance 7 9 ?_ step438190
  decide +kernel

theorem step417529 : Forces 13 101 15 [1,9,3,0,6,0,8,11,4,14,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step376156 : Forces 13 101 14 [1,9,3,0,6,0,8,11,4,0,5,2] [] Required := by
  refine splitGap ?_ step417526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417527⟩, True.intro⟩, step417528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301496 : Forces 13 101 13 [1,9,3,0,6,0,8,11,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step376156
  decide +kernel

theorem step209212 : Forces 13 101 12 [1,9,3,0,6,0,8,11,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step301496
  decide +kernel

theorem step209213 : Forces 13 101 12 [1,9,3,0,6,0,8,0,4,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e44731458a41842082102)] ?_
  decide +kernel

theorem step132885 : Forces 13 101 11 [1,9,3,0,6,0,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step209209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209210⟩, True.intro⟩, step209211⟩, True.intro⟩, step209212⟩, True.intro⟩, step209213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73452 : Forces 13 101 10 [1,9,3,0,6,0,8,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step132885
  decide +kernel

theorem step73453 : Forces 13 101 10 [1,0,3,9,6,0,8,0,4,0,5,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step132886 : Forces 13 101 11 [1,0,3,0,6,9,8,0,4,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step301497 : Forces 13 101 13 [1,10,3,0,6,9,8,0,4,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301498 : Forces 13 101 13 [1,10,3,12,6,9,8,0,4,0,5,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step450650 : Forces 13 101 19 [1,10,3,0,6,9,8,12,4,0,5,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450651 : Forces 13 101 19 [1,10,3,18,6,9,8,12,4,0,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step450652 : Forces 13 101 19 [1,10,3,0,6,9,8,12,4,18,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step449826 : Forces 13 101 18 [1,10,3,0,6,9,8,12,4,0,5,2] [] Required := by
  refine splitGap ?_ step450650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446447 : Forces 13 101 17 [1,10,3,0,6,9,8,12,4,0,5,2] [] Required := by
  refine advance 5 7 ?_ step449826
  decide +kernel

theorem step438191 : Forces 13 101 16 [1,10,3,0,6,9,8,12,4,0,5,2] [] Required := by
  refine advance 7 9 ?_ step446447
  decide +kernel

theorem step417530 : Forces 13 101 15 [1,10,3,0,6,9,8,12,4,0,5,2] [] Required := by
  refine advance 4 6 ?_ step438191
  decide +kernel

theorem step376157 : Forces 13 101 14 [1,10,3,0,6,9,8,12,4,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417530
  decide +kernel

theorem step301499 : Forces 13 101 13 [1,10,3,0,6,9,8,12,4,0,5,2] [] Required := by
  refine advance 1 3 ?_ step376157
  decide +kernel

theorem step301500 : Forces 13 101 13 [1,10,3,0,6,9,8,0,4,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step209214 : Forces 13 101 12 [1,10,3,0,6,9,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step301497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301499⟩, True.intro⟩, step301500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132887 : Forces 13 101 11 [1,10,3,0,6,9,8,0,4,0,5,2] [] Required := by
  refine advance 0 2 ?_ step209214
  decide +kernel

theorem step132888 : Forces 13 101 11 [1,0,3,10,6,9,8,0,4,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132889 : Forces 13 101 11 [1,0,3,0,6,9,8,10,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38d1883162882),(1,p 0xa1082)] ?_
  decide +kernel

theorem step132890 : Forces 13 101 11 [1,0,3,0,6,9,8,0,4,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step73454 : Forces 13 101 10 [1,0,3,0,6,9,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step132886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132887⟩, True.intro⟩, step132888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132889⟩, True.intro⟩, step132890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73455 : Forces 13 101 10 [1,0,3,0,6,0,8,9,4,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step73456 : Forces 13 101 10 [1,0,3,0,6,0,8,0,4,9,5,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34340 : Forces 13 101 9 [1,0,3,0,6,0,8,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step73451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73452⟩, True.intro⟩, step73453⟩, True.intro⟩, step73454⟩, True.intro⟩, step73455⟩, True.intro⟩, step73456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34341 : Forces 13 101 9 [1,0,3,0,6,0,0,8,4,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x32629231482a992628d1883162882),(1,p 0x32629231482a990628d1883162882),(1,p 0xf18c60e1882)] ?_
  decide +kernel

theorem step34342 : Forces 13 101 9 [1,0,3,0,6,0,0,0,4,8,5,2] [] Required := by
  refine priced 10000 [(208,p 0xcaa78e628d1883162882),(417,p 0xaa678e628d14830e1882),(833,p 0xaa678e628b14830e1882),(417,p 0x9a278e628b14830e1882),(417,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step15322 : Forces 13 101 8 [1,0,3,0,6,0,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step34336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34337⟩, True.intro⟩, step34338⟩, True.intro⟩, step34339⟩, step34340⟩, step34341⟩, True.intro⟩, step34342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7063 : Forces 13 101 7 [1,0,3,0,6,0,0,0,4,0,5,2] [] Required := by
  refine advance 10 12 ?_ step15322
  decide +kernel

end Pure13L101
