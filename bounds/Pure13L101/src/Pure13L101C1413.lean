import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39929 : Forces 13 101 9 [1,4,7,0,6,0,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step39930 : Forces 13 101 9 [1,4,7,8,6,0,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step83170 : Forces 13 101 10 [1,4,7,0,6,8,0,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839478a41852082902),(1,p 0x659314926990730739468841842082102),(1,p 0xc98a5134473982908)] ?_
  decide +kernel

theorem step83171 : Forces 13 101 10 [1,4,7,9,6,8,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c8),(1,p 0x32c98a4934c839839ca),(1,p 0x64c5289a239cc)] ?_
  decide +kernel

theorem step83172 : Forces 13 101 10 [1,4,7,0,6,8,9,0,3,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0x32c98a497290712830941478c41862083102),(1333,p 0x32a94a4894202108),(1333,p 0x325294)] ?_
  decide +kernel

theorem step83173 : Forces 13 101 10 [1,4,7,0,6,8,0,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83174 : Forces 13 101 10 [1,4,7,0,6,8,0,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step83175 : Forces 13 101 10 [1,4,7,0,6,8,0,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39931 : Forces 13 101 9 [1,4,7,0,6,8,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83171⟩, True.intro⟩, True.intro⟩, step83172⟩, step83173⟩, True.intro⟩, step83174⟩, step83175⟩, True.intro⟩
  decide +kernel

theorem step83176 : Forces 13 101 10 [1,4,7,0,6,0,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83177 : Forces 13 101 10 [1,4,7,9,6,0,8,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step144018 : Forces 13 101 11 [1,4,7,0,6,9,8,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step144019 : Forces 13 101 11 [1,4,7,10,6,9,8,0,3,0,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step144020 : Forces 13 101 11 [1,4,7,0,6,9,8,10,3,0,0,2] [] Required := by
  refine priced 10001 [(208,p 0x1964c5246290314718a30c51499041882084102),(313,p 0x1964c5246290314714a30a51488c41852082902),(1875,p 0x64a5282108)] ?_
  decide +kernel

theorem step144021 : Forces 13 101 11 [1,4,7,0,6,9,8,0,3,10,0,2] [] Required := by
  refine priced 10002 [(682,p 0x19316a18b499290714830941478c41862083102),(1136,p 0x18b5884202108),(1137,p 0x62d6)] ?_
  decide +kernel

theorem step144022 : Forces 13 101 11 [1,4,7,0,6,9,8,0,3,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step83178 : Forces 13 101 10 [1,4,7,0,6,9,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144020⟩, True.intro⟩, step144021⟩, step144022⟩, True.intro⟩
  decide +kernel

theorem step83179 : Forces 13 101 10 [1,4,7,0,6,0,8,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83180 : Forces 13 101 10 [1,4,7,0,6,0,8,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step83181 : Forces 13 101 10 [1,4,7,0,6,0,8,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39932 : Forces 13 101 9 [1,4,7,0,6,0,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83177⟩, True.intro⟩, step83178⟩, True.intro⟩, step83179⟩, True.intro⟩, step83180⟩, step83181⟩, True.intro⟩
  decide +kernel

theorem step39933 : Forces 13 101 9 [1,4,7,0,6,0,0,8,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step39934 : Forces 13 101 9 [1,4,7,0,6,0,0,0,3,8,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step83182 : Forces 13 101 10 [1,4,7,0,6,0,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step83183 : Forces 13 101 10 [1,4,7,9,6,0,0,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step385554 : Forces 13 101 14 [1,4,7,0,6,9,0,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step385555 : Forces 13 101 14 [1,4,7,13,6,9,0,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step422877 : Forces 13 101 15 [1,4,7,0,6,9,13,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422878 : Forces 13 101 15 [1,4,7,14,6,9,13,0,3,0,8,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step422879 : Forces 13 101 15 [1,4,7,0,6,9,13,14,3,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step422880 : Forces 13 101 15 [1,4,7,0,6,9,13,0,3,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step385556 : Forces 13 101 14 [1,4,7,0,6,9,13,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step422877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422879⟩, True.intro⟩, step422880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385557 : Forces 13 101 14 [1,4,7,0,6,9,0,13,3,0,8,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520a92730939478c41862083102),(3,p 0xa94a48739c2108)] ?_
  decide +kernel

theorem step385558 : Forces 13 101 14 [1,4,7,0,6,9,0,0,3,13,8,2] [] Required := by
  refine priced 9999 [(769,p 0x2a98e730739468a41852082902),(3077,p 0x4c739c2108)] ?_
  decide +kernel

theorem step315383 : Forces 13 101 13 [1,4,7,0,6,9,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step385554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385555⟩, True.intro⟩, True.intro⟩, step385556⟩, step385557⟩, True.intro⟩, step385558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222120 : Forces 13 101 12 [1,4,7,0,6,9,0,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step315383
  decide +kernel

theorem step144023 : Forces 13 101 11 [1,4,7,0,6,9,0,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step222120
  decide +kernel

theorem step83184 : Forces 13 101 10 [1,4,7,0,6,9,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144023
  decide +kernel

theorem step385559 : Forces 13 101 14 [1,4,7,0,6,0,9,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step385560 : Forces 13 101 14 [1,4,7,13,6,0,9,0,3,0,8,2] [] Required := by
  refine priced 10001 [(435,p 0x64c524c94839324c50e620630c3184),(435,p 0x1931492a4a0e4c73143188),(434,p 0xc98a49325071e398a)] ?_
  decide +kernel

theorem step422881 : Forces 13 101 15 [1,4,7,0,6,13,9,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422882 : Forces 13 101 15 [1,4,7,14,6,13,9,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step440523 : Forces 13 101 16 [1,4,7,0,6,13,9,14,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440524 : Forces 13 101 16 [1,4,7,15,6,13,9,14,3,0,8,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step440525 : Forces 13 101 16 [1,4,7,0,6,13,9,14,3,15,8,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step422883 : Forces 13 101 15 [1,4,7,0,6,13,9,14,3,0,8,2] [] Required := by
  refine splitGap ?_ step440523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422884 : Forces 13 101 15 [1,4,7,0,6,13,9,0,3,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step385561 : Forces 13 101 14 [1,4,7,0,6,13,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step422881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422883⟩, True.intro⟩, step422884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422885 : Forces 13 101 15 [1,4,7,0,6,0,9,13,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step422886 : Forces 13 101 15 [1,4,7,14,6,0,9,13,3,0,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step440526 : Forces 13 101 16 [1,4,7,0,6,14,9,13,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440527 : Forces 13 101 16 [1,4,7,15,6,14,9,13,3,0,8,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step440528 : Forces 13 101 16 [1,4,7,0,6,14,9,13,3,15,8,2] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step422887 : Forces 13 101 15 [1,4,7,0,6,14,9,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step440526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422888 : Forces 13 101 15 [1,4,7,0,6,0,9,13,3,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step385562 : Forces 13 101 14 [1,4,7,0,6,0,9,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step422885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422886⟩, True.intro⟩, step422887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385563 : Forces 13 101 14 [1,4,7,0,6,0,9,0,3,13,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e3c731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step315384 : Forces 13 101 13 [1,4,7,0,6,0,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step385559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385560⟩, True.intro⟩, step385561⟩, True.intro⟩, step385562⟩, True.intro⟩, step385563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222121 : Forces 13 101 12 [1,4,7,0,6,0,9,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step315384
  decide +kernel

theorem step144024 : Forces 13 101 11 [1,4,7,0,6,0,9,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step222121
  decide +kernel

theorem step83185 : Forces 13 101 10 [1,4,7,0,6,0,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144024
  decide +kernel

theorem step83186 : Forces 13 101 10 [1,4,7,0,6,0,0,9,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83187 : Forces 13 101 10 [1,4,7,0,6,0,0,0,3,9,8,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step39935 : Forces 13 101 9 [1,4,7,0,6,0,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83183⟩, True.intro⟩, step83184⟩, step83185⟩, step83186⟩, True.intro⟩, step83187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18005 : Forces 13 101 8 [1,4,7,0,6,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39930⟩, True.intro⟩, step39931⟩, step39932⟩, step39933⟩, True.intro⟩, step39934⟩, step39935⟩, True.intro⟩
  decide +kernel

theorem step39936 : Forces 13 101 9 [1,4,0,7,6,0,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step39937 : Forces 13 101 9 [1,4,8,7,6,0,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step83188 : Forces 13 101 10 [1,4,0,7,6,8,0,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step83189 : Forces 13 101 10 [1,4,9,7,6,8,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83190 : Forces 13 101 10 [1,4,0,7,6,8,9,0,3,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x1964c524c9483894184a0a34618830c2),(834,p 0xcaa5292)] ?_
  decide +kernel

theorem step83191 : Forces 13 101 10 [1,4,0,7,6,8,0,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step83192 : Forces 13 101 10 [1,4,0,7,6,8,0,0,3,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4316932a92730739439c834518828c2),(1,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step144025 : Forces 13 101 11 [1,4,0,7,6,8,0,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step144026 : Forces 13 101 11 [1,4,10,7,6,8,0,0,3,0,9,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step315385 : Forces 13 101 13 [1,4,0,7,6,8,10,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315386 : Forces 13 101 13 [1,4,12,7,6,8,10,0,3,0,9,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step315387 : Forces 13 101 13 [1,4,0,7,6,8,10,12,3,0,9,2] [] Required := by
  refine priced 49 [(4,p 0xc98a48c520528e34518828c2),(1,p 0x64a52452902c518828c2)] ?_
  decide +kernel

theorem step315388 : Forces 13 101 13 [1,4,0,7,6,8,10,0,3,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step222122 : Forces 13 101 12 [1,4,0,7,6,8,10,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315387⟩, True.intro⟩, step315388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144027 : Forces 13 101 11 [1,4,0,7,6,8,10,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222122
  decide +kernel

theorem step144028 : Forces 13 101 11 [1,4,0,7,6,8,0,10,3,0,9,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step144029 : Forces 13 101 11 [1,4,0,7,6,8,0,0,3,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step83193 : Forces 13 101 10 [1,4,0,7,6,8,0,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144027⟩, step144028⟩, True.intro⟩, step144029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39938 : Forces 13 101 9 [1,4,0,7,6,8,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83190⟩, step83191⟩, True.intro⟩, step83192⟩, step83193⟩, True.intro⟩
  decide +kernel

theorem step83194 : Forces 13 101 10 [1,4,0,7,6,0,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step83195 : Forces 13 101 10 [1,4,9,7,6,0,8,0,3,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step144030 : Forces 13 101 11 [1,4,0,7,6,9,8,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a2c518828c2),(1,p 0xcb262924c941c420c24418820c2),(1,p 0x19314a26420e1c318818c2)] ?_
  decide +kernel

theorem step144031 : Forces 13 101 11 [1,4,10,7,6,9,8,0,3,0,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step144032 : Forces 13 101 11 [1,4,0,7,6,9,8,10,3,0,0,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step144033 : Forces 13 101 11 [1,4,0,7,6,9,8,0,3,10,0,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step222123 : Forces 13 101 12 [1,4,0,7,6,9,8,0,3,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step222124 : Forces 13 101 12 [1,4,11,7,6,9,8,0,3,0,10,2] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step222125 : Forces 13 101 12 [1,4,0,7,6,9,8,11,3,0,10,2] [] Required := by
  refine collision 3 6 6 9 22 ?_
  decide +kernel

theorem step222126 : Forces 13 101 12 [1,4,0,7,6,9,8,0,3,11,10,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step144034 : Forces 13 101 11 [1,4,0,7,6,9,8,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step222123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222125⟩, True.intro⟩, step222126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83196 : Forces 13 101 10 [1,4,0,7,6,9,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144032⟩, True.intro⟩, step144033⟩, step144034⟩, True.intro⟩
  decide +kernel

theorem step83197 : Forces 13 101 10 [1,4,0,7,6,0,8,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step83198 : Forces 13 101 10 [1,4,0,7,6,0,8,0,3,9,0,2] [] Required := by
  refine priced 50 [(4,p 0x3262d4316932520e4c731439882c518828c2),(2,p 0x3262d431692a4a0e3c731439882c418820c2),(3,p 0xc5ac318c)] ?_
  decide +kernel

theorem step144035 : Forces 13 101 11 [1,4,0,7,6,0,8,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step144036 : Forces 13 101 11 [1,4,10,7,6,0,8,0,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step315389 : Forces 13 101 13 [1,4,0,7,6,10,8,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315390 : Forces 13 101 13 [1,4,12,7,6,10,8,0,3,0,9,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step315391 : Forces 13 101 13 [1,4,0,7,6,10,8,12,3,0,9,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step315392 : Forces 13 101 13 [1,4,0,7,6,10,8,0,3,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step222127 : Forces 13 101 12 [1,4,0,7,6,10,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315391⟩, True.intro⟩, step315392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144037 : Forces 13 101 11 [1,4,0,7,6,10,8,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222127
  decide +kernel

theorem step144038 : Forces 13 101 11 [1,4,0,7,6,0,8,10,3,0,9,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step144039 : Forces 13 101 11 [1,4,0,7,6,0,8,0,3,10,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step83199 : Forces 13 101 10 [1,4,0,7,6,0,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144036⟩, True.intro⟩, True.intro⟩, step144037⟩, True.intro⟩, step144038⟩, True.intro⟩, step144039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39939 : Forces 13 101 9 [1,4,0,7,6,0,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83195⟩, True.intro⟩, True.intro⟩, step83196⟩, True.intro⟩, step83197⟩, True.intro⟩, step83198⟩, step83199⟩, True.intro⟩
  decide +kernel

theorem step39940 : Forces 13 101 9 [1,4,0,7,6,0,0,8,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step39941 : Forces 13 101 9 [1,4,0,7,6,0,0,0,3,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a862d26554c7314398834518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step83200 : Forces 13 101 10 [1,4,0,7,6,0,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step83201 : Forces 13 101 10 [1,4,9,7,6,0,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step222128 : Forces 13 101 12 [1,4,0,7,6,9,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222129 : Forces 13 101 12 [1,4,11,7,6,9,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step315393 : Forces 13 101 13 [1,4,0,7,6,9,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315394 : Forces 13 101 13 [1,4,12,7,6,9,11,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step315395 : Forces 13 101 13 [1,4,0,7,6,9,11,12,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step315396 : Forces 13 101 13 [1,4,0,7,6,9,11,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222130 : Forces 13 101 12 [1,4,0,7,6,9,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315395⟩, True.intro⟩, step315396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222131 : Forces 13 101 12 [1,4,0,7,6,9,0,11,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step222132 : Forces 13 101 12 [1,4,0,7,6,9,0,0,3,11,8,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step144040 : Forces 13 101 11 [1,4,0,7,6,9,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222130⟩, step222131⟩, True.intro⟩, step222132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83202 : Forces 13 101 10 [1,4,0,7,6,9,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144040
  decide +kernel

theorem step222133 : Forces 13 101 12 [1,4,0,7,6,0,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222134 : Forces 13 101 12 [1,4,11,7,6,0,9,0,3,0,8,2] [] Required := by
  refine priced 9997 [(235,p 0x32629264c41c99262883103986),(118,p 0x32629264c41c99062873103186),(823,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step315397 : Forces 13 101 13 [1,4,0,7,6,11,9,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315398 : Forces 13 101 13 [1,4,12,7,6,11,9,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315399 : Forces 13 101 13 [1,4,0,7,6,11,9,12,3,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step315400 : Forces 13 101 13 [1,4,0,7,6,11,9,0,3,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step222135 : Forces 13 101 12 [1,4,0,7,6,11,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315399⟩, True.intro⟩, step315400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222136 : Forces 13 101 12 [1,4,0,7,6,0,9,11,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step315401 : Forces 13 101 13 [1,4,0,7,6,0,9,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315402 : Forces 13 101 13 [1,4,12,7,6,0,9,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step315403 : Forces 13 101 13 [1,4,0,7,6,12,9,0,3,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step315404 : Forces 13 101 13 [1,4,0,7,6,0,9,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222137 : Forces 13 101 12 [1,4,0,7,6,0,9,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315402⟩, True.intro⟩, True.intro⟩, step315403⟩, True.intro⟩, step315404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144041 : Forces 13 101 11 [1,4,0,7,6,0,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222134⟩, True.intro⟩, True.intro⟩, step222135⟩, True.intro⟩, step222136⟩, True.intro⟩, step222137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83203 : Forces 13 101 10 [1,4,0,7,6,0,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144041
  decide +kernel

theorem step83204 : Forces 13 101 10 [1,4,0,7,6,0,0,9,3,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step83205 : Forces 13 101 10 [1,4,0,7,6,0,0,0,3,9,8,2] [] Required := by
  refine priced 10003 [(1429,p 0x5d33c731431882c418820c2),(1428,p 0x89e318c),(1429,p 0x1e318c)] ?_
  decide +kernel

theorem step39942 : Forces 13 101 9 [1,4,0,7,6,0,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83201⟩, True.intro⟩, True.intro⟩, step83202⟩, step83203⟩, step83204⟩, True.intro⟩, step83205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18006 : Forces 13 101 8 [1,4,0,7,6,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39937⟩, True.intro⟩, True.intro⟩, step39938⟩, step39939⟩, step39940⟩, True.intro⟩, step39941⟩, step39942⟩, True.intro⟩
  decide +kernel

theorem step39943 : Forces 13 101 9 [1,4,0,0,6,7,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step39944 : Forces 13 101 9 [1,4,8,0,6,7,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step83206 : Forces 13 101 10 [1,4,0,8,6,7,0,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step83207 : Forces 13 101 10 [1,4,9,8,6,7,0,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step83208 : Forces 13 101 10 [1,4,0,8,6,7,9,0,3,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x1964c524c9483894184a0a34618830c2),(834,p 0xcaa5292)] ?_
  decide +kernel

theorem step83209 : Forces 13 101 10 [1,4,0,8,6,7,0,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step83210 : Forces 13 101 10 [1,4,0,8,6,7,0,0,3,9,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d4316932a92730939439c834618830c2),(834,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step144042 : Forces 13 101 11 [1,4,0,8,6,7,0,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step144043 : Forces 13 101 11 [1,4,10,8,6,7,0,0,3,0,9,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step315405 : Forces 13 101 13 [1,4,0,8,6,7,10,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315406 : Forces 13 101 13 [1,4,12,8,6,7,10,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315407 : Forces 13 101 13 [1,4,0,8,6,7,10,12,3,0,9,2] [] Required := by
  refine priced 49 [(4,p 0xc98a48c520528e34518828c2),(1,p 0x64a52452902c518828c2)] ?_
  decide +kernel

theorem step315408 : Forces 13 101 13 [1,4,0,8,6,7,10,0,3,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step222138 : Forces 13 101 12 [1,4,0,8,6,7,10,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315407⟩, True.intro⟩, step315408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144044 : Forces 13 101 11 [1,4,0,8,6,7,10,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222138
  decide +kernel

theorem step144045 : Forces 13 101 11 [1,4,0,8,6,7,0,10,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144046 : Forces 13 101 11 [1,4,0,8,6,7,0,0,3,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step83211 : Forces 13 101 10 [1,4,0,8,6,7,0,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144044⟩, step144045⟩, True.intro⟩, step144046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39945 : Forces 13 101 9 [1,4,0,8,6,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83208⟩, step83209⟩, True.intro⟩, step83210⟩, step83211⟩, True.intro⟩
  decide +kernel

theorem step83212 : Forces 13 101 10 [1,4,0,0,6,7,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83213 : Forces 13 101 10 [1,4,9,0,6,7,8,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step83214 : Forces 13 101 10 [1,4,0,9,6,7,8,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step83215 : Forces 13 101 10 [1,4,0,0,6,7,8,9,3,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0xcb26292314814a38f34518828c2),(294,p 0x659314916a40f2c518828c2),(294,p 0x659314916a40d2c518828c2),(589,p 0x32c94a48b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step144047 : Forces 13 101 11 [1,4,0,0,6,7,8,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144048 : Forces 13 101 11 [1,4,10,0,6,7,8,0,3,9,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step144049 : Forces 13 101 11 [1,4,0,10,6,7,8,0,3,9,0,2] [] Required := by
  refine priced 10001 [(526,p 0xc98b50c5a4c94838a4184a0a34618830c2),(527,p 0x64c5a862d254941c420c2c418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step144050 : Forces 13 101 11 [1,4,0,0,6,7,8,10,3,9,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144051 : Forces 13 101 11 [1,4,0,0,6,7,8,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83216 : Forces 13 101 10 [1,4,0,0,6,7,8,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144048⟩, step144049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144050⟩, True.intro⟩, True.intro⟩, step144051⟩, True.intro⟩
  decide +kernel

theorem step144052 : Forces 13 101 11 [1,4,0,0,6,7,8,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144053 : Forces 13 101 11 [1,4,10,0,6,7,8,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step315409 : Forces 13 101 13 [1,4,0,10,6,7,8,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315410 : Forces 13 101 13 [1,4,12,10,6,7,8,0,3,0,9,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step315411 : Forces 13 101 13 [1,4,0,10,6,7,8,12,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step315412 : Forces 13 101 13 [1,4,0,10,6,7,8,0,3,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step222139 : Forces 13 101 12 [1,4,0,10,6,7,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315411⟩, True.intro⟩, step315412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144054 : Forces 13 101 11 [1,4,0,10,6,7,8,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222139
  decide +kernel

theorem step144055 : Forces 13 101 11 [1,4,0,0,6,7,8,10,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144056 : Forces 13 101 11 [1,4,0,0,6,7,8,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step83217 : Forces 13 101 10 [1,4,0,0,6,7,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144053⟩, step144054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144055⟩, True.intro⟩, step144056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39946 : Forces 13 101 9 [1,4,0,0,6,7,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83213⟩, step83214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83215⟩, True.intro⟩, step83216⟩, step83217⟩, True.intro⟩
  decide +kernel

theorem step39947 : Forces 13 101 9 [1,4,0,0,6,7,0,8,3,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x659314918a41524e612728f34618830c2),(694,p 0x659314918a41524e612728d2c518828c2),(139,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step83218 : Forces 13 101 10 [1,4,0,0,6,7,0,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83219 : Forces 13 101 10 [1,4,9,0,6,7,0,0,3,8,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step83220 : Forces 13 101 10 [1,4,0,9,6,7,0,0,3,8,0,2] [] Required := by
  refine priced 10002 [(588,p 0x3262d4316932a94730939439c834618830c2),(294,p 0x19316a18b49544739839ca24318818c2),(589,p 0x19316a18b4933c739839ca1c318818c2)] ?_
  decide +kernel

theorem step144057 : Forces 13 101 11 [1,4,0,0,6,7,9,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144058 : Forces 13 101 11 [1,4,10,0,6,7,9,0,3,8,0,2] [] Required := by
  refine priced 10002 [(682,p 0x19316a18b499290714830941478c41862083102),(1136,p 0x18b5884202108),(1137,p 0x62d6)] ?_
  decide +kernel

theorem step144059 : Forces 13 101 11 [1,4,0,10,6,7,9,0,3,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step144060 : Forces 13 101 11 [1,4,0,0,6,7,9,10,3,8,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144061 : Forces 13 101 11 [1,4,0,0,6,7,9,0,3,8,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step83221 : Forces 13 101 10 [1,4,0,0,6,7,9,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144058⟩, step144059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144060⟩, True.intro⟩, True.intro⟩, step144061⟩, True.intro⟩
  decide +kernel

theorem step83222 : Forces 13 101 10 [1,4,0,0,6,7,0,9,3,8,0,2] [] Required := by
  refine priced 9999 [(444,p 0x3262d4316918b41524e610728d34618830c2),(667,p 0x3262d4316918b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step83223 : Forces 13 101 10 [1,4,0,0,6,7,0,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step39948 : Forces 13 101 9 [1,4,0,0,6,7,0,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83219⟩, step83220⟩, True.intro⟩, True.intro⟩, step83221⟩, step83222⟩, True.intro⟩, True.intro⟩, step83223⟩, True.intro⟩
  decide +kernel

theorem step83224 : Forces 13 101 10 [1,4,0,0,6,7,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83225 : Forces 13 101 10 [1,4,9,0,6,7,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step222140 : Forces 13 101 12 [1,4,0,9,6,7,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222141 : Forces 13 101 12 [1,4,11,9,6,7,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step315413 : Forces 13 101 13 [1,4,0,9,6,7,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315414 : Forces 13 101 13 [1,4,12,9,6,7,11,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step315415 : Forces 13 101 13 [1,4,0,9,6,7,11,12,3,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step315416 : Forces 13 101 13 [1,4,0,9,6,7,11,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222142 : Forces 13 101 12 [1,4,0,9,6,7,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315415⟩, True.intro⟩, step315416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222143 : Forces 13 101 12 [1,4,0,9,6,7,0,11,3,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0xc98a48c520a92730939439c834618830c2),(834,p 0x54a52439ce)] ?_
  decide +kernel

theorem step222144 : Forces 13 101 12 [1,4,0,9,6,7,0,0,3,11,8,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step144062 : Forces 13 101 11 [1,4,0,9,6,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222142⟩, step222143⟩, True.intro⟩, step222144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83226 : Forces 13 101 10 [1,4,0,9,6,7,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144062
  decide +kernel

theorem step222145 : Forces 13 101 12 [1,4,0,0,6,7,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step222146 : Forces 13 101 12 [1,4,11,0,6,7,9,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315417 : Forces 13 101 13 [1,4,0,11,6,7,9,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315418 : Forces 13 101 13 [1,4,12,11,6,7,9,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315419 : Forces 13 101 13 [1,4,0,11,6,7,9,12,3,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step315420 : Forces 13 101 13 [1,4,0,11,6,7,9,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222147 : Forces 13 101 12 [1,4,0,11,6,7,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315419⟩, True.intro⟩, step315420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315421 : Forces 13 101 13 [1,4,0,0,6,7,9,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step315422 : Forces 13 101 13 [1,4,12,0,6,7,9,11,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315423 : Forces 13 101 13 [1,4,0,12,6,7,9,11,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315424 : Forces 13 101 13 [1,4,0,0,6,7,9,11,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step222148 : Forces 13 101 12 [1,4,0,0,6,7,9,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315422⟩, step315423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222149 : Forces 13 101 12 [1,4,0,0,6,7,9,0,3,11,8,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step144063 : Forces 13 101 11 [1,4,0,0,6,7,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222146⟩, step222147⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222148⟩, True.intro⟩, step222149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83227 : Forces 13 101 10 [1,4,0,0,6,7,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144063
  decide +kernel

theorem step222150 : Forces 13 101 12 [1,4,0,0,6,7,0,9,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step422889 : Forces 13 101 15 [1,4,11,0,6,7,0,9,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step422890 : Forces 13 101 15 [1,4,11,14,6,7,0,9,3,0,8,2] [] Required := by
  refine priced 4999 [(345,p 0xc98a48c520a92730939439c8),(172,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step450128 : Forces 13 101 18 [1,4,11,0,6,7,14,9,3,0,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450129 : Forces 13 101 18 [1,4,11,17,6,7,14,9,3,0,8,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step450130 : Forces 13 101 18 [1,4,11,0,6,7,14,9,3,17,8,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step447866 : Forces 13 101 17 [1,4,11,0,6,7,14,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step450128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440529 : Forces 13 101 16 [1,4,11,0,6,7,14,9,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step447866
  decide +kernel

theorem step422891 : Forces 13 101 15 [1,4,11,0,6,7,14,9,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step440529
  decide +kernel

theorem step422892 : Forces 13 101 15 [1,4,11,0,6,7,0,9,3,14,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step385564 : Forces 13 101 14 [1,4,11,0,6,7,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step422889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422890⟩, True.intro⟩, True.intro⟩, step422891⟩, True.intro⟩, True.intro⟩, step422892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315425 : Forces 13 101 13 [1,4,11,0,6,7,0,9,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step385564
  decide +kernel

theorem step222151 : Forces 13 101 12 [1,4,11,0,6,7,0,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315425
  decide +kernel

theorem step222152 : Forces 13 101 12 [1,4,0,11,6,7,0,9,3,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939439c834618830c2),(834,p 0xa52839ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step222153 : Forces 13 101 12 [1,4,0,0,6,7,11,9,3,0,8,2] [] Required := by
  refine priced 40 [(3,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d2c418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step222154 : Forces 13 101 12 [1,4,0,0,6,7,0,9,3,11,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step144064 : Forces 13 101 11 [1,4,0,0,6,7,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step222150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222151⟩, step222152⟩, True.intro⟩, True.intro⟩, step222153⟩, True.intro⟩, True.intro⟩, step222154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83228 : Forces 13 101 10 [1,4,0,0,6,7,0,9,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144064
  decide +kernel

theorem step83229 : Forces 13 101 10 [1,4,0,0,6,7,0,0,3,9,8,2] [] Required := by
  refine priced 9999 [(476,p 0x55320e60e728d1c318818c2),(1429,p 0x54f1ce60e728d1c318818c2),(1428,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step39949 : Forces 13 101 9 [1,4,0,0,6,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83225⟩, step83226⟩, True.intro⟩, True.intro⟩, step83227⟩, step83228⟩, True.intro⟩, step83229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18007 : Forces 13 101 8 [1,4,0,0,6,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39944⟩, step39945⟩, True.intro⟩, True.intro⟩, step39946⟩, step39947⟩, True.intro⟩, step39948⟩, step39949⟩, True.intro⟩
  decide +kernel

end Pure13L101
