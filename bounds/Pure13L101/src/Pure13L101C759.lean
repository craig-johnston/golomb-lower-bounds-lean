import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66729 : Forces 13 101 10 [1,6,0,0,8,0,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step122150 : Forces 13 101 11 [1,6,9,0,8,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step195118 : Forces 13 101 12 [1,6,9,10,8,0,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step195119 : Forces 13 101 12 [1,6,9,10,8,11,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step284009 : Forces 13 101 13 [1,6,9,10,8,0,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284010 : Forces 13 101 13 [1,6,9,10,8,12,11,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step284011 : Forces 13 101 13 [1,6,9,10,8,0,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284012 : Forces 13 101 13 [1,6,9,10,8,0,11,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195120 : Forces 13 101 12 [1,6,9,10,8,0,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284010⟩, True.intro⟩, step284011⟩, True.intro⟩, step284012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195121 : Forces 13 101 12 [1,6,9,10,8,0,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195122 : Forces 13 101 12 [1,6,9,10,8,0,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122151 : Forces 13 101 11 [1,6,9,10,8,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195119⟩, step195120⟩, step195121⟩, True.intro⟩, step195122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195123 : Forces 13 101 12 [1,6,9,0,8,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step284013 : Forces 13 101 13 [1,6,9,11,8,10,0,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step366142 : Forces 13 101 14 [1,6,9,11,8,10,12,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366143 : Forces 13 101 14 [1,6,9,11,8,10,12,13,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step366144 : Forces 13 101 14 [1,6,9,11,8,10,12,0,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284014 : Forces 13 101 13 [1,6,9,11,8,10,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366143⟩, True.intro⟩, step366144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284015 : Forces 13 101 13 [1,6,9,11,8,10,0,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284016 : Forces 13 101 13 [1,6,9,11,8,10,0,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step195124 : Forces 13 101 12 [1,6,9,11,8,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284014⟩, step284015⟩, True.intro⟩, step284016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284017 : Forces 13 101 13 [1,6,9,0,8,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284018 : Forces 13 101 13 [1,6,9,12,8,10,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step284019 : Forces 13 101 13 [1,6,9,0,8,10,11,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284020 : Forces 13 101 13 [1,6,9,0,8,10,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195125 : Forces 13 101 12 [1,6,9,0,8,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284019⟩, True.intro⟩, step284020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195126 : Forces 13 101 12 [1,6,9,0,8,10,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195127 : Forces 13 101 12 [1,6,9,0,8,10,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122152 : Forces 13 101 11 [1,6,9,0,8,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195124⟩, True.intro⟩, True.intro⟩, step195125⟩, step195126⟩, True.intro⟩, step195127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195128 : Forces 13 101 12 [1,6,9,0,8,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step284021 : Forces 13 101 13 [1,6,9,11,8,0,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284022 : Forces 13 101 13 [1,6,9,11,8,12,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step284023 : Forces 13 101 13 [1,6,9,11,8,0,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284024 : Forces 13 101 13 [1,6,9,11,8,0,10,0,4,12,2,3] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step195129 : Forces 13 101 12 [1,6,9,11,8,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284022⟩, True.intro⟩, step284023⟩, True.intro⟩, step284024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284025 : Forces 13 101 13 [1,6,9,0,8,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284026 : Forces 13 101 13 [1,6,9,12,8,11,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step284027 : Forces 13 101 13 [1,6,9,0,8,11,10,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284028 : Forces 13 101 13 [1,6,9,0,8,11,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195130 : Forces 13 101 12 [1,6,9,0,8,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284027⟩, True.intro⟩, step284028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195131 : Forces 13 101 12 [1,6,9,0,8,0,10,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195132 : Forces 13 101 12 [1,6,9,0,8,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122153 : Forces 13 101 11 [1,6,9,0,8,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195129⟩, True.intro⟩, step195130⟩, True.intro⟩, step195131⟩, True.intro⟩, step195132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195133 : Forces 13 101 12 [1,6,9,0,8,0,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step284029 : Forces 13 101 13 [1,6,9,11,8,0,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step284030 : Forces 13 101 13 [1,6,9,11,8,12,0,10,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step284031 : Forces 13 101 13 [1,6,9,11,8,0,12,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step284032 : Forces 13 101 13 [1,6,9,11,8,0,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195134 : Forces 13 101 12 [1,6,9,11,8,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284030⟩, step284031⟩, True.intro⟩, True.intro⟩, step284032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284033 : Forces 13 101 13 [1,6,9,0,8,11,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step366145 : Forces 13 101 14 [1,6,9,12,8,11,0,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step366146 : Forces 13 101 14 [1,6,9,12,8,11,13,10,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366147 : Forces 13 101 14 [1,6,9,12,8,11,0,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284034 : Forces 13 101 13 [1,6,9,12,8,11,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366146⟩, True.intro⟩, True.intro⟩, step366147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366148 : Forces 13 101 14 [1,6,9,0,8,11,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366149 : Forces 13 101 14 [1,6,9,13,8,11,12,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step366150 : Forces 13 101 14 [1,6,9,0,8,11,12,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284035 : Forces 13 101 13 [1,6,9,0,8,11,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284036 : Forces 13 101 13 [1,6,9,0,8,11,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195135 : Forces 13 101 12 [1,6,9,0,8,11,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284034⟩, True.intro⟩, True.intro⟩, step284035⟩, True.intro⟩, True.intro⟩, step284036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284037 : Forces 13 101 13 [1,6,9,0,8,0,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284038 : Forces 13 101 13 [1,6,9,12,8,0,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step366151 : Forces 13 101 14 [1,6,9,0,8,12,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366152 : Forces 13 101 14 [1,6,9,13,8,12,11,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step366153 : Forces 13 101 14 [1,6,9,0,8,12,11,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step284039 : Forces 13 101 13 [1,6,9,0,8,12,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284040 : Forces 13 101 13 [1,6,9,0,8,0,11,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step195136 : Forces 13 101 12 [1,6,9,0,8,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284038⟩, True.intro⟩, step284039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195137 : Forces 13 101 12 [1,6,9,0,8,0,0,10,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122154 : Forces 13 101 11 [1,6,9,0,8,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195134⟩, True.intro⟩, step195135⟩, step195136⟩, True.intro⟩, True.intro⟩, step195137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122155 : Forces 13 101 11 [1,6,9,0,8,0,0,0,4,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66730 : Forces 13 101 10 [1,6,9,0,8,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122151⟩, True.intro⟩, step122152⟩, step122153⟩, step122154⟩, True.intro⟩, step122155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122156 : Forces 13 101 11 [1,6,0,9,8,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step122157 : Forces 13 101 11 [1,6,10,9,8,0,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step195138 : Forces 13 101 12 [1,6,0,9,8,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195139 : Forces 13 101 12 [1,6,11,9,8,10,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step284041 : Forces 13 101 13 [1,6,0,9,8,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284042 : Forces 13 101 13 [1,6,12,9,8,10,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step284043 : Forces 13 101 13 [1,6,0,9,8,10,11,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step284044 : Forces 13 101 13 [1,6,0,9,8,10,11,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195140 : Forces 13 101 12 [1,6,0,9,8,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284043⟩, True.intro⟩, step284044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284045 : Forces 13 101 13 [1,6,0,9,8,10,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284046 : Forces 13 101 13 [1,6,12,9,8,10,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step284047 : Forces 13 101 13 [1,6,0,9,8,10,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step284048 : Forces 13 101 13 [1,6,0,9,8,10,0,11,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195141 : Forces 13 101 12 [1,6,0,9,8,10,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284047⟩, True.intro⟩, True.intro⟩, step284048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195142 : Forces 13 101 12 [1,6,0,9,8,10,0,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step122158 : Forces 13 101 11 [1,6,0,9,8,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195140⟩, step195141⟩, True.intro⟩, step195142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195143 : Forces 13 101 12 [1,6,0,9,8,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195144 : Forces 13 101 12 [1,6,11,9,8,0,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step284049 : Forces 13 101 13 [1,6,0,9,8,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284050 : Forces 13 101 13 [1,6,12,9,8,11,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step366154 : Forces 13 101 14 [1,6,0,9,8,11,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366155 : Forces 13 101 14 [1,6,13,9,8,11,10,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step366156 : Forces 13 101 14 [1,6,0,9,8,11,10,12,4,13,2,3] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step284051 : Forces 13 101 13 [1,6,0,9,8,11,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284052 : Forces 13 101 13 [1,6,0,9,8,11,10,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195145 : Forces 13 101 12 [1,6,0,9,8,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284051⟩, True.intro⟩, step284052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284053 : Forces 13 101 13 [1,6,0,9,8,0,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284054 : Forces 13 101 13 [1,6,12,9,8,0,10,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step366157 : Forces 13 101 14 [1,6,0,9,8,12,10,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366158 : Forces 13 101 14 [1,6,13,9,8,12,10,11,4,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step366159 : Forces 13 101 14 [1,6,0,9,8,12,10,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284055 : Forces 13 101 13 [1,6,0,9,8,12,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284056 : Forces 13 101 13 [1,6,0,9,8,0,10,11,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195146 : Forces 13 101 12 [1,6,0,9,8,0,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284054⟩, True.intro⟩, True.intro⟩, step284055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195147 : Forces 13 101 12 [1,6,0,9,8,0,10,0,4,11,2,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step122159 : Forces 13 101 11 [1,6,0,9,8,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195144⟩, True.intro⟩, True.intro⟩, step195145⟩, True.intro⟩, step195146⟩, True.intro⟩, step195147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195148 : Forces 13 101 12 [1,6,0,9,8,0,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195149 : Forces 13 101 12 [1,6,11,9,8,0,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step284057 : Forces 13 101 13 [1,6,0,9,8,11,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284058 : Forces 13 101 13 [1,6,12,9,8,11,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step366160 : Forces 13 101 14 [1,6,0,9,8,11,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366161 : Forces 13 101 14 [1,6,13,9,8,11,12,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step366162 : Forces 13 101 14 [1,6,0,9,8,11,12,10,4,13,2,3] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step284059 : Forces 13 101 13 [1,6,0,9,8,11,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284060 : Forces 13 101 13 [1,6,0,9,8,11,0,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195150 : Forces 13 101 12 [1,6,0,9,8,11,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284059⟩, True.intro⟩, True.intro⟩, step284060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284061 : Forces 13 101 13 [1,6,0,9,8,0,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284062 : Forces 13 101 13 [1,6,12,9,8,0,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step366163 : Forces 13 101 14 [1,6,0,9,8,12,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366164 : Forces 13 101 14 [1,6,13,9,8,12,11,10,4,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step366165 : Forces 13 101 14 [1,6,0,9,8,12,11,10,4,13,2,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step284063 : Forces 13 101 13 [1,6,0,9,8,12,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284064 : Forces 13 101 13 [1,6,0,9,8,0,11,10,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195151 : Forces 13 101 12 [1,6,0,9,8,0,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284062⟩, True.intro⟩, True.intro⟩, step284063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195152 : Forces 13 101 12 [1,6,0,9,8,0,0,10,4,11,2,3] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step122160 : Forces 13 101 11 [1,6,0,9,8,0,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195149⟩, True.intro⟩, True.intro⟩, step195150⟩, step195151⟩, True.intro⟩, True.intro⟩, step195152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122161 : Forces 13 101 11 [1,6,0,9,8,0,0,0,4,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x65344731439882c518828c2),(1,p 0x44f34631418c6),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step66731 : Forces 13 101 10 [1,6,0,9,8,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122157⟩, True.intro⟩, True.intro⟩, step122158⟩, step122159⟩, step122160⟩, True.intro⟩, step122161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122162 : Forces 13 101 11 [1,6,0,0,8,9,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step122163 : Forces 13 101 11 [1,6,10,0,8,9,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step195153 : Forces 13 101 12 [1,6,0,10,8,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step195154 : Forces 13 101 12 [1,6,11,10,8,9,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step284065 : Forces 13 101 13 [1,6,0,10,8,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284066 : Forces 13 101 13 [1,6,12,10,8,9,11,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step284067 : Forces 13 101 13 [1,6,0,10,8,9,11,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step284068 : Forces 13 101 13 [1,6,0,10,8,9,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195155 : Forces 13 101 12 [1,6,0,10,8,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284066⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284067⟩, True.intro⟩, step284068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284069 : Forces 13 101 13 [1,6,0,10,8,9,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284070 : Forces 13 101 13 [1,6,12,10,8,9,0,11,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step284071 : Forces 13 101 13 [1,6,0,10,8,9,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step284072 : Forces 13 101 13 [1,6,0,10,8,9,0,11,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195156 : Forces 13 101 12 [1,6,0,10,8,9,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284070⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284071⟩, True.intro⟩, True.intro⟩, step284072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195157 : Forces 13 101 12 [1,6,0,10,8,9,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step122164 : Forces 13 101 11 [1,6,0,10,8,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195155⟩, step195156⟩, True.intro⟩, step195157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195158 : Forces 13 101 12 [1,6,0,0,8,9,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195159 : Forces 13 101 12 [1,6,11,0,8,9,10,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step195160 : Forces 13 101 12 [1,6,0,11,8,9,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step284073 : Forces 13 101 13 [1,6,0,0,8,9,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284074 : Forces 13 101 13 [1,6,12,0,8,9,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step366166 : Forces 13 101 14 [1,6,0,12,8,9,10,11,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366167 : Forces 13 101 14 [1,6,13,12,8,9,10,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step366168 : Forces 13 101 14 [1,6,0,12,8,9,10,11,4,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step284075 : Forces 13 101 13 [1,6,0,12,8,9,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step366166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284076 : Forces 13 101 13 [1,6,0,0,8,9,10,11,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195161 : Forces 13 101 12 [1,6,0,0,8,9,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284074⟩, step284075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195162 : Forces 13 101 12 [1,6,0,0,8,9,10,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step122165 : Forces 13 101 11 [1,6,0,0,8,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195159⟩, step195160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195161⟩, True.intro⟩, step195162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195163 : Forces 13 101 12 [1,6,0,0,8,9,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step195164 : Forces 13 101 12 [1,6,11,0,8,9,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step284077 : Forces 13 101 13 [1,6,0,11,8,9,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284078 : Forces 13 101 13 [1,6,12,11,8,9,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step366169 : Forces 13 101 14 [1,6,0,11,8,9,12,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366170 : Forces 13 101 14 [1,6,13,11,8,9,12,10,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step366171 : Forces 13 101 14 [1,6,0,11,8,9,12,10,4,13,2,3] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step284079 : Forces 13 101 13 [1,6,0,11,8,9,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284080 : Forces 13 101 13 [1,6,0,11,8,9,0,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195165 : Forces 13 101 12 [1,6,0,11,8,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284079⟩, True.intro⟩, True.intro⟩, step284080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284081 : Forces 13 101 13 [1,6,0,0,8,9,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step366172 : Forces 13 101 14 [1,6,12,0,8,9,11,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366173 : Forces 13 101 14 [1,6,12,13,8,9,11,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step366174 : Forces 13 101 14 [1,6,12,0,8,9,11,10,4,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step284082 : Forces 13 101 13 [1,6,12,0,8,9,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284083 : Forces 13 101 13 [1,6,0,12,8,9,11,10,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step284084 : Forces 13 101 13 [1,6,0,0,8,9,11,10,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195166 : Forces 13 101 12 [1,6,0,0,8,9,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284082⟩, step284083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195167 : Forces 13 101 12 [1,6,0,0,8,9,0,10,4,11,2,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step122166 : Forces 13 101 11 [1,6,0,0,8,9,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195164⟩, step195165⟩, True.intro⟩, True.intro⟩, step195166⟩, True.intro⟩, True.intro⟩, step195167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122167 : Forces 13 101 11 [1,6,0,0,8,9,0,0,4,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step66732 : Forces 13 101 10 [1,6,0,0,8,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122163⟩, step122164⟩, True.intro⟩, True.intro⟩, step122165⟩, step122166⟩, True.intro⟩, step122167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122168 : Forces 13 101 11 [1,6,0,0,8,0,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step195168 : Forces 13 101 12 [1,6,10,0,8,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step284085 : Forces 13 101 13 [1,6,10,11,8,0,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284086 : Forces 13 101 13 [1,6,10,11,8,12,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step284087 : Forces 13 101 13 [1,6,10,11,8,0,9,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step284088 : Forces 13 101 13 [1,6,10,11,8,0,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195169 : Forces 13 101 12 [1,6,10,11,8,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284086⟩, True.intro⟩, step284087⟩, True.intro⟩, step284088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284089 : Forces 13 101 13 [1,6,10,0,8,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284090 : Forces 13 101 13 [1,6,10,12,8,11,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step284091 : Forces 13 101 13 [1,6,10,0,8,11,9,12,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step284092 : Forces 13 101 13 [1,6,10,0,8,11,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195170 : Forces 13 101 12 [1,6,10,0,8,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284091⟩, True.intro⟩, step284092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284093 : Forces 13 101 13 [1,6,10,0,8,0,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284094 : Forces 13 101 13 [1,6,10,12,8,0,9,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step284095 : Forces 13 101 13 [1,6,10,0,8,12,9,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step284096 : Forces 13 101 13 [1,6,10,0,8,0,9,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195171 : Forces 13 101 12 [1,6,10,0,8,0,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284094⟩, True.intro⟩, step284095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195172 : Forces 13 101 12 [1,6,10,0,8,0,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122169 : Forces 13 101 11 [1,6,10,0,8,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195169⟩, True.intro⟩, step195170⟩, True.intro⟩, step195171⟩, True.intro⟩, step195172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195173 : Forces 13 101 12 [1,6,0,10,8,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195174 : Forces 13 101 12 [1,6,11,10,8,0,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step284097 : Forces 13 101 13 [1,6,0,10,8,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284098 : Forces 13 101 13 [1,6,12,10,8,11,9,0,4,0,2,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step366175 : Forces 13 101 14 [1,6,0,10,8,11,9,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366176 : Forces 13 101 14 [1,6,13,10,8,11,9,12,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step366177 : Forces 13 101 14 [1,6,0,10,8,11,9,12,4,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step284099 : Forces 13 101 13 [1,6,0,10,8,11,9,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284100 : Forces 13 101 13 [1,6,0,10,8,11,9,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195175 : Forces 13 101 12 [1,6,0,10,8,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284099⟩, True.intro⟩, step284100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284101 : Forces 13 101 13 [1,6,0,10,8,0,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284102 : Forces 13 101 13 [1,6,12,10,8,0,9,11,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step284103 : Forces 13 101 13 [1,6,0,10,8,12,9,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step284104 : Forces 13 101 13 [1,6,0,10,8,0,9,11,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195176 : Forces 13 101 12 [1,6,0,10,8,0,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284102⟩, True.intro⟩, True.intro⟩, step284103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195177 : Forces 13 101 12 [1,6,0,10,8,0,9,0,4,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122170 : Forces 13 101 11 [1,6,0,10,8,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195174⟩, True.intro⟩, True.intro⟩, step195175⟩, True.intro⟩, step195176⟩, True.intro⟩, step195177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195178 : Forces 13 101 12 [1,6,0,0,8,10,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195179 : Forces 13 101 12 [1,6,11,0,8,10,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step195180 : Forces 13 101 12 [1,6,0,11,8,10,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step284105 : Forces 13 101 13 [1,6,0,0,8,10,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284106 : Forces 13 101 13 [1,6,12,0,8,10,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284107 : Forces 13 101 13 [1,6,0,12,8,10,9,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step284108 : Forces 13 101 13 [1,6,0,0,8,10,9,11,4,12,2,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step195181 : Forces 13 101 12 [1,6,0,0,8,10,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284106⟩, step284107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195182 : Forces 13 101 12 [1,6,0,0,8,10,9,0,4,11,2,3] [] Required := by
  refine priced 4 [(1,p 0xa90838d24318818c2)] ?_
  decide +kernel

theorem step122171 : Forces 13 101 11 [1,6,0,0,8,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195179⟩, step195180⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195181⟩, True.intro⟩, step195182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195183 : Forces 13 101 12 [1,6,0,0,8,0,9,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step284109 : Forces 13 101 13 [1,6,11,0,8,0,9,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284110 : Forces 13 101 13 [1,6,11,12,8,0,9,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step366178 : Forces 13 101 14 [1,6,11,0,8,12,9,10,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366179 : Forces 13 101 14 [1,6,11,13,8,12,9,10,4,0,2,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step366180 : Forces 13 101 14 [1,6,11,0,8,12,9,10,4,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step284111 : Forces 13 101 13 [1,6,11,0,8,12,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step366178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284112 : Forces 13 101 13 [1,6,11,0,8,0,9,10,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195184 : Forces 13 101 12 [1,6,11,0,8,0,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step284109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284110⟩, True.intro⟩, step284111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195185 : Forces 13 101 12 [1,6,0,11,8,0,9,10,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step195186 : Forces 13 101 12 [1,6,0,0,8,11,9,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step195187 : Forces 13 101 12 [1,6,0,0,8,0,9,10,4,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step122172 : Forces 13 101 11 [1,6,0,0,8,0,9,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step195183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195184⟩, step195185⟩, True.intro⟩, step195186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122173 : Forces 13 101 11 [1,6,0,0,8,0,9,0,4,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66733 : Forces 13 101 10 [1,6,0,0,8,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122169⟩, step122170⟩, True.intro⟩, step122171⟩, True.intro⟩, step122172⟩, True.intro⟩, step122173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122174 : Forces 13 101 11 [1,6,0,0,8,0,0,9,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step195188 : Forces 13 101 12 [1,6,10,0,8,0,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step284113 : Forces 13 101 13 [1,6,10,11,8,0,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step412745 : Forces 13 101 15 [1,6,10,11,8,12,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412746 : Forces 13 101 15 [1,6,10,11,8,12,14,9,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step412747 : Forces 13 101 15 [1,6,10,11,8,12,0,9,4,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step366181 : Forces 13 101 14 [1,6,10,11,8,12,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412746⟩, True.intro⟩, True.intro⟩, step412747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284114 : Forces 13 101 13 [1,6,10,11,8,12,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366181
  decide +kernel

theorem step284115 : Forces 13 101 13 [1,6,10,11,8,0,12,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step284116 : Forces 13 101 13 [1,6,10,11,8,0,0,9,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195189 : Forces 13 101 12 [1,6,10,11,8,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284114⟩, step284115⟩, True.intro⟩, True.intro⟩, step284116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284117 : Forces 13 101 13 [1,6,10,0,8,11,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412748 : Forces 13 101 15 [1,6,10,12,8,11,0,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step436098 : Forces 13 101 16 [1,6,10,12,8,11,14,9,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step436099 : Forces 13 101 16 [1,6,10,12,8,11,14,9,4,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step412749 : Forces 13 101 15 [1,6,10,12,8,11,14,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step436098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412750 : Forces 13 101 15 [1,6,10,12,8,11,0,9,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366182 : Forces 13 101 14 [1,6,10,12,8,11,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412749⟩, True.intro⟩, True.intro⟩, step412750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284118 : Forces 13 101 13 [1,6,10,12,8,11,0,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366182
  decide +kernel

theorem step412751 : Forces 13 101 15 [1,6,10,0,8,11,12,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412752 : Forces 13 101 15 [1,6,10,14,8,11,12,9,4,0,2,3] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step412753 : Forces 13 101 15 [1,6,10,0,8,11,12,9,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366183 : Forces 13 101 14 [1,6,10,0,8,11,12,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284119 : Forces 13 101 13 [1,6,10,0,8,11,12,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366183
  decide +kernel

theorem step284120 : Forces 13 101 13 [1,6,10,0,8,11,0,9,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195190 : Forces 13 101 12 [1,6,10,0,8,11,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284118⟩, True.intro⟩, True.intro⟩, step284119⟩, True.intro⟩, True.intro⟩, step284120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284121 : Forces 13 101 13 [1,6,10,0,8,0,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284122 : Forces 13 101 13 [1,6,10,12,8,0,11,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step284123 : Forces 13 101 13 [1,6,10,0,8,12,11,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step284124 : Forces 13 101 13 [1,6,10,0,8,0,11,9,4,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step195191 : Forces 13 101 12 [1,6,10,0,8,0,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284122⟩, True.intro⟩, step284123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195192 : Forces 13 101 12 [1,6,10,0,8,0,0,9,4,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step122175 : Forces 13 101 11 [1,6,10,0,8,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195189⟩, True.intro⟩, step195190⟩, step195191⟩, True.intro⟩, True.intro⟩, step195192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195193 : Forces 13 101 12 [1,6,0,10,8,0,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step195194 : Forces 13 101 12 [1,6,11,10,8,0,0,9,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step284125 : Forces 13 101 13 [1,6,0,10,8,11,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284126 : Forces 13 101 13 [1,6,12,10,8,11,0,9,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step412754 : Forces 13 101 15 [1,6,0,10,8,11,12,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412755 : Forces 13 101 15 [1,6,14,10,8,11,12,9,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step412756 : Forces 13 101 15 [1,6,0,10,8,11,12,9,4,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step366184 : Forces 13 101 14 [1,6,0,10,8,11,12,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284127 : Forces 13 101 13 [1,6,0,10,8,11,12,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366184
  decide +kernel

theorem step284128 : Forces 13 101 13 [1,6,0,10,8,11,0,9,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195195 : Forces 13 101 12 [1,6,0,10,8,11,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284127⟩, True.intro⟩, True.intro⟩, step284128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284129 : Forces 13 101 13 [1,6,0,10,8,0,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step284130 : Forces 13 101 13 [1,6,12,10,8,0,11,9,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step284131 : Forces 13 101 13 [1,6,0,10,8,12,11,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step284132 : Forces 13 101 13 [1,6,0,10,8,0,11,9,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step195196 : Forces 13 101 12 [1,6,0,10,8,0,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284130⟩, True.intro⟩, True.intro⟩, step284131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195197 : Forces 13 101 12 [1,6,0,10,8,0,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122176 : Forces 13 101 11 [1,6,0,10,8,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195194⟩, True.intro⟩, True.intro⟩, step195195⟩, step195196⟩, True.intro⟩, True.intro⟩, step195197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195198 : Forces 13 101 12 [1,6,0,0,8,10,0,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step195199 : Forces 13 101 12 [1,6,11,0,8,10,0,9,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step284133 : Forces 13 101 13 [1,6,0,11,8,10,0,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step284134 : Forces 13 101 13 [1,6,12,11,8,10,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step412757 : Forces 13 101 15 [1,6,0,11,8,10,12,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412758 : Forces 13 101 15 [1,6,14,11,8,10,12,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412759 : Forces 13 101 15 [1,6,0,11,8,10,12,9,4,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step366185 : Forces 13 101 14 [1,6,0,11,8,10,12,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284135 : Forces 13 101 13 [1,6,0,11,8,10,12,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366185
  decide +kernel

theorem step284136 : Forces 13 101 13 [1,6,0,11,8,10,0,9,4,12,2,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step195200 : Forces 13 101 12 [1,6,0,11,8,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284135⟩, True.intro⟩, True.intro⟩, step284136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284137 : Forces 13 101 13 [1,6,0,0,8,10,11,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step284138 : Forces 13 101 13 [1,6,12,0,8,10,11,9,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step284139 : Forces 13 101 13 [1,6,0,12,8,10,11,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step284140 : Forces 13 101 13 [1,6,0,0,8,10,11,9,4,12,2,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step195201 : Forces 13 101 12 [1,6,0,0,8,10,11,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284138⟩, step284139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195202 : Forces 13 101 12 [1,6,0,0,8,10,0,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122177 : Forces 13 101 11 [1,6,0,0,8,10,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195199⟩, step195200⟩, True.intro⟩, True.intro⟩, step195201⟩, True.intro⟩, True.intro⟩, step195202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195203 : Forces 13 101 12 [1,6,0,0,8,0,10,9,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step284141 : Forces 13 101 13 [1,6,11,0,8,0,10,9,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284142 : Forces 13 101 13 [1,6,11,12,8,0,10,9,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step412760 : Forces 13 101 15 [1,6,11,0,8,12,10,9,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412761 : Forces 13 101 15 [1,6,11,14,8,12,10,9,4,0,2,3] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step412762 : Forces 13 101 15 [1,6,11,0,8,12,10,9,4,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step366186 : Forces 13 101 14 [1,6,11,0,8,12,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step412760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284143 : Forces 13 101 13 [1,6,11,0,8,12,10,9,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step366186
  decide +kernel

theorem step284144 : Forces 13 101 13 [1,6,11,0,8,0,10,9,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step195204 : Forces 13 101 12 [1,6,11,0,8,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step284141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284142⟩, True.intro⟩, step284143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195205 : Forces 13 101 12 [1,6,0,11,8,0,10,9,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step195206 : Forces 13 101 12 [1,6,0,0,8,11,10,9,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step195207 : Forces 13 101 12 [1,6,0,0,8,0,10,9,4,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step122178 : Forces 13 101 11 [1,6,0,0,8,0,10,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step195203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195204⟩, step195205⟩, True.intro⟩, step195206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122179 : Forces 13 101 11 [1,6,0,0,8,0,0,9,4,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step66734 : Forces 13 101 10 [1,6,0,0,8,0,0,9,4,0,2,3] [] Required := by
  refine splitGap ?_ step122174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122175⟩, step122176⟩, True.intro⟩, step122177⟩, step122178⟩, True.intro⟩, True.intro⟩, step122179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66735 : Forces 13 101 10 [1,6,0,0,8,0,0,0,4,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step31518 : Forces 13 101 9 [1,6,0,0,8,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66730⟩, step66731⟩, True.intro⟩, step66732⟩, step66733⟩, step66734⟩, True.intro⟩, step66735⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
