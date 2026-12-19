import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31077 : Forces 13 101 9 [1,0,0,0,7,4,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step120791 : Forces 13 101 11 [1,8,0,0,7,4,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step280727 : Forces 13 101 13 [1,8,10,0,7,4,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step280728 : Forces 13 101 13 [1,8,10,12,7,4,0,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step364133 : Forces 13 101 14 [1,8,10,0,7,4,12,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364134 : Forces 13 101 14 [1,8,10,13,7,4,12,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364135 : Forces 13 101 14 [1,8,10,0,7,4,12,13,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364136 : Forces 13 101 14 [1,8,10,0,7,4,12,0,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280729 : Forces 13 101 13 [1,8,10,0,7,4,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364135⟩, True.intro⟩, step364136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280730 : Forces 13 101 13 [1,8,10,0,7,4,0,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step280731 : Forces 13 101 13 [1,8,10,0,7,4,0,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step192485 : Forces 13 101 12 [1,8,10,0,7,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280728⟩, True.intro⟩, True.intro⟩, step280729⟩, step280730⟩, True.intro⟩, step280731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120792 : Forces 13 101 11 [1,8,10,0,7,4,0,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192485
  decide +kernel

theorem step280732 : Forces 13 101 13 [1,8,0,10,7,4,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step280733 : Forces 13 101 13 [1,8,12,10,7,4,0,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step364137 : Forces 13 101 14 [1,8,0,10,7,4,12,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364138 : Forces 13 101 14 [1,8,13,10,7,4,12,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step411702 : Forces 13 101 15 [1,8,0,10,7,4,12,13,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411703 : Forces 13 101 15 [1,8,14,10,7,4,12,13,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step411704 : Forces 13 101 15 [1,8,0,10,7,4,12,13,6,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364139 : Forces 13 101 14 [1,8,0,10,7,4,12,13,6,0,2,3] [] Required := by
  refine splitGap ?_ step411702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364140 : Forces 13 101 14 [1,8,0,10,7,4,12,0,6,13,2,3] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step280734 : Forces 13 101 13 [1,8,0,10,7,4,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364139⟩, True.intro⟩, step364140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364141 : Forces 13 101 14 [1,8,0,10,7,4,0,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step364142 : Forces 13 101 14 [1,8,13,10,7,4,0,12,6,0,2,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step364143 : Forces 13 101 14 [1,8,0,10,7,4,13,12,6,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step364144 : Forces 13 101 14 [1,8,0,10,7,4,0,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280735 : Forces 13 101 13 [1,8,0,10,7,4,0,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step364141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364143⟩, True.intro⟩, True.intro⟩, step364144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280736 : Forces 13 101 13 [1,8,0,10,7,4,0,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192486 : Forces 13 101 12 [1,8,0,10,7,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280734⟩, step280735⟩, True.intro⟩, step280736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120793 : Forces 13 101 11 [1,8,0,10,7,4,0,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192486
  decide +kernel

theorem step280737 : Forces 13 101 13 [1,8,0,0,7,4,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step280738 : Forces 13 101 13 [1,8,12,0,7,4,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step364145 : Forces 13 101 14 [1,8,0,12,7,4,10,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364146 : Forces 13 101 14 [1,8,13,12,7,4,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step364147 : Forces 13 101 14 [1,8,0,12,7,4,10,13,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step364148 : Forces 13 101 14 [1,8,0,12,7,4,10,0,6,13,2,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step280739 : Forces 13 101 13 [1,8,0,12,7,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364147⟩, True.intro⟩, step364148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364149 : Forces 13 101 14 [1,8,0,0,7,4,10,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step364150 : Forces 13 101 14 [1,8,13,0,7,4,10,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step364151 : Forces 13 101 14 [1,8,0,13,7,4,10,12,6,0,2,3] [] Required := by
  refine priced 9997 [(714,p 0x19314918a40c51c5a8c3c618830c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step364152 : Forces 13 101 14 [1,8,0,0,7,4,10,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280740 : Forces 13 101 13 [1,8,0,0,7,4,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step364149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364150⟩, step364151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280741 : Forces 13 101 13 [1,8,0,0,7,4,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step192487 : Forces 13 101 12 [1,8,0,0,7,4,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280738⟩, step280739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280740⟩, True.intro⟩, step280741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120794 : Forces 13 101 11 [1,8,0,0,7,4,10,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192487
  decide +kernel

theorem step280742 : Forces 13 101 13 [1,8,0,0,7,4,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step364153 : Forces 13 101 14 [1,8,12,0,7,4,0,10,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step364154 : Forces 13 101 14 [1,8,12,13,7,4,0,10,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step411705 : Forces 13 101 15 [1,8,12,0,7,4,13,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411706 : Forces 13 101 15 [1,8,12,14,7,4,13,10,6,0,2,3] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step411707 : Forces 13 101 15 [1,8,12,0,7,4,13,10,6,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step364155 : Forces 13 101 14 [1,8,12,0,7,4,13,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step411705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364156 : Forces 13 101 14 [1,8,12,0,7,4,0,10,6,13,2,3] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step280743 : Forces 13 101 13 [1,8,12,0,7,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step364153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364154⟩, True.intro⟩, True.intro⟩, step364155⟩, True.intro⟩, True.intro⟩, step364156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364157 : Forces 13 101 14 [1,8,0,12,7,4,0,10,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step364158 : Forces 13 101 14 [1,8,13,12,7,4,0,10,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step364159 : Forces 13 101 14 [1,8,0,12,7,4,13,10,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step364160 : Forces 13 101 14 [1,8,0,12,7,4,0,10,6,13,2,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step280744 : Forces 13 101 13 [1,8,0,12,7,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step364157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364159⟩, True.intro⟩, True.intro⟩, step364160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280745 : Forces 13 101 13 [1,8,0,0,7,4,12,10,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step280746 : Forces 13 101 13 [1,8,0,0,7,4,0,10,6,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x111ce60e728d24318818c2),(1,p 0x111ce60e728d1c318818c2),(1,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step192488 : Forces 13 101 12 [1,8,0,0,7,4,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280743⟩, step280744⟩, True.intro⟩, True.intro⟩, step280745⟩, True.intro⟩, True.intro⟩, step280746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120795 : Forces 13 101 11 [1,8,0,0,7,4,0,10,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192488
  decide +kernel

theorem step120796 : Forces 13 101 11 [1,8,0,0,7,4,0,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step65792 : Forces 13 101 10 [1,8,0,0,7,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120792⟩, step120793⟩, True.intro⟩, True.intro⟩, step120794⟩, step120795⟩, True.intro⟩, step120796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31078 : Forces 13 101 9 [1,8,0,0,7,4,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65792
  decide +kernel

theorem step65793 : Forces 13 101 10 [1,0,8,0,7,4,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step280747 : Forces 13 101 13 [1,9,8,0,7,4,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step280748 : Forces 13 101 13 [1,9,8,12,7,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step364161 : Forces 13 101 14 [1,9,8,0,7,4,12,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364162 : Forces 13 101 14 [1,9,8,13,7,4,12,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step411708 : Forces 13 101 15 [1,9,8,0,7,4,12,13,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411709 : Forces 13 101 15 [1,9,8,14,7,4,12,13,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step411710 : Forces 13 101 15 [1,9,8,0,7,4,12,13,6,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364163 : Forces 13 101 14 [1,9,8,0,7,4,12,13,6,0,2,3] [] Required := by
  refine splitGap ?_ step411708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364164 : Forces 13 101 14 [1,9,8,0,7,4,12,0,6,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step280749 : Forces 13 101 13 [1,9,8,0,7,4,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364163⟩, True.intro⟩, step364164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280750 : Forces 13 101 13 [1,9,8,0,7,4,0,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280751 : Forces 13 101 13 [1,9,8,0,7,4,0,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192489 : Forces 13 101 12 [1,9,8,0,7,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280748⟩, True.intro⟩, True.intro⟩, step280749⟩, step280750⟩, True.intro⟩, step280751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120797 : Forces 13 101 11 [1,9,8,0,7,4,0,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192489
  decide +kernel

theorem step65794 : Forces 13 101 10 [1,9,8,0,7,4,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120797
  decide +kernel

theorem step65795 : Forces 13 101 10 [1,0,8,9,7,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step120798 : Forces 13 101 11 [1,0,8,0,7,4,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120799 : Forces 13 101 11 [1,10,8,0,7,4,9,0,6,0,2,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step120800 : Forces 13 101 11 [1,0,8,10,7,4,9,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120801 : Forces 13 101 11 [1,0,8,0,7,4,9,10,6,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120802 : Forces 13 101 11 [1,0,8,0,7,4,9,0,6,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0xa92838d14830e1882),(1177,p 0xa92838b14830e1882),(588,p 0x890838b14830e1882)] ?_
  decide +kernel

theorem step65796 : Forces 13 101 10 [1,0,8,0,7,4,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120799⟩, True.intro⟩, step120800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120801⟩, True.intro⟩, step120802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65797 : Forces 13 101 10 [1,0,8,0,7,4,0,9,6,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step65798 : Forces 13 101 10 [1,0,8,0,7,4,0,0,6,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step31079 : Forces 13 101 9 [1,0,8,0,7,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65794⟩, True.intro⟩, step65795⟩, True.intro⟩, True.intro⟩, step65796⟩, step65797⟩, True.intro⟩, step65798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65799 : Forces 13 101 10 [1,0,0,8,7,4,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step280752 : Forces 13 101 13 [1,9,0,8,7,4,0,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step280753 : Forces 13 101 13 [1,9,12,8,7,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step364165 : Forces 13 101 14 [1,9,0,8,7,4,12,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364166 : Forces 13 101 14 [1,9,13,8,7,4,12,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step364167 : Forces 13 101 14 [1,9,0,8,7,4,12,13,6,0,2,3] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step364168 : Forces 13 101 14 [1,9,0,8,7,4,12,0,6,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step280754 : Forces 13 101 13 [1,9,0,8,7,4,12,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364167⟩, True.intro⟩, step364168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280755 : Forces 13 101 13 [1,9,0,8,7,4,0,12,6,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c834518828c2),(1,p 0xc98a48c520992730839439c834518828c2),(1,p 0x325a923c739818c6)] ?_
  decide +kernel

theorem step280756 : Forces 13 101 13 [1,9,0,8,7,4,0,0,6,12,2,3] [] Required := by
  refine priced 10004 [(667,p 0x32992730839439c834618830c2),(2000,p 0x113c739818c6)] ?_
  decide +kernel

theorem step192490 : Forces 13 101 12 [1,9,0,8,7,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280754⟩, step280755⟩, True.intro⟩, step280756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120803 : Forces 13 101 11 [1,9,0,8,7,4,0,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192490
  decide +kernel

theorem step65800 : Forces 13 101 10 [1,9,0,8,7,4,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120803
  decide +kernel

theorem step65801 : Forces 13 101 10 [1,0,9,8,7,4,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step65802 : Forces 13 101 10 [1,0,0,8,7,4,9,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65803 : Forces 13 101 10 [1,0,0,8,7,4,0,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step65804 : Forces 13 101 10 [1,0,0,8,7,4,0,0,6,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step31080 : Forces 13 101 9 [1,0,0,8,7,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65800⟩, step65801⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65802⟩, step65803⟩, True.intro⟩, step65804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65805 : Forces 13 101 10 [1,0,0,0,7,4,8,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step364169 : Forces 13 101 14 [1,9,0,0,7,4,8,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step411711 : Forces 13 101 15 [1,9,13,0,7,4,8,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step435623 : Forces 13 101 16 [1,9,13,14,7,4,8,0,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step435624 : Forces 13 101 16 [1,9,13,14,7,4,8,15,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step435625 : Forces 13 101 16 [1,9,13,14,7,4,8,0,6,15,2,3] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step411712 : Forces 13 101 15 [1,9,13,14,7,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step435623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435624⟩, True.intro⟩, step435625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411713 : Forces 13 101 15 [1,9,13,0,7,4,8,14,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step411714 : Forces 13 101 15 [1,9,13,0,7,4,8,0,6,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364170 : Forces 13 101 14 [1,9,13,0,7,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411713⟩, True.intro⟩, step411714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411715 : Forces 13 101 15 [1,9,0,13,7,4,8,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step411716 : Forces 13 101 15 [1,9,14,13,7,4,8,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step411717 : Forces 13 101 15 [1,9,0,13,7,4,8,14,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step411718 : Forces 13 101 15 [1,9,0,13,7,4,8,0,6,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364171 : Forces 13 101 14 [1,9,0,13,7,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411717⟩, True.intro⟩, step411718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364172 : Forces 13 101 14 [1,9,0,0,7,4,8,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step364173 : Forces 13 101 14 [1,9,0,0,7,4,8,0,6,13,2,3] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step280757 : Forces 13 101 13 [1,9,0,0,7,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364170⟩, step364171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364172⟩, True.intro⟩, step364173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192491 : Forces 13 101 12 [1,9,0,0,7,4,8,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step280757
  decide +kernel

theorem step120804 : Forces 13 101 11 [1,9,0,0,7,4,8,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step192491
  decide +kernel

theorem step65806 : Forces 13 101 10 [1,9,0,0,7,4,8,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120804
  decide +kernel

theorem step120805 : Forces 13 101 11 [1,0,9,0,7,4,8,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120806 : Forces 13 101 11 [1,10,9,0,7,4,8,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step120807 : Forces 13 101 11 [1,0,9,10,7,4,8,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step120808 : Forces 13 101 11 [1,0,9,0,7,4,8,10,6,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120809 : Forces 13 101 11 [1,0,9,0,7,4,8,0,6,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65807 : Forces 13 101 10 [1,0,9,0,7,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120806⟩, True.intro⟩, step120807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120808⟩, True.intro⟩, step120809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65808 : Forces 13 101 10 [1,0,0,9,7,4,8,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65809 : Forces 13 101 10 [1,0,0,0,7,4,8,9,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step65810 : Forces 13 101 10 [1,0,0,0,7,4,8,0,6,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step31081 : Forces 13 101 9 [1,0,0,0,7,4,8,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65806⟩, step65807⟩, step65808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65809⟩, True.intro⟩, step65810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31082 : Forces 13 101 9 [1,0,0,0,7,4,0,8,6,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc24e51e6962882),(278,p 0x32629231482649cc24e51e6922082),(555,p 0x32629231482649cc20e51a6922082),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step31083 : Forces 13 101 9 [1,0,0,0,7,4,0,0,6,8,2,3] [] Required := by
  refine priced 10000 [(476,p 0xca649cc20e51e6922082),(238,p 0x9a239cc1ce51a48e1882),(1429,p 0x4d11ce61638e1882),(238,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step14148 : Forces 13 101 8 [1,0,0,0,7,4,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step31077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31078⟩, step31079⟩, step31080⟩, True.intro⟩, True.intro⟩, step31081⟩, step31082⟩, True.intro⟩, step31083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31084 : Forces 13 101 9 [1,0,0,0,0,4,7,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step120810 : Forces 13 101 11 [1,8,0,0,0,4,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step280758 : Forces 13 101 13 [1,8,10,0,0,4,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step364174 : Forces 13 101 14 [1,8,10,12,0,4,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step411719 : Forces 13 101 15 [1,8,10,12,13,4,7,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411720 : Forces 13 101 15 [1,8,10,12,13,4,7,14,6,0,2,3] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step411721 : Forces 13 101 15 [1,8,10,12,13,4,7,0,6,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364175 : Forces 13 101 14 [1,8,10,12,13,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411720⟩, True.intro⟩, step411721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364176 : Forces 13 101 14 [1,8,10,12,0,4,7,13,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364177 : Forces 13 101 14 [1,8,10,12,0,4,7,0,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280759 : Forces 13 101 13 [1,8,10,12,0,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364175⟩, True.intro⟩, True.intro⟩, step364176⟩, True.intro⟩, step364177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364178 : Forces 13 101 14 [1,8,10,0,12,4,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364179 : Forces 13 101 14 [1,8,10,13,12,4,7,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364180 : Forces 13 101 14 [1,8,10,0,12,4,7,13,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step364181 : Forces 13 101 14 [1,8,10,0,12,4,7,0,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step280760 : Forces 13 101 13 [1,8,10,0,12,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364180⟩, True.intro⟩, step364181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280761 : Forces 13 101 13 [1,8,10,0,0,4,7,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step280762 : Forces 13 101 13 [1,8,10,0,0,4,7,0,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step192492 : Forces 13 101 12 [1,8,10,0,0,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280759⟩, step280760⟩, True.intro⟩, True.intro⟩, step280761⟩, True.intro⟩, step280762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120811 : Forces 13 101 11 [1,8,10,0,0,4,7,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step192492
  decide +kernel

theorem step280763 : Forces 13 101 13 [1,8,0,10,0,4,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step364182 : Forces 13 101 14 [1,8,12,10,0,4,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step364183 : Forces 13 101 14 [1,8,12,10,13,4,7,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step364184 : Forces 13 101 14 [1,8,12,10,0,4,7,13,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step364185 : Forces 13 101 14 [1,8,12,10,0,4,7,0,6,13,2,3] [] Required := by
  refine collision 0 3 8 11 21 ?_
  decide +kernel

theorem step280764 : Forces 13 101 13 [1,8,12,10,0,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364183⟩, True.intro⟩, True.intro⟩, step364184⟩, True.intro⟩, step364185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364186 : Forces 13 101 14 [1,8,0,10,12,4,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364187 : Forces 13 101 14 [1,8,13,10,12,4,7,0,6,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step364188 : Forces 13 101 14 [1,8,0,10,12,4,7,13,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step364189 : Forces 13 101 14 [1,8,0,10,12,4,7,0,6,13,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c24418820c2),(1,p 0x4c941c420c24318818c2)] ?_
  decide +kernel

theorem step280765 : Forces 13 101 13 [1,8,0,10,12,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364188⟩, True.intro⟩, step364189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364190 : Forces 13 101 14 [1,8,0,10,0,4,7,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step364191 : Forces 13 101 14 [1,8,13,10,0,4,7,12,6,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step364192 : Forces 13 101 14 [1,8,0,10,13,4,7,12,6,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step364193 : Forces 13 101 14 [1,8,0,10,0,4,7,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280766 : Forces 13 101 13 [1,8,0,10,0,4,7,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step364190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364191⟩, True.intro⟩, step364192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280767 : Forces 13 101 13 [1,8,0,10,0,4,7,0,6,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x264a0e21061e314824418820c2),(1,p 0x264a0e21061e314824318818c2)] ?_
  decide +kernel

theorem step192493 : Forces 13 101 12 [1,8,0,10,0,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280764⟩, True.intro⟩, step280765⟩, True.intro⟩, True.intro⟩, step280766⟩, True.intro⟩, step280767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120812 : Forces 13 101 11 [1,8,0,10,0,4,7,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step192493
  decide +kernel

theorem step280768 : Forces 13 101 13 [1,8,0,0,10,4,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step280769 : Forces 13 101 13 [1,8,12,0,10,4,7,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step364194 : Forces 13 101 14 [1,8,0,12,10,4,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step364195 : Forces 13 101 14 [1,8,13,12,10,4,7,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step364196 : Forces 13 101 14 [1,8,0,12,10,4,7,13,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step364197 : Forces 13 101 14 [1,8,0,12,10,4,7,0,6,13,2,3] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step280770 : Forces 13 101 13 [1,8,0,12,10,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364196⟩, True.intro⟩, step364197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280771 : Forces 13 101 13 [1,8,0,0,10,4,7,12,6,0,2,3] [] Required := by
  refine priced 10004 [(556,p 0x64c5246290314718a3133c618830c2),(277,p 0xc98a48d24318818c2)] ?_
  decide +kernel

theorem step280772 : Forces 13 101 13 [1,8,0,0,10,4,7,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192494 : Forces 13 101 12 [1,8,0,0,10,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280769⟩, step280770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280771⟩, True.intro⟩, step280772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120813 : Forces 13 101 11 [1,8,0,0,10,4,7,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step192494
  decide +kernel

theorem step280773 : Forces 13 101 13 [1,8,0,0,0,4,7,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step280774 : Forces 13 101 13 [1,8,12,0,0,4,7,10,6,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step280775 : Forces 13 101 13 [1,8,0,12,0,4,7,10,6,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520628e31462641483c618830c2),(435,p 0x3262922d4822394824418820c2),(1739,p 0x18c6)] ?_
  decide +kernel

theorem step280776 : Forces 13 101 13 [1,8,0,0,12,4,7,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step280777 : Forces 13 101 13 [1,8,0,0,0,4,7,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192495 : Forces 13 101 12 [1,8,0,0,0,4,7,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step280773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280774⟩, step280775⟩, step280776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120814 : Forces 13 101 11 [1,8,0,0,0,4,7,10,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step192495
  decide +kernel

theorem step120815 : Forces 13 101 11 [1,8,0,0,0,4,7,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step65811 : Forces 13 101 10 [1,8,0,0,0,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120811⟩, step120812⟩, step120813⟩, True.intro⟩, True.intro⟩, step120814⟩, True.intro⟩, step120815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31085 : Forces 13 101 9 [1,8,0,0,0,4,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65811
  decide +kernel

theorem step65812 : Forces 13 101 10 [1,0,8,0,0,4,7,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step280778 : Forces 13 101 13 [1,9,8,0,0,4,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step280779 : Forces 13 101 13 [1,9,8,12,0,4,7,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step364198 : Forces 13 101 14 [1,9,8,0,12,4,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411722 : Forces 13 101 15 [1,9,8,13,12,4,7,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411723 : Forces 13 101 15 [1,9,8,13,12,4,7,14,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step411724 : Forces 13 101 15 [1,9,8,13,12,4,7,0,6,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step364199 : Forces 13 101 14 [1,9,8,13,12,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411723⟩, True.intro⟩, step411724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411725 : Forces 13 101 15 [1,9,8,0,12,4,7,13,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411726 : Forces 13 101 15 [1,9,8,14,12,4,7,13,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step411727 : Forces 13 101 15 [1,9,8,0,12,4,7,13,6,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step364200 : Forces 13 101 14 [1,9,8,0,12,4,7,13,6,0,2,3] [] Required := by
  refine splitGap ?_ step411725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364201 : Forces 13 101 14 [1,9,8,0,12,4,7,0,6,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step280780 : Forces 13 101 13 [1,9,8,0,12,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364200⟩, True.intro⟩, step364201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280781 : Forces 13 101 13 [1,9,8,0,0,4,7,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step280782 : Forces 13 101 13 [1,9,8,0,0,4,7,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192496 : Forces 13 101 12 [1,9,8,0,0,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step280778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280779⟩, step280780⟩, True.intro⟩, True.intro⟩, step280781⟩, True.intro⟩, step280782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120816 : Forces 13 101 11 [1,9,8,0,0,4,7,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step192496
  decide +kernel

theorem step65813 : Forces 13 101 10 [1,9,8,0,0,4,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120816
  decide +kernel

theorem step65814 : Forces 13 101 10 [1,0,8,9,0,4,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step120817 : Forces 13 101 11 [1,0,8,0,9,4,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step120818 : Forces 13 101 11 [1,10,8,0,9,4,7,0,6,0,2,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step120819 : Forces 13 101 11 [1,0,8,10,9,4,7,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120820 : Forces 13 101 11 [1,0,8,0,9,4,7,10,6,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120821 : Forces 13 101 11 [1,0,8,0,9,4,7,0,6,10,2,3] [] Required := by
  refine priced 10001 [(588,p 0xa92838d14830e1882),(1177,p 0xa92838b14830e1882),(588,p 0x890838b14830e1882)] ?_
  decide +kernel

theorem step65815 : Forces 13 101 10 [1,0,8,0,9,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120818⟩, True.intro⟩, step120819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120820⟩, True.intro⟩, step120821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65816 : Forces 13 101 10 [1,0,8,0,0,4,7,9,6,0,2,3] [] Required := by
  refine priced 9998 [(476,p 0x19314918a40c51c628c4d11c831a3082),(476,p 0x3262923cd1083122082),(1191,p 0xa1082)] ?_
  decide +kernel

theorem step65817 : Forces 13 101 10 [1,0,8,0,0,4,7,0,6,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31086 : Forces 13 101 9 [1,0,8,0,0,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65813⟩, True.intro⟩, step65814⟩, step65815⟩, True.intro⟩, True.intro⟩, step65816⟩, True.intro⟩, step65817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31087 : Forces 13 101 9 [1,0,0,8,0,4,7,0,6,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step65818 : Forces 13 101 10 [1,0,0,0,8,4,7,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step364202 : Forces 13 101 14 [1,9,0,0,8,4,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step411728 : Forces 13 101 15 [1,9,13,0,8,4,7,0,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411729 : Forces 13 101 15 [1,9,13,14,8,4,7,0,6,0,2,3] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step411730 : Forces 13 101 15 [1,9,13,0,8,4,7,14,6,0,2,3] [] Required := by
  refine priced 9994 [(545,p 0x64c5246290314718a30a51498e41872083102),(182,p 0x32629229481a2106)] ?_
  decide +kernel

theorem step411731 : Forces 13 101 15 [1,9,13,0,8,4,7,0,6,14,2,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step364203 : Forces 13 101 14 [1,9,13,0,8,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step411728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411730⟩, True.intro⟩, step411731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364204 : Forces 13 101 14 [1,9,0,13,8,4,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(834,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step364205 : Forces 13 101 14 [1,9,0,0,8,4,7,13,6,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step364206 : Forces 13 101 14 [1,9,0,0,8,4,7,0,6,13,2,3] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step280783 : Forces 13 101 13 [1,9,0,0,8,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step364202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364203⟩, step364204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364205⟩, True.intro⟩, step364206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192497 : Forces 13 101 12 [1,9,0,0,8,4,7,0,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step280783
  decide +kernel

theorem step120822 : Forces 13 101 11 [1,9,0,0,8,4,7,0,6,0,2,3] [] Required := by
  refine advance 5 7 ?_ step192497
  decide +kernel

theorem step65819 : Forces 13 101 10 [1,9,0,0,8,4,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120822
  decide +kernel

theorem step65820 : Forces 13 101 10 [1,0,9,0,8,4,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(625,p 0x193149264a0e250610828f1883122082),(208,p 0x193149264a0e250610828d14830e1882),(834,p 0xc98a493250710830d10830e1882),(1041,p 0xa1082)] ?_
  decide +kernel

theorem step65821 : Forces 13 101 10 [1,0,0,9,8,4,7,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65822 : Forces 13 101 10 [1,0,0,0,8,4,7,9,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step65823 : Forces 13 101 10 [1,0,0,0,8,4,7,0,6,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31088 : Forces 13 101 9 [1,0,0,0,8,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65819⟩, step65820⟩, step65821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65822⟩, True.intro⟩, step65823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31089 : Forces 13 101 9 [1,0,0,0,0,4,7,8,6,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31090 : Forces 13 101 9 [1,0,0,0,0,4,7,0,6,8,2,3] [] Required := by
  refine priced 10001 [(345,p 0xb92838941879e5922082),(689,p 0x992838841879a4922082),(345,p 0x992838841879a48e1882),(173,p 0x4c841c79a48e1882),(345,p 0x4c841c69638e1882),(172,p 0x4c841c69638a1082)] ?_
  decide +kernel

theorem step14149 : Forces 13 101 8 [1,0,0,0,0,4,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step31084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31085⟩, step31086⟩, step31087⟩, step31088⟩, True.intro⟩, True.intro⟩, step31089⟩, True.intro⟩, step31090⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
