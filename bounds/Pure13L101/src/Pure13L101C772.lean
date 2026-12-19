import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31618 : Forces 13 101 9 [1,0,0,0,7,6,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step122559 : Forces 13 101 11 [1,8,0,0,7,6,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step196029 : Forces 13 101 12 [1,8,10,0,7,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step196030 : Forces 13 101 12 [1,8,10,11,7,6,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step285132 : Forces 13 101 13 [1,8,10,0,7,6,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285133 : Forces 13 101 13 [1,8,10,12,7,6,11,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step412890 : Forces 13 101 15 [1,8,10,0,7,6,11,12,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412891 : Forces 13 101 15 [1,8,10,14,7,6,11,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step412892 : Forces 13 101 15 [1,8,10,0,7,6,11,12,4,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step366523 : Forces 13 101 14 [1,8,10,0,7,6,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step412890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285134 : Forces 13 101 13 [1,8,10,0,7,6,11,12,4,0,2,3] [] Required := by
  refine advance 4 6 ?_ step366523
  decide +kernel

theorem step285135 : Forces 13 101 13 [1,8,10,0,7,6,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196031 : Forces 13 101 12 [1,8,10,0,7,6,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285134⟩, True.intro⟩, step285135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285136 : Forces 13 101 13 [1,8,10,0,7,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step285137 : Forces 13 101 13 [1,8,10,12,7,6,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step285138 : Forces 13 101 13 [1,8,10,0,7,6,12,11,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step285139 : Forces 13 101 13 [1,8,10,0,7,6,0,11,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step196032 : Forces 13 101 12 [1,8,10,0,7,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285137⟩, True.intro⟩, True.intro⟩, step285138⟩, True.intro⟩, True.intro⟩, step285139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196033 : Forces 13 101 12 [1,8,10,0,7,6,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122560 : Forces 13 101 11 [1,8,10,0,7,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196030⟩, True.intro⟩, True.intro⟩, step196031⟩, step196032⟩, True.intro⟩, step196033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196034 : Forces 13 101 12 [1,8,0,10,7,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step196035 : Forces 13 101 12 [1,8,11,10,7,6,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932992730839439c8),(435,p 0x1931492e992730839439c8),(434,p 0xc98a49344839839ca)] ?_
  decide +kernel

theorem step196036 : Forces 13 101 12 [1,8,0,10,7,6,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step285140 : Forces 13 101 13 [1,8,0,10,7,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285141 : Forces 13 101 13 [1,8,12,10,7,6,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step285142 : Forces 13 101 13 [1,8,0,10,7,6,12,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step285143 : Forces 13 101 13 [1,8,0,10,7,6,0,11,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step196037 : Forces 13 101 12 [1,8,0,10,7,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285142⟩, True.intro⟩, True.intro⟩, step285143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196038 : Forces 13 101 12 [1,8,0,10,7,6,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122561 : Forces 13 101 11 [1,8,0,10,7,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196036⟩, step196037⟩, True.intro⟩, step196038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196039 : Forces 13 101 12 [1,8,0,0,7,6,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step285144 : Forces 13 101 13 [1,8,11,0,7,6,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285145 : Forces 13 101 13 [1,8,11,12,7,6,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step285146 : Forces 13 101 13 [1,8,11,0,7,6,10,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285147 : Forces 13 101 13 [1,8,11,0,7,6,10,0,4,12,2,3] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step196040 : Forces 13 101 12 [1,8,11,0,7,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285146⟩, True.intro⟩, step285147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285148 : Forces 13 101 13 [1,8,0,11,7,6,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285149 : Forces 13 101 13 [1,8,12,11,7,6,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step285150 : Forces 13 101 13 [1,8,0,11,7,6,10,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step285151 : Forces 13 101 13 [1,8,0,11,7,6,10,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step196041 : Forces 13 101 12 [1,8,0,11,7,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285150⟩, True.intro⟩, step285151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285152 : Forces 13 101 13 [1,8,0,0,7,6,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step285153 : Forces 13 101 13 [1,8,12,0,7,6,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step285154 : Forces 13 101 13 [1,8,0,12,7,6,10,11,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step285155 : Forces 13 101 13 [1,8,0,0,7,6,10,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step196042 : Forces 13 101 12 [1,8,0,0,7,6,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285153⟩, step285154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196043 : Forces 13 101 12 [1,8,0,0,7,6,10,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step122562 : Forces 13 101 11 [1,8,0,0,7,6,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196040⟩, step196041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196042⟩, True.intro⟩, step196043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196044 : Forces 13 101 12 [1,8,0,0,7,6,0,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step285156 : Forces 13 101 13 [1,8,11,0,7,6,0,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step285157 : Forces 13 101 13 [1,8,11,12,7,6,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step436127 : Forces 13 101 16 [1,8,11,0,7,6,12,10,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436128 : Forces 13 101 16 [1,8,11,15,7,6,12,10,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step436129 : Forces 13 101 16 [1,8,11,0,7,6,12,10,4,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step412893 : Forces 13 101 15 [1,8,11,0,7,6,12,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step436127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366524 : Forces 13 101 14 [1,8,11,0,7,6,12,10,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412893
  decide +kernel

theorem step285158 : Forces 13 101 13 [1,8,11,0,7,6,12,10,4,0,2,3] [] Required := by
  refine advance 4 6 ?_ step366524
  decide +kernel

theorem step285159 : Forces 13 101 13 [1,8,11,0,7,6,0,10,4,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step196045 : Forces 13 101 12 [1,8,11,0,7,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285157⟩, True.intro⟩, True.intro⟩, step285158⟩, True.intro⟩, True.intro⟩, step285159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196046 : Forces 13 101 12 [1,8,0,11,7,6,0,10,4,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step285160 : Forces 13 101 13 [1,8,0,0,7,6,11,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step285161 : Forces 13 101 13 [1,8,12,0,7,6,11,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step285162 : Forces 13 101 13 [1,8,0,12,7,6,11,10,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step285163 : Forces 13 101 13 [1,8,0,0,7,6,11,10,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196047 : Forces 13 101 12 [1,8,0,0,7,6,11,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285161⟩, step285162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196048 : Forces 13 101 12 [1,8,0,0,7,6,0,10,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122563 : Forces 13 101 11 [1,8,0,0,7,6,0,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step196044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196045⟩, step196046⟩, True.intro⟩, True.intro⟩, step196047⟩, True.intro⟩, True.intro⟩, step196048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122564 : Forces 13 101 11 [1,8,0,0,7,6,0,0,4,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step66941 : Forces 13 101 10 [1,8,0,0,7,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122560⟩, step122561⟩, True.intro⟩, True.intro⟩, step122562⟩, step122563⟩, True.intro⟩, step122564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31619 : Forces 13 101 9 [1,8,0,0,7,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66941
  decide +kernel

theorem step66942 : Forces 13 101 10 [1,0,8,0,7,6,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step196049 : Forces 13 101 12 [1,9,8,0,7,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step196050 : Forces 13 101 12 [1,9,8,11,7,6,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step196051 : Forces 13 101 12 [1,9,8,0,7,6,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step285164 : Forces 13 101 13 [1,9,8,0,7,6,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step285165 : Forces 13 101 13 [1,9,8,12,7,6,0,11,4,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step285166 : Forces 13 101 13 [1,9,8,0,7,6,12,11,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step285167 : Forces 13 101 13 [1,9,8,0,7,6,0,11,4,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step196052 : Forces 13 101 12 [1,9,8,0,7,6,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285165⟩, True.intro⟩, True.intro⟩, step285166⟩, True.intro⟩, True.intro⟩, step285167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196053 : Forces 13 101 12 [1,9,8,0,7,6,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122565 : Forces 13 101 11 [1,9,8,0,7,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196050⟩, True.intro⟩, True.intro⟩, step196051⟩, step196052⟩, True.intro⟩, step196053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66943 : Forces 13 101 10 [1,9,8,0,7,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122565
  decide +kernel

theorem step66944 : Forces 13 101 10 [1,0,8,9,7,6,0,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step122566 : Forces 13 101 11 [1,0,8,0,7,6,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285168 : Forces 13 101 13 [1,10,8,0,7,6,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285169 : Forces 13 101 13 [1,10,8,12,7,6,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step412894 : Forces 13 101 15 [1,10,8,0,7,6,9,12,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412895 : Forces 13 101 15 [1,10,8,14,7,6,9,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step412896 : Forces 13 101 15 [1,10,8,0,7,6,9,12,4,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step366525 : Forces 13 101 14 [1,10,8,0,7,6,9,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step412894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285170 : Forces 13 101 13 [1,10,8,0,7,6,9,12,4,0,2,3] [] Required := by
  refine advance 4 6 ?_ step366525
  decide +kernel

theorem step285171 : Forces 13 101 13 [1,10,8,0,7,6,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step196054 : Forces 13 101 12 [1,10,8,0,7,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285170⟩, True.intro⟩, step285171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122567 : Forces 13 101 11 [1,10,8,0,7,6,9,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step196054
  decide +kernel

theorem step122568 : Forces 13 101 11 [1,0,8,10,7,6,9,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122569 : Forces 13 101 11 [1,0,8,0,7,6,9,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122570 : Forces 13 101 11 [1,0,8,0,7,6,9,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66945 : Forces 13 101 10 [1,0,8,0,7,6,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122567⟩, True.intro⟩, step122568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122569⟩, True.intro⟩, step122570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66946 : Forces 13 101 10 [1,0,8,0,7,6,0,9,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step66947 : Forces 13 101 10 [1,0,8,0,7,6,0,0,4,9,2,3] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step31620 : Forces 13 101 9 [1,0,8,0,7,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66943⟩, True.intro⟩, step66944⟩, True.intro⟩, True.intro⟩, step66945⟩, step66946⟩, True.intro⟩, step66947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66948 : Forces 13 101 10 [1,0,0,8,7,6,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step196055 : Forces 13 101 12 [1,9,0,8,7,6,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step196056 : Forces 13 101 12 [1,9,11,8,7,6,0,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step285172 : Forces 13 101 13 [1,9,0,8,7,6,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285173 : Forces 13 101 13 [1,9,12,8,7,6,11,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step285174 : Forces 13 101 13 [1,9,0,8,7,6,11,12,4,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step285175 : Forces 13 101 13 [1,9,0,8,7,6,11,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step196057 : Forces 13 101 12 [1,9,0,8,7,6,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285174⟩, True.intro⟩, step285175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196058 : Forces 13 101 12 [1,9,0,8,7,6,0,11,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step196059 : Forces 13 101 12 [1,9,0,8,7,6,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122571 : Forces 13 101 11 [1,9,0,8,7,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196057⟩, step196058⟩, True.intro⟩, step196059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66949 : Forces 13 101 10 [1,9,0,8,7,6,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122571
  decide +kernel

theorem step66950 : Forces 13 101 10 [1,0,9,8,7,6,0,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step66951 : Forces 13 101 10 [1,0,0,8,7,6,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step66952 : Forces 13 101 10 [1,0,0,8,7,6,0,9,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step66953 : Forces 13 101 10 [1,0,0,8,7,6,0,0,4,9,2,3] [] Required := by
  refine collision 3 5 8 11 15 ?_
  decide +kernel

theorem step31621 : Forces 13 101 9 [1,0,0,8,7,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66949⟩, step66950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66951⟩, step66952⟩, True.intro⟩, step66953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66954 : Forces 13 101 10 [1,0,0,0,7,6,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step196060 : Forces 13 101 12 [1,9,0,0,7,6,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step196061 : Forces 13 101 12 [1,9,11,0,7,6,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step285176 : Forces 13 101 13 [1,9,0,11,7,6,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285177 : Forces 13 101 13 [1,9,12,11,7,6,8,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step285178 : Forces 13 101 13 [1,9,0,11,7,6,8,12,4,0,2,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step285179 : Forces 13 101 13 [1,9,0,11,7,6,8,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step196062 : Forces 13 101 12 [1,9,0,11,7,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285178⟩, True.intro⟩, step285179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196063 : Forces 13 101 12 [1,9,0,0,7,6,8,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2)] ?_
  decide +kernel

theorem step196064 : Forces 13 101 12 [1,9,0,0,7,6,8,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step122572 : Forces 13 101 11 [1,9,0,0,7,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196061⟩, step196062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196063⟩, True.intro⟩, step196064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66955 : Forces 13 101 10 [1,9,0,0,7,6,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122572
  decide +kernel

theorem step122573 : Forces 13 101 11 [1,0,9,0,7,6,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285180 : Forces 13 101 13 [1,10,9,0,7,6,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285181 : Forces 13 101 13 [1,10,9,12,7,6,8,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step285182 : Forces 13 101 13 [1,10,9,0,7,6,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step285183 : Forces 13 101 13 [1,10,9,0,7,6,8,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step196065 : Forces 13 101 12 [1,10,9,0,7,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285182⟩, True.intro⟩, step285183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122574 : Forces 13 101 11 [1,10,9,0,7,6,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step196065
  decide +kernel

theorem step122575 : Forces 13 101 11 [1,0,9,10,7,6,8,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122576 : Forces 13 101 11 [1,0,9,0,7,6,8,10,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step122577 : Forces 13 101 11 [1,0,9,0,7,6,8,0,4,10,2,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step66956 : Forces 13 101 10 [1,0,9,0,7,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122574⟩, True.intro⟩, step122575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122576⟩, True.intro⟩, step122577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66957 : Forces 13 101 10 [1,0,0,9,7,6,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(147,p 0x19314932620e2d0612828941079a3082),(735,p 0x64c52499283894185922082),(589,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step66958 : Forces 13 101 10 [1,0,0,0,7,6,8,9,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step66959 : Forces 13 101 10 [1,0,0,0,7,6,8,0,4,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step31622 : Forces 13 101 9 [1,0,0,0,7,6,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66955⟩, step66956⟩, step66957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66958⟩, True.intro⟩, step66959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31623 : Forces 13 101 9 [1,0,0,0,7,6,0,8,4,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc24e51e6962882),(278,p 0x32629231482649cc24e51e6922082),(555,p 0x32629231482649cc20e51a6922082),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step31624 : Forces 13 101 9 [1,0,0,0,7,6,0,0,4,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step14287 : Forces 13 101 8 [1,0,0,0,7,6,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31619⟩, step31620⟩, step31621⟩, True.intro⟩, True.intro⟩, step31622⟩, step31623⟩, True.intro⟩, step31624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31625 : Forces 13 101 9 [1,0,0,0,0,6,7,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step122578 : Forces 13 101 11 [1,8,0,0,0,6,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step196066 : Forces 13 101 12 [1,8,10,0,0,6,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step285184 : Forces 13 101 13 [1,8,10,11,0,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285185 : Forces 13 101 13 [1,8,10,11,12,6,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step285186 : Forces 13 101 13 [1,8,10,11,0,6,7,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step285187 : Forces 13 101 13 [1,8,10,11,0,6,7,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step196067 : Forces 13 101 12 [1,8,10,11,0,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285185⟩, True.intro⟩, True.intro⟩, step285186⟩, True.intro⟩, step285187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285188 : Forces 13 101 13 [1,8,10,0,11,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step412897 : Forces 13 101 15 [1,8,10,12,11,6,7,0,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step412898 : Forces 13 101 15 [1,8,10,12,11,6,7,14,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step412899 : Forces 13 101 15 [1,8,10,12,11,6,7,0,4,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step366526 : Forces 13 101 14 [1,8,10,12,11,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step412897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412898⟩, True.intro⟩, step412899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285189 : Forces 13 101 13 [1,8,10,12,11,6,7,0,4,0,2,3] [] Required := by
  refine advance 5 7 ?_ step366526
  decide +kernel

theorem step285190 : Forces 13 101 13 [1,8,10,0,11,6,7,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step285191 : Forces 13 101 13 [1,8,10,0,11,6,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196068 : Forces 13 101 12 [1,8,10,0,11,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285190⟩, True.intro⟩, step285191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196069 : Forces 13 101 12 [1,8,10,0,0,6,7,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step196070 : Forces 13 101 12 [1,8,10,0,0,6,7,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122579 : Forces 13 101 11 [1,8,10,0,0,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196067⟩, step196068⟩, True.intro⟩, True.intro⟩, step196069⟩, True.intro⟩, step196070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196071 : Forces 13 101 12 [1,8,0,10,0,6,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step285192 : Forces 13 101 13 [1,8,11,10,0,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285193 : Forces 13 101 13 [1,8,11,10,12,6,7,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step285194 : Forces 13 101 13 [1,8,11,10,0,6,7,12,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step285195 : Forces 13 101 13 [1,8,11,10,0,6,7,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step196072 : Forces 13 101 12 [1,8,11,10,0,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285193⟩, True.intro⟩, True.intro⟩, step285194⟩, True.intro⟩, step285195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285196 : Forces 13 101 13 [1,8,0,10,11,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285197 : Forces 13 101 13 [1,8,12,10,11,6,7,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step285198 : Forces 13 101 13 [1,8,0,10,11,6,7,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step285199 : Forces 13 101 13 [1,8,0,10,11,6,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196073 : Forces 13 101 12 [1,8,0,10,11,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285198⟩, True.intro⟩, step285199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285200 : Forces 13 101 13 [1,8,0,10,0,6,7,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285201 : Forces 13 101 13 [1,8,12,10,0,6,7,11,4,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step285202 : Forces 13 101 13 [1,8,0,10,12,6,7,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step285203 : Forces 13 101 13 [1,8,0,10,0,6,7,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 11 18 ?_
  decide +kernel

theorem step196074 : Forces 13 101 12 [1,8,0,10,0,6,7,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285201⟩, True.intro⟩, step285202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196075 : Forces 13 101 12 [1,8,0,10,0,6,7,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122580 : Forces 13 101 11 [1,8,0,10,0,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196072⟩, True.intro⟩, step196073⟩, True.intro⟩, True.intro⟩, step196074⟩, True.intro⟩, step196075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196076 : Forces 13 101 12 [1,8,0,0,10,6,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step285204 : Forces 13 101 13 [1,8,11,0,10,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285205 : Forces 13 101 13 [1,8,11,12,10,6,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step285206 : Forces 13 101 13 [1,8,11,0,10,6,7,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step285207 : Forces 13 101 13 [1,8,11,0,10,6,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step196077 : Forces 13 101 12 [1,8,11,0,10,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285206⟩, True.intro⟩, step285207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285208 : Forces 13 101 13 [1,8,0,11,10,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285209 : Forces 13 101 13 [1,8,12,11,10,6,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step285210 : Forces 13 101 13 [1,8,0,11,10,6,7,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step285211 : Forces 13 101 13 [1,8,0,11,10,6,7,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step196078 : Forces 13 101 12 [1,8,0,11,10,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285210⟩, True.intro⟩, step285211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285212 : Forces 13 101 13 [1,8,0,0,10,6,7,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step412900 : Forces 13 101 15 [1,8,12,0,10,6,7,11,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412901 : Forces 13 101 15 [1,8,12,14,10,6,7,11,4,0,2,3] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step412902 : Forces 13 101 15 [1,8,12,0,10,6,7,11,4,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step366527 : Forces 13 101 14 [1,8,12,0,10,6,7,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step412900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285213 : Forces 13 101 13 [1,8,12,0,10,6,7,11,4,0,2,3] [] Required := by
  refine advance 5 7 ?_ step366527
  decide +kernel

theorem step285214 : Forces 13 101 13 [1,8,0,12,10,6,7,11,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step285215 : Forces 13 101 13 [1,8,0,0,10,6,7,11,4,12,2,3] [] Required := by
  refine collision 6 8 8 11 18 ?_
  decide +kernel

theorem step196079 : Forces 13 101 12 [1,8,0,0,10,6,7,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285213⟩, step285214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196080 : Forces 13 101 12 [1,8,0,0,10,6,7,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122581 : Forces 13 101 11 [1,8,0,0,10,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196077⟩, step196078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196079⟩, True.intro⟩, step196080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196081 : Forces 13 101 12 [1,8,0,0,0,6,7,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step285216 : Forces 13 101 13 [1,8,11,0,0,6,7,10,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step285217 : Forces 13 101 13 [1,8,11,12,0,6,7,10,4,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step285218 : Forces 13 101 13 [1,8,11,0,12,6,7,10,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149162106),(5000,p 0x2108)] ?_
  decide +kernel

theorem step285219 : Forces 13 101 13 [1,8,11,0,0,6,7,10,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196082 : Forces 13 101 12 [1,8,11,0,0,6,7,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step285216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285217⟩, step285218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196083 : Forces 13 101 12 [1,8,0,11,0,6,7,10,4,0,2,3] [] Required := by
  refine priced 9997 [(256,p 0xc98a48c520628e31462649483c618830c2),(1026,p 0x1931491e314824418820c2),(513,p 0x529418c6)] ?_
  decide +kernel

theorem step196084 : Forces 13 101 12 [1,8,0,0,11,6,7,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step196085 : Forces 13 101 12 [1,8,0,0,0,6,7,10,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122582 : Forces 13 101 11 [1,8,0,0,0,6,7,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step196081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196082⟩, step196083⟩, step196084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122583 : Forces 13 101 11 [1,8,0,0,0,6,7,0,4,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step66960 : Forces 13 101 10 [1,8,0,0,0,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122579⟩, step122580⟩, step122581⟩, True.intro⟩, True.intro⟩, step122582⟩, True.intro⟩, step122583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31626 : Forces 13 101 9 [1,8,0,0,0,6,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66960
  decide +kernel

theorem step66961 : Forces 13 101 10 [1,0,8,0,0,6,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step196086 : Forces 13 101 12 [1,9,8,0,0,6,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step196087 : Forces 13 101 12 [1,9,8,11,0,6,7,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step196088 : Forces 13 101 12 [1,9,8,0,11,6,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step196089 : Forces 13 101 12 [1,9,8,0,0,6,7,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step196090 : Forces 13 101 12 [1,9,8,0,0,6,7,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122584 : Forces 13 101 11 [1,9,8,0,0,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196087⟩, step196088⟩, True.intro⟩, True.intro⟩, step196089⟩, True.intro⟩, step196090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66962 : Forces 13 101 10 [1,9,8,0,0,6,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122584
  decide +kernel

theorem step66963 : Forces 13 101 10 [1,0,8,9,0,6,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step122585 : Forces 13 101 11 [1,0,8,0,9,6,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285220 : Forces 13 101 13 [1,10,8,0,9,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285221 : Forces 13 101 13 [1,10,8,12,9,6,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step285222 : Forces 13 101 13 [1,10,8,0,9,6,7,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step285223 : Forces 13 101 13 [1,10,8,0,9,6,7,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step196091 : Forces 13 101 12 [1,10,8,0,9,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285222⟩, True.intro⟩, step285223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122586 : Forces 13 101 11 [1,10,8,0,9,6,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step196091
  decide +kernel

theorem step122587 : Forces 13 101 11 [1,0,8,10,9,6,7,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122588 : Forces 13 101 11 [1,0,8,0,9,6,7,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122589 : Forces 13 101 11 [1,0,8,0,9,6,7,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66964 : Forces 13 101 10 [1,0,8,0,9,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122586⟩, True.intro⟩, step122587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122588⟩, True.intro⟩, step122589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66965 : Forces 13 101 10 [1,0,8,0,0,6,7,9,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step66966 : Forces 13 101 10 [1,0,8,0,0,6,7,0,4,9,2,3] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step31627 : Forces 13 101 9 [1,0,8,0,0,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66962⟩, True.intro⟩, step66963⟩, step66964⟩, True.intro⟩, True.intro⟩, step66965⟩, True.intro⟩, step66966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31628 : Forces 13 101 9 [1,0,0,8,0,6,7,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step66967 : Forces 13 101 10 [1,0,0,0,8,6,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step196092 : Forces 13 101 12 [1,9,0,0,8,6,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step196093 : Forces 13 101 12 [1,9,11,0,8,6,7,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step285224 : Forces 13 101 13 [1,9,0,11,8,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285225 : Forces 13 101 13 [1,9,12,11,8,6,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step285226 : Forces 13 101 13 [1,9,0,11,8,6,7,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step285227 : Forces 13 101 13 [1,9,0,11,8,6,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step196094 : Forces 13 101 12 [1,9,0,11,8,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285226⟩, True.intro⟩, step285227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196095 : Forces 13 101 12 [1,9,0,0,8,6,7,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2)] ?_
  decide +kernel

theorem step196096 : Forces 13 101 12 [1,9,0,0,8,6,7,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122590 : Forces 13 101 11 [1,9,0,0,8,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196093⟩, step196094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196095⟩, True.intro⟩, step196096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66968 : Forces 13 101 10 [1,9,0,0,8,6,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122590
  decide +kernel

theorem step122591 : Forces 13 101 11 [1,0,9,0,8,6,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285228 : Forces 13 101 13 [1,10,9,0,8,6,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285229 : Forces 13 101 13 [1,10,9,12,8,6,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step285230 : Forces 13 101 13 [1,10,9,0,8,6,7,12,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step285231 : Forces 13 101 13 [1,10,9,0,8,6,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step196097 : Forces 13 101 12 [1,10,9,0,8,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285230⟩, True.intro⟩, step285231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122592 : Forces 13 101 11 [1,10,9,0,8,6,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step196097
  decide +kernel

theorem step122593 : Forces 13 101 11 [1,0,9,10,8,6,7,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122594 : Forces 13 101 11 [1,0,9,0,8,6,7,10,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step122595 : Forces 13 101 11 [1,0,9,0,8,6,7,0,4,10,2,3] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step66969 : Forces 13 101 10 [1,0,9,0,8,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122592⟩, True.intro⟩, step122593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122594⟩, True.intro⟩, step122595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66970 : Forces 13 101 10 [1,0,0,9,8,6,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(147,p 0x19314932620e2d0612828941079a3082),(735,p 0x64c52499283894185922082),(589,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step66971 : Forces 13 101 10 [1,0,0,0,8,6,7,9,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step66972 : Forces 13 101 10 [1,0,0,0,8,6,7,0,4,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31629 : Forces 13 101 9 [1,0,0,0,8,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66968⟩, step66969⟩, step66970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66971⟩, True.intro⟩, step66972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31630 : Forces 13 101 9 [1,0,0,0,0,6,7,8,4,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31631 : Forces 13 101 9 [1,0,0,0,0,6,7,0,4,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step14288 : Forces 13 101 8 [1,0,0,0,0,6,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31626⟩, step31627⟩, step31628⟩, step31629⟩, True.intro⟩, True.intro⟩, step31630⟩, True.intro⟩, step31631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14289 : Forces 13 101 8 [1,0,0,0,0,6,0,7,4,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x64c52462904c939889a6962882),(833,p 0x64c52462904c939889a5922082),(1111,p 0x739c59238a1082),(278,p 0x59238a1082)] ?_
  decide +kernel

theorem step14290 : Forces 13 101 8 [1,0,0,0,0,6,0,0,4,7,2,3] [] Required := by
  refine priced 9999 [(161,p 0x195c939889e7922082),(323,p 0x174c839879e68e1882),(1935,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step14291 : Forces 13 101 8 [1,0,0,0,0,0,6,0,4,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a49925072689e5962882),(1,p 0xc98a49325072279a4922082),(1,p 0x18a51321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
