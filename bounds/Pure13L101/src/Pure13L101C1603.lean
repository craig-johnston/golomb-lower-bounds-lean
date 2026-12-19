import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42491 : Forces 13 101 9 [1,0,0,0,4,7,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step150098 : Forces 13 101 11 [1,8,0,0,4,7,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step322778 : Forces 13 101 13 [1,8,10,0,4,7,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step322779 : Forces 13 101 13 [1,8,10,12,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step322780 : Forces 13 101 13 [1,8,10,0,4,7,12,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step322781 : Forces 13 101 13 [1,8,10,0,4,7,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step322782 : Forces 13 101 13 [1,8,10,0,4,7,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step229055 : Forces 13 101 12 [1,8,10,0,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322779⟩, True.intro⟩, True.intro⟩, step322780⟩, step322781⟩, True.intro⟩, step322782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150099 : Forces 13 101 11 [1,8,10,0,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229055
  decide +kernel

theorem step322783 : Forces 13 101 13 [1,8,0,10,4,7,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step322784 : Forces 13 101 13 [1,8,12,10,4,7,0,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step390117 : Forces 13 101 14 [1,8,0,10,4,7,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390118 : Forces 13 101 14 [1,8,13,10,4,7,12,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step390119 : Forces 13 101 14 [1,8,0,10,4,7,12,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step390120 : Forces 13 101 14 [1,8,0,10,4,7,12,0,6,13,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step322785 : Forces 13 101 13 [1,8,0,10,4,7,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390119⟩, True.intro⟩, step390120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390121 : Forces 13 101 14 [1,8,0,10,4,7,0,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step390122 : Forces 13 101 14 [1,8,13,10,4,7,0,12,6,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step442129 : Forces 13 101 16 [1,8,0,10,4,7,13,12,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442130 : Forces 13 101 16 [1,8,15,10,4,7,13,12,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step442131 : Forces 13 101 16 [1,8,0,10,4,7,13,12,6,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step425985 : Forces 13 101 15 [1,8,0,10,4,7,13,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step442129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390123 : Forces 13 101 14 [1,8,0,10,4,7,13,12,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step425985
  decide +kernel

theorem step390124 : Forces 13 101 14 [1,8,0,10,4,7,0,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322786 : Forces 13 101 13 [1,8,0,10,4,7,0,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390123⟩, True.intro⟩, True.intro⟩, step390124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322787 : Forces 13 101 13 [1,8,0,10,4,7,0,0,6,12,3,2] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step229056 : Forces 13 101 12 [1,8,0,10,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322785⟩, step322786⟩, True.intro⟩, step322787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150100 : Forces 13 101 11 [1,8,0,10,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229056
  decide +kernel

theorem step322788 : Forces 13 101 13 [1,8,0,0,4,7,10,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step322789 : Forces 13 101 13 [1,8,12,0,4,7,10,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step390125 : Forces 13 101 14 [1,8,0,12,4,7,10,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390126 : Forces 13 101 14 [1,8,13,12,4,7,10,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step390127 : Forces 13 101 14 [1,8,0,12,4,7,10,13,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step390128 : Forces 13 101 14 [1,8,0,12,4,7,10,0,6,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step322790 : Forces 13 101 13 [1,8,0,12,4,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390127⟩, True.intro⟩, step390128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390129 : Forces 13 101 14 [1,8,0,0,4,7,10,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390130 : Forces 13 101 14 [1,8,13,0,4,7,10,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step390131 : Forces 13 101 14 [1,8,0,13,4,7,10,12,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step390132 : Forces 13 101 14 [1,8,0,0,4,7,10,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322791 : Forces 13 101 13 [1,8,0,0,4,7,10,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390130⟩, step390131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322792 : Forces 13 101 13 [1,8,0,0,4,7,10,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step229057 : Forces 13 101 12 [1,8,0,0,4,7,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322789⟩, step322790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322791⟩, True.intro⟩, step322792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150101 : Forces 13 101 11 [1,8,0,0,4,7,10,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229057
  decide +kernel

theorem step322793 : Forces 13 101 13 [1,8,0,0,4,7,0,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step390133 : Forces 13 101 14 [1,8,12,0,4,7,0,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step425986 : Forces 13 101 15 [1,8,12,13,4,7,0,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step425987 : Forces 13 101 15 [1,8,12,13,4,7,14,10,6,0,3,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step425988 : Forces 13 101 15 [1,8,12,13,4,7,0,10,6,14,3,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step390134 : Forces 13 101 14 [1,8,12,13,4,7,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step425986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425987⟩, True.intro⟩, True.intro⟩, step425988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390135 : Forces 13 101 14 [1,8,12,0,4,7,13,10,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step390136 : Forces 13 101 14 [1,8,12,0,4,7,0,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step322794 : Forces 13 101 13 [1,8,12,0,4,7,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step390133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390134⟩, True.intro⟩, True.intro⟩, step390135⟩, True.intro⟩, True.intro⟩, step390136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322795 : Forces 13 101 13 [1,8,0,12,4,7,0,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step390137 : Forces 13 101 14 [1,8,0,0,4,7,12,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390138 : Forces 13 101 14 [1,8,13,0,4,7,12,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425989 : Forces 13 101 15 [1,8,0,13,4,7,12,10,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425990 : Forces 13 101 15 [1,8,14,13,4,7,12,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 22 ?_
  decide +kernel

theorem step425991 : Forces 13 101 15 [1,8,0,13,4,7,12,10,6,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step390139 : Forces 13 101 14 [1,8,0,13,4,7,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step425989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390140 : Forces 13 101 14 [1,8,0,0,4,7,12,10,6,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step322796 : Forces 13 101 13 [1,8,0,0,4,7,12,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step390137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390138⟩, step390139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322797 : Forces 13 101 13 [1,8,0,0,4,7,0,10,6,12,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step229058 : Forces 13 101 12 [1,8,0,0,4,7,0,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322794⟩, step322795⟩, True.intro⟩, True.intro⟩, step322796⟩, True.intro⟩, True.intro⟩, step322797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150102 : Forces 13 101 11 [1,8,0,0,4,7,0,10,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229058
  decide +kernel

theorem step150103 : Forces 13 101 11 [1,8,0,0,4,7,0,0,6,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step87956 : Forces 13 101 10 [1,8,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150099⟩, step150100⟩, True.intro⟩, True.intro⟩, step150101⟩, step150102⟩, True.intro⟩, step150103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42492 : Forces 13 101 9 [1,8,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87956
  decide +kernel

theorem step87957 : Forces 13 101 10 [1,0,8,0,4,7,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step322798 : Forces 13 101 13 [1,9,8,0,4,7,0,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step322799 : Forces 13 101 13 [1,9,8,12,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step390141 : Forces 13 101 14 [1,9,8,0,4,7,12,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step390142 : Forces 13 101 14 [1,9,8,13,4,7,12,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step390143 : Forces 13 101 14 [1,9,8,0,4,7,12,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step390144 : Forces 13 101 14 [1,9,8,0,4,7,12,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step322800 : Forces 13 101 13 [1,9,8,0,4,7,12,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390143⟩, True.intro⟩, step390144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322801 : Forces 13 101 13 [1,9,8,0,4,7,0,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step322802 : Forces 13 101 13 [1,9,8,0,4,7,0,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229059 : Forces 13 101 12 [1,9,8,0,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322799⟩, True.intro⟩, True.intro⟩, step322800⟩, step322801⟩, True.intro⟩, step322802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150104 : Forces 13 101 11 [1,9,8,0,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229059
  decide +kernel

theorem step87958 : Forces 13 101 10 [1,9,8,0,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150104
  decide +kernel

theorem step87959 : Forces 13 101 10 [1,0,8,9,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step150105 : Forces 13 101 11 [1,0,8,0,4,7,9,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150106 : Forces 13 101 11 [1,10,8,0,4,7,9,0,6,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step150107 : Forces 13 101 11 [1,0,8,10,4,7,9,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150108 : Forces 13 101 11 [1,0,8,0,4,7,9,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step150109 : Forces 13 101 11 [1,0,8,0,4,7,9,0,6,10,3,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step87960 : Forces 13 101 10 [1,0,8,0,4,7,9,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150106⟩, True.intro⟩, step150107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150108⟩, True.intro⟩, step150109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150110 : Forces 13 101 11 [1,0,8,0,4,7,0,9,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step150111 : Forces 13 101 11 [1,10,8,0,4,7,0,9,6,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step150112 : Forces 13 101 11 [1,0,8,10,4,7,0,9,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step150113 : Forces 13 101 11 [1,0,8,0,4,7,10,9,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step150114 : Forces 13 101 11 [1,0,8,0,4,7,0,9,6,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87961 : Forces 13 101 10 [1,0,8,0,4,7,0,9,6,0,3,2] [] Required := by
  refine splitGap ?_ step150110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150111⟩, True.intro⟩, step150112⟩, True.intro⟩, True.intro⟩, step150113⟩, True.intro⟩, True.intro⟩, step150114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87962 : Forces 13 101 10 [1,0,8,0,4,7,0,0,6,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step42493 : Forces 13 101 9 [1,0,8,0,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87958⟩, True.intro⟩, step87959⟩, True.intro⟩, True.intro⟩, step87960⟩, step87961⟩, True.intro⟩, step87962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87963 : Forces 13 101 10 [1,0,0,8,4,7,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e61072873905962882),(1,p 0x1931492699073073944922082),(1,p 0x18a51344739838e1882)] ?_
  decide +kernel

theorem step390145 : Forces 13 101 14 [1,9,0,8,4,7,0,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step390146 : Forces 13 101 14 [1,9,13,8,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step425992 : Forces 13 101 15 [1,9,0,8,4,7,13,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425993 : Forces 13 101 15 [1,9,14,8,4,7,13,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 24 ?_
  decide +kernel

theorem step425994 : Forces 13 101 15 [1,9,0,8,4,7,13,14,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step425995 : Forces 13 101 15 [1,9,0,8,4,7,13,0,6,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step390147 : Forces 13 101 14 [1,9,0,8,4,7,13,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step425992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425994⟩, True.intro⟩, step425995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390148 : Forces 13 101 14 [1,9,0,8,4,7,0,13,6,0,3,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step390149 : Forces 13 101 14 [1,9,0,8,4,7,0,0,6,13,3,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step322803 : Forces 13 101 13 [1,9,0,8,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390147⟩, step390148⟩, True.intro⟩, step390149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229060 : Forces 13 101 12 [1,9,0,8,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step322803
  decide +kernel

theorem step150115 : Forces 13 101 11 [1,9,0,8,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229060
  decide +kernel

theorem step87964 : Forces 13 101 10 [1,9,0,8,4,7,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150115
  decide +kernel

theorem step87965 : Forces 13 101 10 [1,0,9,8,4,7,0,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step87966 : Forces 13 101 10 [1,0,0,8,4,7,9,0,6,0,3,2] [] Required := by
  refine priced 10005 [(365,p 0x19314932620e250612828941079a3082),(677,p 0x64c52499283884185922082),(260,p 0x3262924c841c48a1082),(886,p 0xa1082)] ?_
  decide +kernel

theorem step87967 : Forces 13 101 10 [1,0,0,8,4,7,0,9,6,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step87968 : Forces 13 101 10 [1,0,0,8,4,7,0,0,6,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42494 : Forces 13 101 9 [1,0,0,8,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87964⟩, step87965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87966⟩, step87967⟩, True.intro⟩, step87968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87969 : Forces 13 101 10 [1,0,0,0,4,7,8,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step322804 : Forces 13 101 13 [1,9,0,0,4,7,8,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step390150 : Forces 13 101 14 [1,9,12,0,4,7,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step425996 : Forces 13 101 15 [1,9,12,13,4,7,8,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step425997 : Forces 13 101 15 [1,9,12,13,4,7,8,14,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step425998 : Forces 13 101 15 [1,9,12,13,4,7,8,0,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step390151 : Forces 13 101 14 [1,9,12,13,4,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step425996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425997⟩, True.intro⟩, step425998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390152 : Forces 13 101 14 [1,9,12,0,4,7,8,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step390153 : Forces 13 101 14 [1,9,12,0,4,7,8,0,6,13,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step322805 : Forces 13 101 13 [1,9,12,0,4,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390152⟩, True.intro⟩, step390153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390154 : Forces 13 101 14 [1,9,0,12,4,7,8,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390155 : Forces 13 101 14 [1,9,13,12,4,7,8,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step390156 : Forces 13 101 14 [1,9,0,12,4,7,8,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step390157 : Forces 13 101 14 [1,9,0,12,4,7,8,0,6,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step322806 : Forces 13 101 13 [1,9,0,12,4,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390156⟩, True.intro⟩, step390157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390158 : Forces 13 101 14 [1,9,0,0,4,7,8,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step425999 : Forces 13 101 15 [1,9,13,0,4,7,8,12,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426000 : Forces 13 101 15 [1,9,13,14,4,7,8,12,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step426001 : Forces 13 101 15 [1,9,13,0,4,7,8,12,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step390159 : Forces 13 101 14 [1,9,13,0,4,7,8,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step425999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390160 : Forces 13 101 14 [1,9,0,13,4,7,8,12,6,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step390161 : Forces 13 101 14 [1,9,0,0,4,7,8,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322807 : Forces 13 101 13 [1,9,0,0,4,7,8,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step390158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390159⟩, step390160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322808 : Forces 13 101 13 [1,9,0,0,4,7,8,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step229061 : Forces 13 101 12 [1,9,0,0,4,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322805⟩, step322806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322807⟩, True.intro⟩, step322808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150116 : Forces 13 101 11 [1,9,0,0,4,7,8,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229061
  decide +kernel

theorem step87970 : Forces 13 101 10 [1,9,0,0,4,7,8,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150116
  decide +kernel

theorem step150117 : Forces 13 101 11 [1,0,9,0,4,7,8,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150118 : Forces 13 101 11 [1,10,9,0,4,7,8,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step150119 : Forces 13 101 11 [1,0,9,10,4,7,8,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step150120 : Forces 13 101 11 [1,0,9,0,4,7,8,10,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step150121 : Forces 13 101 11 [1,0,9,0,4,7,8,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87971 : Forces 13 101 10 [1,0,9,0,4,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150118⟩, True.intro⟩, step150119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150120⟩, True.intro⟩, step150121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87972 : Forces 13 101 10 [1,0,0,9,4,7,8,0,6,0,3,2] [] Required := by
  refine priced 10005 [(365,p 0x19314932620e250612828941079a3082),(677,p 0x64c52499283884185922082),(260,p 0x3262924c841c48a1082),(886,p 0xa1082)] ?_
  decide +kernel

theorem step87973 : Forces 13 101 10 [1,0,0,0,4,7,8,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87974 : Forces 13 101 10 [1,0,0,0,4,7,8,0,6,9,3,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step42495 : Forces 13 101 9 [1,0,0,0,4,7,8,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87970⟩, step87971⟩, step87972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87973⟩, True.intro⟩, step87974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87975 : Forces 13 101 10 [1,0,0,0,4,7,0,8,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step322809 : Forces 13 101 13 [1,9,0,0,4,7,0,8,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step390162 : Forces 13 101 14 [1,9,12,0,4,7,0,8,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390163 : Forces 13 101 14 [1,9,12,13,4,7,0,8,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step390164 : Forces 13 101 14 [1,9,12,0,4,7,13,8,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step390165 : Forces 13 101 14 [1,9,12,0,4,7,0,8,6,13,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step322810 : Forces 13 101 13 [1,9,12,0,4,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step390162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390163⟩, True.intro⟩, True.intro⟩, step390164⟩, True.intro⟩, True.intro⟩, step390165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322811 : Forces 13 101 13 [1,9,0,12,4,7,0,8,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step322812 : Forces 13 101 13 [1,9,0,0,4,7,12,8,6,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x326292314814a38f34518828c2),(172,p 0x19314918a40d2c418820c2)] ?_
  decide +kernel

theorem step322813 : Forces 13 101 13 [1,9,0,0,4,7,0,8,6,12,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step229062 : Forces 13 101 12 [1,9,0,0,4,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step322809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322810⟩, step322811⟩, True.intro⟩, True.intro⟩, step322812⟩, True.intro⟩, True.intro⟩, step322813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150122 : Forces 13 101 11 [1,9,0,0,4,7,0,8,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step229062
  decide +kernel

theorem step87976 : Forces 13 101 10 [1,9,0,0,4,7,0,8,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150122
  decide +kernel

theorem step87977 : Forces 13 101 10 [1,0,9,0,4,7,0,8,6,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step87978 : Forces 13 101 10 [1,0,0,9,4,7,0,8,6,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step87979 : Forces 13 101 10 [1,0,0,0,4,7,9,8,6,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step87980 : Forces 13 101 10 [1,0,0,0,4,7,0,8,6,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42496 : Forces 13 101 9 [1,0,0,0,4,7,0,8,6,0,3,2] [] Required := by
  refine splitGap ?_ step87975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87976⟩, step87977⟩, step87978⟩, True.intro⟩, True.intro⟩, step87979⟩, True.intro⟩, True.intro⟩, step87980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42497 : Forces 13 101 9 [1,0,0,0,4,7,0,0,6,8,3,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step19175 : Forces 13 101 8 [1,0,0,0,4,7,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42492⟩, step42493⟩, step42494⟩, True.intro⟩, True.intro⟩, step42495⟩, step42496⟩, True.intro⟩, step42497⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
