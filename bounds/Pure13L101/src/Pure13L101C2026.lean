import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97074 : Forces 13 101 10 [3,1,0,0,8,0,0,0,6,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step97075 : Forces 13 101 10 [3,1,9,0,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32629255344731468a41852082902),(1,p 0x14a5113c63182108),(2,p 0xa52889e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step162690 : Forces 13 101 11 [3,1,0,9,8,0,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step162691 : Forces 13 101 11 [3,1,10,9,8,0,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step248993 : Forces 13 101 12 [3,1,0,9,8,10,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step248994 : Forces 13 101 12 [3,1,11,9,8,10,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step346112 : Forces 13 101 13 [3,1,0,9,8,10,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346113 : Forces 13 101 13 [3,1,12,9,8,10,11,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step346114 : Forces 13 101 13 [3,1,0,9,8,10,11,12,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step346115 : Forces 13 101 13 [3,1,0,9,8,10,11,0,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step248995 : Forces 13 101 12 [3,1,0,9,8,10,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346114⟩, True.intro⟩, step346115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248996 : Forces 13 101 12 [3,1,0,9,8,10,0,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step248997 : Forces 13 101 12 [3,1,0,9,8,10,0,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162692 : Forces 13 101 11 [3,1,0,9,8,10,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step248993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step248995⟩, step248996⟩, True.intro⟩, step248997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step248998 : Forces 13 101 12 [3,1,0,9,8,0,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step248999 : Forces 13 101 12 [3,1,11,9,8,0,10,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step346116 : Forces 13 101 13 [3,1,0,9,8,11,10,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346117 : Forces 13 101 13 [3,1,12,9,8,11,10,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step346118 : Forces 13 101 13 [3,1,0,9,8,11,10,12,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step346119 : Forces 13 101 13 [3,1,0,9,8,11,10,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249000 : Forces 13 101 12 [3,1,0,9,8,11,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346118⟩, True.intro⟩, step346119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249001 : Forces 13 101 12 [3,1,0,9,8,0,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step249002 : Forces 13 101 12 [3,1,0,9,8,0,10,0,6,11,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step162693 : Forces 13 101 11 [3,1,0,9,8,0,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step248998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step248999⟩, True.intro⟩, True.intro⟩, step249000⟩, True.intro⟩, step249001⟩, True.intro⟩, step249002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249003 : Forces 13 101 12 [3,1,0,9,8,0,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step249004 : Forces 13 101 12 [3,1,11,9,8,0,0,10,6,0,5,2] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step346120 : Forces 13 101 13 [3,1,0,9,8,11,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346121 : Forces 13 101 13 [3,1,12,9,8,11,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346122 : Forces 13 101 13 [3,1,0,9,8,11,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step346123 : Forces 13 101 13 [3,1,0,9,8,11,0,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249005 : Forces 13 101 12 [3,1,0,9,8,11,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346122⟩, True.intro⟩, True.intro⟩, step346123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346124 : Forces 13 101 13 [3,1,0,9,8,0,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346125 : Forces 13 101 13 [3,1,12,9,8,0,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step402460 : Forces 13 101 14 [3,1,0,9,8,12,11,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402461 : Forces 13 101 14 [3,1,13,9,8,12,11,10,6,0,5,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step402462 : Forces 13 101 14 [3,1,0,9,8,12,11,10,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346126 : Forces 13 101 13 [3,1,0,9,8,12,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346127 : Forces 13 101 13 [3,1,0,9,8,0,11,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step249006 : Forces 13 101 12 [3,1,0,9,8,0,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346125⟩, True.intro⟩, True.intro⟩, step346126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249007 : Forces 13 101 12 [3,1,0,9,8,0,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162694 : Forces 13 101 11 [3,1,0,9,8,0,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249004⟩, True.intro⟩, True.intro⟩, step249005⟩, step249006⟩, True.intro⟩, True.intro⟩, step249007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162695 : Forces 13 101 11 [3,1,0,9,8,0,0,0,6,10,5,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step97076 : Forces 13 101 10 [3,1,0,9,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162691⟩, True.intro⟩, True.intro⟩, step162692⟩, step162693⟩, step162694⟩, True.intro⟩, step162695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162696 : Forces 13 101 11 [3,1,0,0,8,9,0,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step346128 : Forces 13 101 13 [3,1,10,0,8,9,0,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step346129 : Forces 13 101 13 [3,1,10,12,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step402463 : Forces 13 101 14 [3,1,10,0,8,9,12,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step402464 : Forces 13 101 14 [3,1,10,13,8,9,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step444165 : Forces 13 101 16 [3,1,10,0,8,9,12,13,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444166 : Forces 13 101 16 [3,1,10,15,8,9,12,13,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step444167 : Forces 13 101 16 [3,1,10,0,8,9,12,13,6,15,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step431411 : Forces 13 101 15 [3,1,10,0,8,9,12,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step444165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402465 : Forces 13 101 14 [3,1,10,0,8,9,12,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431411
  decide +kernel

theorem step402466 : Forces 13 101 14 [3,1,10,0,8,9,12,0,6,13,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step346130 : Forces 13 101 13 [3,1,10,0,8,9,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402465⟩, True.intro⟩, step402466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402467 : Forces 13 101 14 [3,1,10,0,8,9,0,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step402468 : Forces 13 101 14 [3,1,10,13,8,9,0,12,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904c839839ca),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step444168 : Forces 13 101 16 [3,1,10,0,8,9,13,12,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444169 : Forces 13 101 16 [3,1,10,15,8,9,13,12,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step444170 : Forces 13 101 16 [3,1,10,0,8,9,13,12,6,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step431412 : Forces 13 101 15 [3,1,10,0,8,9,13,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step444168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402469 : Forces 13 101 14 [3,1,10,0,8,9,13,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431412
  decide +kernel

theorem step402470 : Forces 13 101 14 [3,1,10,0,8,9,0,12,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step346131 : Forces 13 101 13 [3,1,10,0,8,9,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step402467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402468⟩, True.intro⟩, True.intro⟩, step402469⟩, True.intro⟩, True.intro⟩, step402470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346132 : Forces 13 101 13 [3,1,10,0,8,9,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step249008 : Forces 13 101 12 [3,1,10,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346129⟩, True.intro⟩, True.intro⟩, step346130⟩, step346131⟩, True.intro⟩, step346132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162697 : Forces 13 101 11 [3,1,10,0,8,9,0,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step249008
  decide +kernel

theorem step249009 : Forces 13 101 12 [3,1,0,10,8,9,0,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step249010 : Forces 13 101 12 [3,1,11,10,8,9,0,0,6,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step346133 : Forces 13 101 13 [3,1,0,10,8,9,11,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346134 : Forces 13 101 13 [3,1,12,10,8,9,11,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step346135 : Forces 13 101 13 [3,1,0,10,8,9,11,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step346136 : Forces 13 101 13 [3,1,0,10,8,9,11,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step249011 : Forces 13 101 12 [3,1,0,10,8,9,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346135⟩, True.intro⟩, step346136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249012 : Forces 13 101 12 [3,1,0,10,8,9,0,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step249013 : Forces 13 101 12 [3,1,0,10,8,9,0,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162698 : Forces 13 101 11 [3,1,0,10,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249011⟩, step249012⟩, True.intro⟩, step249013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249014 : Forces 13 101 12 [3,1,0,0,8,9,10,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step402471 : Forces 13 101 14 [3,1,11,0,8,9,10,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431413 : Forces 13 101 15 [3,1,11,13,8,9,10,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431414 : Forces 13 101 15 [3,1,11,13,8,9,10,14,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431415 : Forces 13 101 15 [3,1,11,13,8,9,10,0,6,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402472 : Forces 13 101 14 [3,1,11,13,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431414⟩, True.intro⟩, step431415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402473 : Forces 13 101 14 [3,1,11,0,8,9,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step402474 : Forces 13 101 14 [3,1,11,0,8,9,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step346137 : Forces 13 101 13 [3,1,11,0,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402473⟩, True.intro⟩, step402474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249015 : Forces 13 101 12 [3,1,11,0,8,9,10,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346137
  decide +kernel

theorem step249016 : Forces 13 101 12 [3,1,0,11,8,9,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step249017 : Forces 13 101 12 [3,1,0,0,8,9,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step249018 : Forces 13 101 12 [3,1,0,0,8,9,10,0,6,11,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step162699 : Forces 13 101 11 [3,1,0,0,8,9,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249015⟩, step249016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249017⟩, True.intro⟩, step249018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249019 : Forces 13 101 12 [3,1,0,0,8,9,0,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step402475 : Forces 13 101 14 [3,1,11,0,8,9,0,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step431416 : Forces 13 101 15 [3,1,11,13,8,9,0,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431417 : Forces 13 101 15 [3,1,11,13,8,9,14,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step431418 : Forces 13 101 15 [3,1,11,13,8,9,0,10,6,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402476 : Forces 13 101 14 [3,1,11,13,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step431416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431417⟩, True.intro⟩, True.intro⟩, step431418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431419 : Forces 13 101 15 [3,1,11,0,8,9,13,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431420 : Forces 13 101 15 [3,1,11,14,8,9,13,10,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step431421 : Forces 13 101 15 [3,1,11,0,8,9,13,10,6,14,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step402477 : Forces 13 101 14 [3,1,11,0,8,9,13,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step431419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402478 : Forces 13 101 14 [3,1,11,0,8,9,0,10,6,13,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x839c2908),(3334,p 0x739c2108)] ?_
  decide +kernel

theorem step346138 : Forces 13 101 13 [3,1,11,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402476⟩, True.intro⟩, True.intro⟩, step402477⟩, True.intro⟩, True.intro⟩, step402478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249020 : Forces 13 101 12 [3,1,11,0,8,9,0,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346138
  decide +kernel

theorem step346139 : Forces 13 101 13 [3,1,0,11,8,9,0,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346140 : Forces 13 101 13 [3,1,12,11,8,9,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346141 : Forces 13 101 13 [3,1,0,11,8,9,12,10,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step346142 : Forces 13 101 13 [3,1,0,11,8,9,0,10,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step249021 : Forces 13 101 12 [3,1,0,11,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346141⟩, True.intro⟩, True.intro⟩, step346142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346143 : Forces 13 101 13 [3,1,0,0,8,9,11,10,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step346144 : Forces 13 101 13 [3,1,12,0,8,9,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346145 : Forces 13 101 13 [3,1,0,12,8,9,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step346146 : Forces 13 101 13 [3,1,0,0,8,9,11,10,6,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step249022 : Forces 13 101 12 [3,1,0,0,8,9,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step346143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346144⟩, step346145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249023 : Forces 13 101 12 [3,1,0,0,8,9,0,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162700 : Forces 13 101 11 [3,1,0,0,8,9,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249020⟩, step249021⟩, True.intro⟩, True.intro⟩, step249022⟩, True.intro⟩, True.intro⟩, step249023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162701 : Forces 13 101 11 [3,1,0,0,8,9,0,0,6,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step97077 : Forces 13 101 10 [3,1,0,0,8,9,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162697⟩, step162698⟩, True.intro⟩, True.intro⟩, step162699⟩, step162700⟩, True.intro⟩, step162701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162702 : Forces 13 101 11 [3,1,0,0,8,0,9,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step346147 : Forces 13 101 13 [3,1,10,0,8,0,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step346148 : Forces 13 101 13 [3,1,10,12,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step402479 : Forces 13 101 14 [3,1,10,0,8,12,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step402480 : Forces 13 101 14 [3,1,10,13,8,12,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step444171 : Forces 13 101 16 [3,1,10,0,8,12,9,13,6,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444172 : Forces 13 101 16 [3,1,10,15,8,12,9,13,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step444173 : Forces 13 101 16 [3,1,10,0,8,12,9,13,6,15,5,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step431422 : Forces 13 101 15 [3,1,10,0,8,12,9,13,6,0,5,2] [] Required := by
  refine splitGap ?_ step444171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402481 : Forces 13 101 14 [3,1,10,0,8,12,9,13,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step431422
  decide +kernel

theorem step402482 : Forces 13 101 14 [3,1,10,0,8,12,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step346149 : Forces 13 101 13 [3,1,10,0,8,12,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402481⟩, True.intro⟩, step402482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402483 : Forces 13 101 14 [3,1,10,0,8,0,9,12,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402484 : Forces 13 101 14 [3,1,10,13,8,0,9,12,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step402485 : Forces 13 101 14 [3,1,10,0,8,13,9,12,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step402486 : Forces 13 101 14 [3,1,10,0,8,0,9,12,6,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step346150 : Forces 13 101 13 [3,1,10,0,8,0,9,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step402483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402484⟩, True.intro⟩, step402485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346151 : Forces 13 101 13 [3,1,10,0,8,0,9,0,6,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step249024 : Forces 13 101 12 [3,1,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346148⟩, True.intro⟩, step346149⟩, True.intro⟩, step346150⟩, True.intro⟩, step346151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162703 : Forces 13 101 11 [3,1,10,0,8,0,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step249024
  decide +kernel

theorem step249025 : Forces 13 101 12 [3,1,0,10,8,0,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step249026 : Forces 13 101 12 [3,1,11,10,8,0,9,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step346152 : Forces 13 101 13 [3,1,0,10,8,11,9,0,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346153 : Forces 13 101 13 [3,1,12,10,8,11,9,0,6,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step346154 : Forces 13 101 13 [3,1,0,10,8,11,9,12,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step346155 : Forces 13 101 13 [3,1,0,10,8,11,9,0,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249027 : Forces 13 101 12 [3,1,0,10,8,11,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step346152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346154⟩, True.intro⟩, step346155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346156 : Forces 13 101 13 [3,1,0,10,8,0,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346157 : Forces 13 101 13 [3,1,12,10,8,0,9,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step346158 : Forces 13 101 13 [3,1,0,10,8,12,9,11,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step346159 : Forces 13 101 13 [3,1,0,10,8,0,9,11,6,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step249028 : Forces 13 101 12 [3,1,0,10,8,0,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346157⟩, True.intro⟩, True.intro⟩, step346158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249029 : Forces 13 101 12 [3,1,0,10,8,0,9,0,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162704 : Forces 13 101 11 [3,1,0,10,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249026⟩, True.intro⟩, True.intro⟩, step249027⟩, True.intro⟩, step249028⟩, True.intro⟩, step249029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249030 : Forces 13 101 12 [3,1,0,0,8,10,9,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step402487 : Forces 13 101 14 [3,1,11,0,8,10,9,0,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431423 : Forces 13 101 15 [3,1,11,13,8,10,9,0,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431424 : Forces 13 101 15 [3,1,11,13,8,10,9,14,6,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step431425 : Forces 13 101 15 [3,1,11,13,8,10,9,0,6,14,5,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step402488 : Forces 13 101 14 [3,1,11,13,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step431423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431424⟩, True.intro⟩, step431425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402489 : Forces 13 101 14 [3,1,11,0,8,10,9,13,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step402490 : Forces 13 101 14 [3,1,11,0,8,10,9,0,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step346160 : Forces 13 101 13 [3,1,11,0,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step402487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402489⟩, True.intro⟩, step402490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249031 : Forces 13 101 12 [3,1,11,0,8,10,9,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346160
  decide +kernel

theorem step249032 : Forces 13 101 12 [3,1,0,11,8,10,9,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step346161 : Forces 13 101 13 [3,1,0,0,8,10,9,11,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431426 : Forces 13 101 15 [3,1,12,0,8,10,9,11,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431427 : Forces 13 101 15 [3,1,12,14,8,10,9,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step431428 : Forces 13 101 15 [3,1,12,0,8,10,9,11,6,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step402491 : Forces 13 101 14 [3,1,12,0,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step431426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346162 : Forces 13 101 13 [3,1,12,0,8,10,9,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402491
  decide +kernel

theorem step346163 : Forces 13 101 13 [3,1,0,12,8,10,9,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step346164 : Forces 13 101 13 [3,1,0,0,8,10,9,11,6,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step249033 : Forces 13 101 12 [3,1,0,0,8,10,9,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step346161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346162⟩, step346163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249034 : Forces 13 101 12 [3,1,0,0,8,10,9,0,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162705 : Forces 13 101 11 [3,1,0,0,8,10,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step249030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249031⟩, step249032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249033⟩, True.intro⟩, step249034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249035 : Forces 13 101 12 [3,1,0,0,8,0,9,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step402492 : Forces 13 101 14 [3,1,11,0,8,0,9,10,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402493 : Forces 13 101 14 [3,1,11,13,8,0,9,10,6,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step431429 : Forces 13 101 15 [3,1,11,0,8,13,9,10,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431430 : Forces 13 101 15 [3,1,11,14,8,13,9,10,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step431431 : Forces 13 101 15 [3,1,11,0,8,13,9,10,6,14,5,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step402494 : Forces 13 101 14 [3,1,11,0,8,13,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step431429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402495 : Forces 13 101 14 [3,1,11,0,8,0,9,10,6,13,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step346165 : Forces 13 101 13 [3,1,11,0,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step402492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402493⟩, True.intro⟩, step402494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249036 : Forces 13 101 12 [3,1,11,0,8,0,9,10,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step346165
  decide +kernel

theorem step249037 : Forces 13 101 12 [3,1,0,11,8,0,9,10,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step249038 : Forces 13 101 12 [3,1,0,0,8,11,9,10,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step249039 : Forces 13 101 12 [3,1,0,0,8,0,9,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step162706 : Forces 13 101 11 [3,1,0,0,8,0,9,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step249035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249036⟩, step249037⟩, True.intro⟩, step249038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162707 : Forces 13 101 11 [3,1,0,0,8,0,9,0,6,10,5,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97078 : Forces 13 101 10 [3,1,0,0,8,0,9,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step162702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162703⟩, step162704⟩, True.intro⟩, step162705⟩, True.intro⟩, step162706⟩, True.intro⟩, step162707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162708 : Forces 13 101 11 [3,1,0,0,8,0,0,9,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step162709 : Forces 13 101 11 [3,1,10,0,8,0,0,9,6,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step249040 : Forces 13 101 12 [3,1,0,10,8,0,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step249041 : Forces 13 101 12 [3,1,11,10,8,0,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346166 : Forces 13 101 13 [3,1,0,10,8,11,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346167 : Forces 13 101 13 [3,1,12,10,8,11,0,9,6,0,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c52452904c839839ca),(1428,p 0x39ce)] ?_
  decide +kernel

theorem step402496 : Forces 13 101 14 [3,1,0,10,8,11,12,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step402497 : Forces 13 101 14 [3,1,13,10,8,11,12,9,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step402498 : Forces 13 101 14 [3,1,0,10,8,11,12,9,6,13,5,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step346168 : Forces 13 101 13 [3,1,0,10,8,11,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step402496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346169 : Forces 13 101 13 [3,1,0,10,8,11,0,9,6,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step249042 : Forces 13 101 12 [3,1,0,10,8,11,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346168⟩, True.intro⟩, True.intro⟩, step346169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346170 : Forces 13 101 13 [3,1,0,10,8,0,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step346171 : Forces 13 101 13 [3,1,12,10,8,0,11,9,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step346172 : Forces 13 101 13 [3,1,0,10,8,12,11,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step346173 : Forces 13 101 13 [3,1,0,10,8,0,11,9,6,12,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step249043 : Forces 13 101 12 [3,1,0,10,8,0,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346171⟩, True.intro⟩, True.intro⟩, step346172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249044 : Forces 13 101 12 [3,1,0,10,8,0,0,9,6,11,5,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step162710 : Forces 13 101 11 [3,1,0,10,8,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249041⟩, True.intro⟩, True.intro⟩, step249042⟩, step249043⟩, True.intro⟩, True.intro⟩, step249044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249045 : Forces 13 101 12 [3,1,0,0,8,10,0,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249046 : Forces 13 101 12 [3,1,11,0,8,10,0,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step346174 : Forces 13 101 13 [3,1,0,11,8,10,0,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step431432 : Forces 13 101 15 [3,1,12,11,8,10,0,9,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step431433 : Forces 13 101 15 [3,1,12,11,8,10,14,9,6,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step431434 : Forces 13 101 15 [3,1,12,11,8,10,0,9,6,14,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step402499 : Forces 13 101 14 [3,1,12,11,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step431432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431433⟩, True.intro⟩, True.intro⟩, step431434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346175 : Forces 13 101 13 [3,1,12,11,8,10,0,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402499
  decide +kernel

theorem step402500 : Forces 13 101 14 [3,1,0,11,8,10,12,9,6,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step449111 : Forces 13 101 17 [3,1,13,11,8,10,12,9,6,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449112 : Forces 13 101 17 [3,1,13,11,8,10,12,9,6,16,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step444174 : Forces 13 101 16 [3,1,13,11,8,10,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step449111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431435 : Forces 13 101 15 [3,1,13,11,8,10,12,9,6,0,5,2] [] Required := by
  refine advance 7 9 ?_ step444174
  decide +kernel

theorem step402501 : Forces 13 101 14 [3,1,13,11,8,10,12,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step431435
  decide +kernel

theorem step402502 : Forces 13 101 14 [3,1,0,11,8,10,12,9,6,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step346176 : Forces 13 101 13 [3,1,0,11,8,10,12,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step402500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346177 : Forces 13 101 13 [3,1,0,11,8,10,0,9,6,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step249047 : Forces 13 101 12 [3,1,0,11,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346176⟩, True.intro⟩, True.intro⟩, step346177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346178 : Forces 13 101 13 [3,1,0,0,8,10,11,9,6,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step431436 : Forces 13 101 15 [3,1,12,0,8,10,11,9,6,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431437 : Forces 13 101 15 [3,1,12,14,8,10,11,9,6,0,5,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step431438 : Forces 13 101 15 [3,1,12,0,8,10,11,9,6,14,5,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step402503 : Forces 13 101 14 [3,1,12,0,8,10,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step431436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346179 : Forces 13 101 13 [3,1,12,0,8,10,11,9,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step402503
  decide +kernel

theorem step346180 : Forces 13 101 13 [3,1,0,12,8,10,11,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step346181 : Forces 13 101 13 [3,1,0,0,8,10,11,9,6,12,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step249048 : Forces 13 101 12 [3,1,0,0,8,10,11,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step346178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346179⟩, step346180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249049 : Forces 13 101 12 [3,1,0,0,8,10,0,9,6,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step162711 : Forces 13 101 11 [3,1,0,0,8,10,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249046⟩, step249047⟩, True.intro⟩, True.intro⟩, step249048⟩, True.intro⟩, True.intro⟩, step249049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249050 : Forces 13 101 12 [3,1,0,0,8,0,10,9,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step249051 : Forces 13 101 12 [3,1,11,0,8,0,10,9,6,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step249052 : Forces 13 101 12 [3,1,0,11,8,0,10,9,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step249053 : Forces 13 101 12 [3,1,0,0,8,11,10,9,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step249054 : Forces 13 101 12 [3,1,0,0,8,0,10,9,6,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162712 : Forces 13 101 11 [3,1,0,0,8,0,10,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step249050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249051⟩, step249052⟩, True.intro⟩, step249053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162713 : Forces 13 101 11 [3,1,0,0,8,0,0,9,6,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step97079 : Forces 13 101 10 [3,1,0,0,8,0,0,9,6,0,5,2] [] Required := by
  refine splitGap ?_ step162708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162709⟩, step162710⟩, True.intro⟩, step162711⟩, step162712⟩, True.intro⟩, True.intro⟩, step162713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97080 : Forces 13 101 10 [3,1,0,0,8,0,0,0,6,9,5,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step47234 : Forces 13 101 9 [3,1,0,0,8,0,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step97074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97075⟩, step97076⟩, True.intro⟩, step97077⟩, step97078⟩, step97079⟩, True.intro⟩, step97080⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
