import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66757 : Forces 13 101 10 [1,7,6,0,0,0,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step66758 : Forces 13 101 10 [1,7,6,9,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xc98a4934cf3452902946),(3333,p 0x2279a294a)] ?_
  decide +kernel

theorem step122270 : Forces 13 101 11 [1,7,6,0,9,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step122271 : Forces 13 101 11 [1,7,6,10,9,0,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step195473 : Forces 13 101 12 [1,7,6,0,9,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195474 : Forces 13 101 12 [1,7,6,11,9,10,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step284408 : Forces 13 101 13 [1,7,6,0,9,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284409 : Forces 13 101 13 [1,7,6,12,9,10,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step436102 : Forces 13 101 16 [1,7,6,0,9,10,11,12,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436103 : Forces 13 101 16 [1,7,6,15,9,10,11,12,4,0,2,3] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step436104 : Forces 13 101 16 [1,7,6,0,9,10,11,12,4,15,2,3] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step412838 : Forces 13 101 15 [1,7,6,0,9,10,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step436102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366354 : Forces 13 101 14 [1,7,6,0,9,10,11,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412838
  decide +kernel

theorem step284410 : Forces 13 101 13 [1,7,6,0,9,10,11,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366354
  decide +kernel

theorem step284411 : Forces 13 101 13 [1,7,6,0,9,10,11,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195475 : Forces 13 101 12 [1,7,6,0,9,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284410⟩, True.intro⟩, step284411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284412 : Forces 13 101 13 [1,7,6,0,9,10,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284413 : Forces 13 101 13 [1,7,6,12,9,10,0,11,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992730839439c8),(741,p 0x64c52462904c939839ca),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step445818 : Forces 13 101 17 [1,7,6,0,9,10,12,11,4,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445819 : Forces 13 101 17 [1,7,6,16,9,10,12,11,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step445820 : Forces 13 101 17 [1,7,6,0,9,10,12,11,4,16,2,3] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step436105 : Forces 13 101 16 [1,7,6,0,9,10,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step445818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412839 : Forces 13 101 15 [1,7,6,0,9,10,12,11,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step436105
  decide +kernel

theorem step366355 : Forces 13 101 14 [1,7,6,0,9,10,12,11,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412839
  decide +kernel

theorem step284414 : Forces 13 101 13 [1,7,6,0,9,10,12,11,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366355
  decide +kernel

theorem step284415 : Forces 13 101 13 [1,7,6,0,9,10,0,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195476 : Forces 13 101 12 [1,7,6,0,9,10,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284413⟩, True.intro⟩, True.intro⟩, step284414⟩, True.intro⟩, True.intro⟩, step284415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195477 : Forces 13 101 12 [1,7,6,0,9,10,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step122272 : Forces 13 101 11 [1,7,6,0,9,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195474⟩, True.intro⟩, True.intro⟩, step195475⟩, step195476⟩, True.intro⟩, step195477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195478 : Forces 13 101 12 [1,7,6,0,9,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195479 : Forces 13 101 12 [1,7,6,11,9,0,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step284416 : Forces 13 101 13 [1,7,6,0,9,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284417 : Forces 13 101 13 [1,7,6,12,9,11,10,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step436106 : Forces 13 101 16 [1,7,6,0,9,11,10,12,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436107 : Forces 13 101 16 [1,7,6,15,9,11,10,12,4,0,2,3] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step436108 : Forces 13 101 16 [1,7,6,0,9,11,10,12,4,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step412840 : Forces 13 101 15 [1,7,6,0,9,11,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step436106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366356 : Forces 13 101 14 [1,7,6,0,9,11,10,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412840
  decide +kernel

theorem step284418 : Forces 13 101 13 [1,7,6,0,9,11,10,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366356
  decide +kernel

theorem step284419 : Forces 13 101 13 [1,7,6,0,9,11,10,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195480 : Forces 13 101 12 [1,7,6,0,9,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284418⟩, True.intro⟩, step284419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284420 : Forces 13 101 13 [1,7,6,0,9,0,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284421 : Forces 13 101 13 [1,7,6,12,9,0,10,11,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step284422 : Forces 13 101 13 [1,7,6,0,9,12,10,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284423 : Forces 13 101 13 [1,7,6,0,9,0,10,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195481 : Forces 13 101 12 [1,7,6,0,9,0,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284421⟩, True.intro⟩, step284422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195482 : Forces 13 101 12 [1,7,6,0,9,0,10,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step122273 : Forces 13 101 11 [1,7,6,0,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195479⟩, True.intro⟩, step195480⟩, True.intro⟩, step195481⟩, True.intro⟩, step195482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122274 : Forces 13 101 11 [1,7,6,0,9,0,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step122275 : Forces 13 101 11 [1,7,6,0,9,0,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step66759 : Forces 13 101 10 [1,7,6,0,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122271⟩, True.intro⟩, step122272⟩, step122273⟩, step122274⟩, True.intro⟩, step122275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122276 : Forces 13 101 11 [1,7,6,0,0,9,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step122277 : Forces 13 101 11 [1,7,6,10,0,9,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a639cc3452902946),(3333,p 0x44739c294a)] ?_
  decide +kernel

theorem step195483 : Forces 13 101 12 [1,7,6,0,10,9,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195484 : Forces 13 101 12 [1,7,6,11,10,9,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0xc98a4974c939839ca),(715,p 0xc98a4934c839839ca),(714,p 0x2239ce)] ?_
  decide +kernel

theorem step284424 : Forces 13 101 13 [1,7,6,0,10,9,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284425 : Forces 13 101 13 [1,7,6,12,10,9,11,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e),(3333,p 0x4210)] ?_
  decide +kernel

theorem step436109 : Forces 13 101 16 [1,7,6,0,10,9,11,12,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449601 : Forces 13 101 18 [1,7,6,15,10,9,11,12,4,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449602 : Forces 13 101 18 [1,7,6,15,10,9,11,12,4,17,2,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step445821 : Forces 13 101 17 [1,7,6,15,10,9,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step449601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436110 : Forces 13 101 16 [1,7,6,15,10,9,11,12,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step445821
  decide +kernel

theorem step436111 : Forces 13 101 16 [1,7,6,0,10,9,11,12,4,15,2,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step412841 : Forces 13 101 15 [1,7,6,0,10,9,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step436109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366357 : Forces 13 101 14 [1,7,6,0,10,9,11,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412841
  decide +kernel

theorem step284426 : Forces 13 101 13 [1,7,6,0,10,9,11,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366357
  decide +kernel

theorem step284427 : Forces 13 101 13 [1,7,6,0,10,9,11,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195485 : Forces 13 101 12 [1,7,6,0,10,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284426⟩, True.intro⟩, step284427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284428 : Forces 13 101 13 [1,7,6,0,10,9,0,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step284429 : Forces 13 101 13 [1,7,6,12,10,9,0,11,4,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520992730839439c8),(741,p 0x64c52462904c939839ca),(1482,p 0x39ce)] ?_
  decide +kernel

theorem step445822 : Forces 13 101 17 [1,7,6,0,10,9,12,11,4,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445823 : Forces 13 101 17 [1,7,6,16,10,9,12,11,4,0,2,3] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step445824 : Forces 13 101 17 [1,7,6,0,10,9,12,11,4,16,2,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step436112 : Forces 13 101 16 [1,7,6,0,10,9,12,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step445822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412842 : Forces 13 101 15 [1,7,6,0,10,9,12,11,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step436112
  decide +kernel

theorem step366358 : Forces 13 101 14 [1,7,6,0,10,9,12,11,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412842
  decide +kernel

theorem step284430 : Forces 13 101 13 [1,7,6,0,10,9,12,11,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366358
  decide +kernel

theorem step284431 : Forces 13 101 13 [1,7,6,0,10,9,0,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195486 : Forces 13 101 12 [1,7,6,0,10,9,0,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284429⟩, True.intro⟩, True.intro⟩, step284430⟩, True.intro⟩, True.intro⟩, step284431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195487 : Forces 13 101 12 [1,7,6,0,10,9,0,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step122278 : Forces 13 101 11 [1,7,6,0,10,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195484⟩, True.intro⟩, True.intro⟩, step195485⟩, step195486⟩, True.intro⟩, step195487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195488 : Forces 13 101 12 [1,7,6,0,0,9,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step284432 : Forces 13 101 13 [1,7,6,11,0,9,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step284433 : Forces 13 101 13 [1,7,6,11,12,9,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e),(3333,p 0x4210)] ?_
  decide +kernel

theorem step436113 : Forces 13 101 16 [1,7,6,11,0,9,10,12,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step436114 : Forces 13 101 16 [1,7,6,11,15,9,10,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step436115 : Forces 13 101 16 [1,7,6,11,0,9,10,12,4,15,2,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step412843 : Forces 13 101 15 [1,7,6,11,0,9,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step436113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366359 : Forces 13 101 14 [1,7,6,11,0,9,10,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412843
  decide +kernel

theorem step284434 : Forces 13 101 13 [1,7,6,11,0,9,10,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366359
  decide +kernel

theorem step284435 : Forces 13 101 13 [1,7,6,11,0,9,10,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195489 : Forces 13 101 12 [1,7,6,11,0,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284433⟩, True.intro⟩, True.intro⟩, step284434⟩, True.intro⟩, step284435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284436 : Forces 13 101 13 [1,7,6,0,11,9,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step436116 : Forces 13 101 16 [1,7,6,12,11,9,10,0,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436117 : Forces 13 101 16 [1,7,6,12,11,9,10,15,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step436118 : Forces 13 101 16 [1,7,6,12,11,9,10,0,4,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step412844 : Forces 13 101 15 [1,7,6,12,11,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step436116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436117⟩, True.intro⟩, step436118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366360 : Forces 13 101 14 [1,7,6,12,11,9,10,0,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412844
  decide +kernel

theorem step284437 : Forces 13 101 13 [1,7,6,12,11,9,10,0,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366360
  decide +kernel

theorem step436119 : Forces 13 101 16 [1,7,6,0,11,9,10,12,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436120 : Forces 13 101 16 [1,7,6,15,11,9,10,12,4,0,2,3] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step436121 : Forces 13 101 16 [1,7,6,0,11,9,10,12,4,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step412845 : Forces 13 101 15 [1,7,6,0,11,9,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step436119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366361 : Forces 13 101 14 [1,7,6,0,11,9,10,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412845
  decide +kernel

theorem step284438 : Forces 13 101 13 [1,7,6,0,11,9,10,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366361
  decide +kernel

theorem step284439 : Forces 13 101 13 [1,7,6,0,11,9,10,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195490 : Forces 13 101 12 [1,7,6,0,11,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284438⟩, True.intro⟩, step284439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284440 : Forces 13 101 13 [1,7,6,0,0,9,10,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step284441 : Forces 13 101 13 [1,7,6,12,0,9,10,11,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step284442 : Forces 13 101 13 [1,7,6,0,12,9,10,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284443 : Forces 13 101 13 [1,7,6,0,0,9,10,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195491 : Forces 13 101 12 [1,7,6,0,0,9,10,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284441⟩, step284442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195492 : Forces 13 101 12 [1,7,6,0,0,9,10,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step122279 : Forces 13 101 11 [1,7,6,0,0,9,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195489⟩, step195490⟩, True.intro⟩, True.intro⟩, step195491⟩, True.intro⟩, step195492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122280 : Forces 13 101 11 [1,7,6,0,0,9,0,10,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step122281 : Forces 13 101 11 [1,7,6,0,0,9,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step66760 : Forces 13 101 10 [1,7,6,0,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122277⟩, step122278⟩, True.intro⟩, step122279⟩, step122280⟩, True.intro⟩, step122281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122282 : Forces 13 101 11 [1,7,6,0,0,0,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step122283 : Forces 13 101 11 [1,7,6,10,0,0,9,0,4,0,2,3] [] Required := by
  refine priced 10003 [(556,p 0x193149264a0e4cf18a40a51852882942),(1111,p 0x64c524992838f3452902946),(1111,p 0x25081a294a)] ?_
  decide +kernel

theorem step195493 : Forces 13 101 12 [1,7,6,0,10,0,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195494 : Forces 13 101 12 [1,7,6,11,10,0,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step284444 : Forces 13 101 13 [1,7,6,0,10,11,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284445 : Forces 13 101 13 [1,7,6,12,10,11,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e),(3333,p 0x4210)] ?_
  decide +kernel

theorem step284446 : Forces 13 101 13 [1,7,6,0,10,11,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284447 : Forces 13 101 13 [1,7,6,0,10,11,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195495 : Forces 13 101 12 [1,7,6,0,10,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284446⟩, True.intro⟩, step284447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284448 : Forces 13 101 13 [1,7,6,0,10,0,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step284449 : Forces 13 101 13 [1,7,6,12,10,0,9,11,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e318a),(5000,p 0x318c)] ?_
  decide +kernel

theorem step445825 : Forces 13 101 17 [1,7,6,0,10,12,9,11,4,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445826 : Forces 13 101 17 [1,7,6,16,10,12,9,11,4,0,2,3] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step445827 : Forces 13 101 17 [1,7,6,0,10,12,9,11,4,16,2,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step436122 : Forces 13 101 16 [1,7,6,0,10,12,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step445825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412846 : Forces 13 101 15 [1,7,6,0,10,12,9,11,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step436122
  decide +kernel

theorem step366362 : Forces 13 101 14 [1,7,6,0,10,12,9,11,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412846
  decide +kernel

theorem step284450 : Forces 13 101 13 [1,7,6,0,10,12,9,11,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366362
  decide +kernel

theorem step284451 : Forces 13 101 13 [1,7,6,0,10,0,9,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195496 : Forces 13 101 12 [1,7,6,0,10,0,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284449⟩, True.intro⟩, step284450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195497 : Forces 13 101 12 [1,7,6,0,10,0,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step122284 : Forces 13 101 11 [1,7,6,0,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195494⟩, True.intro⟩, step195495⟩, True.intro⟩, step195496⟩, True.intro⟩, step195497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195498 : Forces 13 101 12 [1,7,6,0,0,10,9,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step284452 : Forces 13 101 13 [1,7,6,11,0,10,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step284453 : Forces 13 101 13 [1,7,6,11,12,10,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e),(3333,p 0x4210)] ?_
  decide +kernel

theorem step284454 : Forces 13 101 13 [1,7,6,11,0,10,9,12,4,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step284455 : Forces 13 101 13 [1,7,6,11,0,10,9,0,4,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step195499 : Forces 13 101 12 [1,7,6,11,0,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284453⟩, True.intro⟩, True.intro⟩, step284454⟩, True.intro⟩, step284455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284456 : Forces 13 101 13 [1,7,6,0,11,10,9,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step436123 : Forces 13 101 16 [1,7,6,12,11,10,9,0,4,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step436124 : Forces 13 101 16 [1,7,6,12,11,10,9,15,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step436125 : Forces 13 101 16 [1,7,6,12,11,10,9,0,4,15,2,3] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step412847 : Forces 13 101 15 [1,7,6,12,11,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step436123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436124⟩, True.intro⟩, step436125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366363 : Forces 13 101 14 [1,7,6,12,11,10,9,0,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412847
  decide +kernel

theorem step284457 : Forces 13 101 13 [1,7,6,12,11,10,9,0,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366363
  decide +kernel

theorem step284458 : Forces 13 101 13 [1,7,6,0,11,10,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step284459 : Forces 13 101 13 [1,7,6,0,11,10,9,0,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195500 : Forces 13 101 12 [1,7,6,0,11,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284458⟩, True.intro⟩, step284459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284460 : Forces 13 101 13 [1,7,6,0,0,10,9,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step284461 : Forces 13 101 13 [1,7,6,12,0,10,9,11,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1931491a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step445828 : Forces 13 101 17 [1,7,6,0,12,10,9,11,4,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445829 : Forces 13 101 17 [1,7,6,16,12,10,9,11,4,0,2,3] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step445830 : Forces 13 101 17 [1,7,6,0,12,10,9,11,4,16,2,3] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step436126 : Forces 13 101 16 [1,7,6,0,12,10,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step445828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412848 : Forces 13 101 15 [1,7,6,0,12,10,9,11,4,0,2,3] [] Required := by
  refine advance 7 9 ?_ step436126
  decide +kernel

theorem step366364 : Forces 13 101 14 [1,7,6,0,12,10,9,11,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step412848
  decide +kernel

theorem step284462 : Forces 13 101 13 [1,7,6,0,12,10,9,11,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step366364
  decide +kernel

theorem step284463 : Forces 13 101 13 [1,7,6,0,0,10,9,11,4,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step195501 : Forces 13 101 12 [1,7,6,0,0,10,9,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step284460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284461⟩, step284462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195502 : Forces 13 101 12 [1,7,6,0,0,10,9,0,4,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step122285 : Forces 13 101 11 [1,7,6,0,0,10,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195499⟩, step195500⟩, True.intro⟩, True.intro⟩, step195501⟩, True.intro⟩, step195502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122286 : Forces 13 101 11 [1,7,6,0,0,0,9,10,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step122287 : Forces 13 101 11 [1,7,6,0,0,0,9,0,4,10,2,3] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step66761 : Forces 13 101 10 [1,7,6,0,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122283⟩, step122284⟩, step122285⟩, True.intro⟩, step122286⟩, True.intro⟩, step122287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66762 : Forces 13 101 10 [1,7,6,0,0,0,0,9,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step66763 : Forces 13 101 10 [1,7,6,0,0,0,0,0,4,9,2,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step31523 : Forces 13 101 9 [1,7,6,0,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66758⟩, step66759⟩, step66760⟩, step66761⟩, step66762⟩, True.intro⟩, step66763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14260 : Forces 13 101 8 [1,7,6,0,0,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step31523
  decide +kernel

theorem step14261 : Forces 13 101 8 [1,0,6,7,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(231,p 0x64c524ca699e394818a3162882),(77,p 0x64c524ca699e314818a3162882),(230,p 0x64c524ba699e314818a3162882),(308,p 0x64c524aa699e314814a3122082),(231,p 0x64c5249a699e314814a3122082),(308,p 0x64c5249a689a314814a3122082),(153,p 0x133cd14a50e1882)] ?_
  decide +kernel

theorem step31524 : Forces 13 101 9 [1,0,6,0,7,0,0,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step122288 : Forces 13 101 11 [1,8,6,0,7,0,0,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step122289 : Forces 13 101 11 [1,8,6,10,7,0,0,0,4,0,2,3] [] Required := by
  refine priced 9999 [(769,p 0x3262925534473143188),(769,p 0x3262924d34473143188),(770,p 0x99e318c)] ?_
  decide +kernel

theorem step195503 : Forces 13 101 12 [1,8,6,0,7,10,0,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step195504 : Forces 13 101 12 [1,8,6,11,7,10,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step284464 : Forces 13 101 13 [1,8,6,0,7,10,11,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284465 : Forces 13 101 13 [1,8,6,12,7,10,11,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e),(3333,p 0x4210)] ?_
  decide +kernel

theorem step366365 : Forces 13 101 14 [1,8,6,0,7,10,11,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366366 : Forces 13 101 14 [1,8,6,13,7,10,11,12,4,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step366367 : Forces 13 101 14 [1,8,6,0,7,10,11,12,4,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step284466 : Forces 13 101 13 [1,8,6,0,7,10,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284467 : Forces 13 101 13 [1,8,6,0,7,10,11,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195505 : Forces 13 101 12 [1,8,6,0,7,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284466⟩, True.intro⟩, step284467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195506 : Forces 13 101 12 [1,8,6,0,7,10,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195507 : Forces 13 101 12 [1,8,6,0,7,10,0,0,4,11,2,3] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step122290 : Forces 13 101 11 [1,8,6,0,7,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195504⟩, True.intro⟩, True.intro⟩, step195505⟩, step195506⟩, True.intro⟩, step195507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195508 : Forces 13 101 12 [1,8,6,0,7,0,10,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195509 : Forces 13 101 12 [1,8,6,11,7,0,10,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step284468 : Forces 13 101 13 [1,8,6,0,7,11,10,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284469 : Forces 13 101 13 [1,8,6,12,7,11,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step366368 : Forces 13 101 14 [1,8,6,0,7,11,10,12,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step366369 : Forces 13 101 14 [1,8,6,13,7,11,10,12,4,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step366370 : Forces 13 101 14 [1,8,6,0,7,11,10,12,4,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step284470 : Forces 13 101 13 [1,8,6,0,7,11,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step366368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step366369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284471 : Forces 13 101 13 [1,8,6,0,7,11,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step195510 : Forces 13 101 12 [1,8,6,0,7,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284470⟩, True.intro⟩, step284471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195511 : Forces 13 101 12 [1,8,6,0,7,0,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step195512 : Forces 13 101 12 [1,8,6,0,7,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step122291 : Forces 13 101 11 [1,8,6,0,7,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195509⟩, True.intro⟩, step195510⟩, True.intro⟩, step195511⟩, True.intro⟩, step195512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122292 : Forces 13 101 11 [1,8,6,0,7,0,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step122293 : Forces 13 101 11 [1,8,6,0,7,0,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66764 : Forces 13 101 10 [1,8,6,0,7,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122289⟩, True.intro⟩, step122290⟩, step122291⟩, step122292⟩, True.intro⟩, step122293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31525 : Forces 13 101 9 [1,8,6,0,7,0,0,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66764
  decide +kernel

theorem step31526 : Forces 13 101 9 [1,0,6,8,7,0,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(635,p 0x193149329a6418a1cc4162882),(159,p 0x193149269a2398a18c4162882),(396,p 0x193149269a2398a18c4122082),(159,p 0x1931492699e398a18c4122082),(80,p 0x4d118c60e1882)] ?_
  decide +kernel

theorem step66765 : Forces 13 101 10 [1,0,6,0,7,8,0,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step66766 : Forces 13 101 10 [1,9,6,0,7,8,0,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step66767 : Forces 13 101 10 [1,0,6,9,7,8,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step122294 : Forces 13 101 11 [1,0,6,0,7,8,9,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122295 : Forces 13 101 11 [1,10,6,0,7,8,9,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step122296 : Forces 13 101 11 [1,0,6,10,7,8,9,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step122297 : Forces 13 101 11 [1,0,6,0,7,8,9,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122298 : Forces 13 101 11 [1,0,6,0,7,8,9,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66768 : Forces 13 101 10 [1,0,6,0,7,8,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122295⟩, True.intro⟩, step122296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122297⟩, True.intro⟩, step122298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66769 : Forces 13 101 10 [1,0,6,0,7,8,0,9,4,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728d1883162882),(357,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e612728d1883122082),(1072,p 0xa1082)] ?_
  decide +kernel

theorem step66770 : Forces 13 101 10 [1,0,6,0,7,8,0,0,4,9,2,3] [] Required := by
  refine collision 4 6 8 11 15 ?_
  decide +kernel

theorem step31527 : Forces 13 101 9 [1,0,6,0,7,8,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66766⟩, True.intro⟩, step66767⟩, True.intro⟩, True.intro⟩, step66768⟩, step66769⟩, True.intro⟩, step66770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66771 : Forces 13 101 10 [1,0,6,0,7,0,8,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step195513 : Forces 13 101 12 [1,9,6,0,7,0,8,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195514 : Forces 13 101 12 [1,9,6,11,7,0,8,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step284472 : Forces 13 101 13 [1,9,6,0,7,11,8,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284473 : Forces 13 101 13 [1,9,6,12,7,11,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step284474 : Forces 13 101 13 [1,9,6,0,7,11,8,12,4,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step284475 : Forces 13 101 13 [1,9,6,0,7,11,8,0,4,12,2,3] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step195515 : Forces 13 101 12 [1,9,6,0,7,11,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284474⟩, True.intro⟩, step284475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195516 : Forces 13 101 12 [1,9,6,0,7,0,8,11,4,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step195517 : Forces 13 101 12 [1,9,6,0,7,0,8,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step122299 : Forces 13 101 11 [1,9,6,0,7,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195514⟩, True.intro⟩, step195515⟩, True.intro⟩, step195516⟩, True.intro⟩, step195517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66772 : Forces 13 101 10 [1,9,6,0,7,0,8,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122299
  decide +kernel

theorem step66773 : Forces 13 101 10 [1,0,6,9,7,0,8,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step122300 : Forces 13 101 11 [1,0,6,0,7,9,8,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step122301 : Forces 13 101 11 [1,10,6,0,7,9,8,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step122302 : Forces 13 101 11 [1,0,6,10,7,9,8,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step122303 : Forces 13 101 11 [1,0,6,0,7,9,8,10,4,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step122304 : Forces 13 101 11 [1,0,6,0,7,9,8,0,4,10,2,3] [] Required := by
  refine collision 4 6 8 11 16 ?_
  decide +kernel

theorem step66774 : Forces 13 101 10 [1,0,6,0,7,9,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122301⟩, True.intro⟩, step122302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122303⟩, True.intro⟩, step122304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66775 : Forces 13 101 10 [1,0,6,0,7,0,8,9,4,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66776 : Forces 13 101 10 [1,0,6,0,7,0,8,0,4,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31528 : Forces 13 101 9 [1,0,6,0,7,0,8,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66772⟩, True.intro⟩, step66773⟩, True.intro⟩, step66774⟩, True.intro⟩, step66775⟩, True.intro⟩, step66776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31529 : Forces 13 101 9 [1,0,6,0,7,0,0,8,4,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826990628d1883162882),(1,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step31530 : Forces 13 101 9 [1,0,6,0,7,0,0,0,4,8,2,3] [] Required := by
  refine priced 10000 [(833,p 0xba678e628d14830e1882),(1250,p 0x9a278c628b14830e1882),(417,p 0x2689e318a14840e1882)] ?_
  decide +kernel

theorem step14262 : Forces 13 101 8 [1,0,6,0,7,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31525⟩, True.intro⟩, step31526⟩, True.intro⟩, step31527⟩, step31528⟩, step31529⟩, True.intro⟩, step31530⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
