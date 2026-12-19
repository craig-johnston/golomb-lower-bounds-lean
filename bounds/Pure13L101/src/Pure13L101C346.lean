import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58372 : Forces 13 101 10 [1,5,0,0,8,2,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step58373 : Forces 13 101 10 [1,5,9,0,8,2,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(588,p 0x32cb2992730839478c41862083102),(2353,p 0x174d13c73982108),(1765,p 0x264210)] ?_
  decide +kernel

theorem step177780 : Forces 13 101 12 [1,5,0,9,8,2,0,0,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step177781 : Forces 13 101 12 [1,5,11,9,8,2,0,0,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step177782 : Forces 13 101 12 [1,5,0,9,8,2,11,0,0,0,4,3] [] Required := by
  refine priced 10003 [(667,p 0xcb2a928389418420a3c618830c2),(333,p 0xca6421024318818c2),(4333,p 0xaa64210)] ?_
  decide +kernel

theorem step265679 : Forces 13 101 13 [1,5,0,9,8,2,0,11,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265680 : Forces 13 101 13 [1,5,12,9,8,2,0,11,0,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step265681 : Forces 13 101 13 [1,5,0,9,8,2,12,11,0,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x65931281293894984a4a34618830c2),(2,p 0xcaa4a5024318818c2),(3,p 0x2a4a52)] ?_
  decide +kernel

theorem step355419 : Forces 13 101 14 [1,5,0,9,8,2,0,11,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355420 : Forces 13 101 14 [1,5,13,9,8,2,0,11,12,0,4,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step355421 : Forces 13 101 14 [1,5,0,9,8,2,13,11,12,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355422 : Forces 13 101 14 [1,5,0,9,8,2,0,11,12,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step265682 : Forces 13 101 13 [1,5,0,9,8,2,0,11,12,0,4,3] [] Required := by
  refine splitGap ?_ step355419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355421⟩, True.intro⟩, True.intro⟩, step355422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265683 : Forces 13 101 13 [1,5,0,9,8,2,0,11,0,12,4,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step177783 : Forces 13 101 12 [1,5,0,9,8,2,0,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step265679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265681⟩, True.intro⟩, step265682⟩, step265683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265684 : Forces 13 101 13 [1,5,0,9,8,2,0,0,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step265685 : Forces 13 101 13 [1,5,12,9,8,2,0,0,11,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step355423 : Forces 13 101 14 [1,5,0,9,8,2,12,0,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355424 : Forces 13 101 14 [1,5,13,9,8,2,12,0,11,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step355425 : Forces 13 101 14 [1,5,0,9,8,2,12,13,11,0,4,3] [] Required := by
  refine priced 9996 [(833,p 0x64c524629034618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step355426 : Forces 13 101 14 [1,5,0,9,8,2,12,0,11,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step265686 : Forces 13 101 13 [1,5,0,9,8,2,12,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step355423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355425⟩, True.intro⟩, step355426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355427 : Forces 13 101 14 [1,5,0,9,8,2,0,12,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355428 : Forces 13 101 14 [1,5,13,9,8,2,0,12,11,0,4,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step355429 : Forces 13 101 14 [1,5,0,9,8,2,13,12,11,0,4,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step355430 : Forces 13 101 14 [1,5,0,9,8,2,0,12,11,13,4,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step265687 : Forces 13 101 13 [1,5,0,9,8,2,0,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step355427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355429⟩, True.intro⟩, True.intro⟩, step355430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265688 : Forces 13 101 13 [1,5,0,9,8,2,0,0,11,12,4,3] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step177784 : Forces 13 101 12 [1,5,0,9,8,2,0,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step265684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265686⟩, step265687⟩, True.intro⟩, step265688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177785 : Forces 13 101 12 [1,5,0,9,8,2,0,0,0,11,4,3] [] Required := by
  refine priced 10004 [(667,p 0xcb2992730839439c834618830c2),(2000,p 0x4d13c739818c6),(1333,p 0x264210)] ?_
  decide +kernel

theorem step110706 : Forces 13 101 11 [1,5,0,9,8,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step177780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177782⟩, step177783⟩, step177784⟩, step177785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58374 : Forces 13 101 10 [1,5,0,9,8,2,0,0,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step110706
  decide +kernel

theorem step58375 : Forces 13 101 10 [1,5,0,0,8,2,9,0,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x5d321081218c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step177786 : Forces 13 101 12 [1,5,0,0,8,2,0,9,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265689 : Forces 13 101 13 [1,5,11,0,8,2,0,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step265690 : Forces 13 101 13 [1,5,11,12,8,2,0,9,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step265691 : Forces 13 101 13 [1,5,11,0,8,2,12,9,0,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step355431 : Forces 13 101 14 [1,5,11,0,8,2,0,9,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355432 : Forces 13 101 14 [1,5,11,13,8,2,0,9,12,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step407099 : Forces 13 101 15 [1,5,11,0,8,2,13,9,12,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407100 : Forces 13 101 15 [1,5,11,14,8,2,13,9,12,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step407101 : Forces 13 101 15 [1,5,11,0,8,2,13,9,12,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step355433 : Forces 13 101 14 [1,5,11,0,8,2,13,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step407099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355434 : Forces 13 101 14 [1,5,11,0,8,2,0,9,12,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265692 : Forces 13 101 13 [1,5,11,0,8,2,0,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step355431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355432⟩, True.intro⟩, True.intro⟩, step355433⟩, True.intro⟩, True.intro⟩, step355434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265693 : Forces 13 101 13 [1,5,11,0,8,2,0,9,0,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step177787 : Forces 13 101 12 [1,5,11,0,8,2,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step265689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265690⟩, True.intro⟩, True.intro⟩, step265691⟩, True.intro⟩, step265692⟩, step265693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265694 : Forces 13 101 13 [1,5,0,11,8,2,0,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step265695 : Forces 13 101 13 [1,5,12,11,8,2,0,9,0,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step265696 : Forces 13 101 13 [1,5,0,11,8,2,12,9,0,0,4,3] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step265697 : Forces 13 101 13 [1,5,0,11,8,2,0,9,12,0,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step265698 : Forces 13 101 13 [1,5,0,11,8,2,0,9,0,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step177788 : Forces 13 101 12 [1,5,0,11,8,2,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step265694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265696⟩, True.intro⟩, step265697⟩, step265698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177789 : Forces 13 101 12 [1,5,0,0,8,2,11,9,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0x32992940d1c318818c2)] ?_
  decide +kernel

theorem step265699 : Forces 13 101 13 [1,5,0,0,8,2,0,9,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step355435 : Forces 13 101 14 [1,5,12,0,8,2,0,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355436 : Forces 13 101 14 [1,5,12,13,8,2,0,9,11,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step407102 : Forces 13 101 15 [1,5,12,0,8,2,13,9,11,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407103 : Forces 13 101 15 [1,5,12,14,8,2,13,9,11,0,4,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step407104 : Forces 13 101 15 [1,5,12,0,8,2,13,9,11,14,4,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step355437 : Forces 13 101 14 [1,5,12,0,8,2,13,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step407102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355438 : Forces 13 101 14 [1,5,12,0,8,2,0,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265700 : Forces 13 101 13 [1,5,12,0,8,2,0,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step355435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355436⟩, True.intro⟩, True.intro⟩, step355437⟩, True.intro⟩, True.intro⟩, step355438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265701 : Forces 13 101 13 [1,5,0,12,8,2,0,9,11,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step355439 : Forces 13 101 14 [1,5,0,0,8,2,12,9,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step433461 : Forces 13 101 16 [1,5,13,0,8,2,12,9,11,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433462 : Forces 13 101 16 [1,5,13,15,8,2,12,9,11,0,4,3] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step433463 : Forces 13 101 16 [1,5,13,0,8,2,12,9,11,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step407105 : Forces 13 101 15 [1,5,13,0,8,2,12,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step433461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355440 : Forces 13 101 14 [1,5,13,0,8,2,12,9,11,0,4,3] [] Required := by
  refine advance 5 7 ?_ step407105
  decide +kernel

theorem step355441 : Forces 13 101 14 [1,5,0,13,8,2,12,9,11,0,4,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step355442 : Forces 13 101 14 [1,5,0,0,8,2,12,9,11,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265702 : Forces 13 101 13 [1,5,0,0,8,2,12,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step355439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355440⟩, step355441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355443 : Forces 13 101 14 [1,5,0,0,8,2,0,9,11,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355444 : Forces 13 101 14 [1,5,13,0,8,2,0,9,11,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step355445 : Forces 13 101 14 [1,5,0,13,8,2,0,9,11,12,4,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step355446 : Forces 13 101 14 [1,5,0,0,8,2,13,9,11,12,4,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step265703 : Forces 13 101 13 [1,5,0,0,8,2,0,9,11,12,4,3] [] Required := by
  refine splitGap ?_ step355443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355444⟩, step355445⟩, True.intro⟩, True.intro⟩, step355446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177790 : Forces 13 101 12 [1,5,0,0,8,2,0,9,11,0,4,3] [] Required := by
  refine splitGap ?_ step265699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265700⟩, step265701⟩, True.intro⟩, True.intro⟩, step265702⟩, True.intro⟩, True.intro⟩, step265703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265704 : Forces 13 101 13 [1,5,0,0,8,2,0,9,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265705 : Forces 13 101 13 [1,5,12,0,8,2,0,9,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step355447 : Forces 13 101 14 [1,5,0,12,8,2,0,9,0,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step355448 : Forces 13 101 14 [1,5,13,12,8,2,0,9,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355449 : Forces 13 101 14 [1,5,0,12,8,2,13,9,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step355450 : Forces 13 101 14 [1,5,0,12,8,2,0,9,13,11,4,3] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step265706 : Forces 13 101 13 [1,5,0,12,8,2,0,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step355447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355449⟩, True.intro⟩, step355450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265707 : Forces 13 101 13 [1,5,0,0,8,2,12,9,0,11,4,3] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step355451 : Forces 13 101 14 [1,5,0,0,8,2,0,9,12,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355452 : Forces 13 101 14 [1,5,13,0,8,2,0,9,12,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355453 : Forces 13 101 14 [1,5,0,13,8,2,0,9,12,11,4,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step355454 : Forces 13 101 14 [1,5,0,0,8,2,13,9,12,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step265708 : Forces 13 101 13 [1,5,0,0,8,2,0,9,12,11,4,3] [] Required := by
  refine splitGap ?_ step355451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355452⟩, step355453⟩, True.intro⟩, True.intro⟩, step355454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177791 : Forces 13 101 12 [1,5,0,0,8,2,0,9,0,11,4,3] [] Required := by
  refine splitGap ?_ step265704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265705⟩, step265706⟩, True.intro⟩, True.intro⟩, step265707⟩, True.intro⟩, step265708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110707 : Forces 13 101 11 [1,5,0,0,8,2,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step177786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177787⟩, step177788⟩, True.intro⟩, True.intro⟩, step177789⟩, True.intro⟩, step177790⟩, step177791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58376 : Forces 13 101 10 [1,5,0,0,8,2,0,9,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step110707
  decide +kernel

theorem step177792 : Forces 13 101 12 [1,5,0,0,8,2,0,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step265709 : Forces 13 101 13 [1,5,11,0,8,2,0,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step265710 : Forces 13 101 13 [1,5,11,12,8,2,0,0,9,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step265711 : Forces 13 101 13 [1,5,11,0,8,2,12,0,9,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step355455 : Forces 13 101 14 [1,5,11,0,8,2,0,12,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355456 : Forces 13 101 14 [1,5,11,13,8,2,0,12,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step407106 : Forces 13 101 15 [1,5,11,0,8,2,13,12,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407107 : Forces 13 101 15 [1,5,11,14,8,2,13,12,9,0,4,3] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step407108 : Forces 13 101 15 [1,5,11,0,8,2,13,12,9,14,4,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step355457 : Forces 13 101 14 [1,5,11,0,8,2,13,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step407106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355458 : Forces 13 101 14 [1,5,11,0,8,2,0,12,9,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step265712 : Forces 13 101 13 [1,5,11,0,8,2,0,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step355455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355456⟩, True.intro⟩, True.intro⟩, step355457⟩, True.intro⟩, True.intro⟩, step355458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265713 : Forces 13 101 13 [1,5,11,0,8,2,0,0,9,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step177793 : Forces 13 101 12 [1,5,11,0,8,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step265709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step265710⟩, True.intro⟩, True.intro⟩, step265711⟩, step265712⟩, True.intro⟩, step265713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265714 : Forces 13 101 13 [1,5,0,11,8,2,0,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step265715 : Forces 13 101 13 [1,5,12,11,8,2,0,0,9,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step355459 : Forces 13 101 14 [1,5,0,11,8,2,12,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step355460 : Forces 13 101 14 [1,5,13,11,8,2,12,0,9,0,4,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step355461 : Forces 13 101 14 [1,5,0,11,8,2,12,13,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step355462 : Forces 13 101 14 [1,5,0,11,8,2,12,0,9,13,4,3] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step265716 : Forces 13 101 13 [1,5,0,11,8,2,12,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step355459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355461⟩, True.intro⟩, step355462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265717 : Forces 13 101 13 [1,5,0,11,8,2,0,12,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step265718 : Forces 13 101 13 [1,5,0,11,8,2,0,0,9,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step177794 : Forces 13 101 12 [1,5,0,11,8,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step265714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265716⟩, step265717⟩, True.intro⟩, step265718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265719 : Forces 13 101 13 [1,5,0,0,8,2,11,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step407109 : Forces 13 101 15 [1,5,12,0,8,2,11,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433464 : Forces 13 101 16 [1,5,12,14,8,2,11,0,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433465 : Forces 13 101 16 [1,5,12,14,8,2,11,15,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step433466 : Forces 13 101 16 [1,5,12,14,8,2,11,0,9,15,4,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step407110 : Forces 13 101 15 [1,5,12,14,8,2,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step433464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433465⟩, True.intro⟩, step433466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433467 : Forces 13 101 16 [1,5,12,0,8,2,11,14,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433468 : Forces 13 101 16 [1,5,12,15,8,2,11,14,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step444955 : Forces 13 101 17 [1,5,12,0,8,2,11,14,9,15,4,3] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step444956 : Forces 13 101 17 [1,5,12,16,8,2,11,14,9,15,4,3] [] Required := by
  refine collision 2 4 8 11 28 ?_
  decide +kernel

theorem step433469 : Forces 13 101 16 [1,5,12,0,8,2,11,14,9,15,4,3] [] Required := by
  refine splitGap ?_ step444955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407111 : Forces 13 101 15 [1,5,12,0,8,2,11,14,9,0,4,3] [] Required := by
  refine splitGap ?_ step433467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407112 : Forces 13 101 15 [1,5,12,0,8,2,11,0,9,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355463 : Forces 13 101 14 [1,5,12,0,8,2,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407111⟩, True.intro⟩, step407112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265720 : Forces 13 101 13 [1,5,12,0,8,2,11,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355463
  decide +kernel

theorem step407113 : Forces 13 101 15 [1,5,0,12,8,2,11,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step407114 : Forces 13 101 15 [1,5,14,12,8,2,11,0,9,0,4,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step433470 : Forces 13 101 16 [1,5,0,12,8,2,11,14,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433471 : Forces 13 101 16 [1,5,15,12,8,2,11,14,9,0,4,3] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step433472 : Forces 13 101 16 [1,5,0,12,8,2,11,14,9,15,4,3] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step407115 : Forces 13 101 15 [1,5,0,12,8,2,11,14,9,0,4,3] [] Required := by
  refine splitGap ?_ step433470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407116 : Forces 13 101 15 [1,5,0,12,8,2,11,0,9,14,4,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step355464 : Forces 13 101 14 [1,5,0,12,8,2,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407115⟩, True.intro⟩, step407116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265721 : Forces 13 101 13 [1,5,0,12,8,2,11,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step355464
  decide +kernel

theorem step265722 : Forces 13 101 13 [1,5,0,0,8,2,11,12,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step265723 : Forces 13 101 13 [1,5,0,0,8,2,11,0,9,12,4,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step177795 : Forces 13 101 12 [1,5,0,0,8,2,11,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step265719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265720⟩, step265721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265722⟩, True.intro⟩, step265723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265724 : Forces 13 101 13 [1,5,0,0,8,2,0,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step355465 : Forces 13 101 14 [1,5,12,0,8,2,0,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355466 : Forces 13 101 14 [1,5,12,13,8,2,0,11,9,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step407117 : Forces 13 101 15 [1,5,12,0,8,2,13,11,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407118 : Forces 13 101 15 [1,5,12,14,8,2,13,11,9,0,4,3] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step407119 : Forces 13 101 15 [1,5,12,0,8,2,13,11,9,14,4,3] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step355467 : Forces 13 101 14 [1,5,12,0,8,2,13,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step407117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355468 : Forces 13 101 14 [1,5,12,0,8,2,0,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265725 : Forces 13 101 13 [1,5,12,0,8,2,0,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step355465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355466⟩, True.intro⟩, True.intro⟩, step355467⟩, True.intro⟩, True.intro⟩, step355468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265726 : Forces 13 101 13 [1,5,0,12,8,2,0,11,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step355469 : Forces 13 101 14 [1,5,0,0,8,2,12,11,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step433473 : Forces 13 101 16 [1,5,13,0,8,2,12,11,9,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433474 : Forces 13 101 16 [1,5,13,15,8,2,12,11,9,0,4,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step433475 : Forces 13 101 16 [1,5,13,0,8,2,12,11,9,15,4,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step407120 : Forces 13 101 15 [1,5,13,0,8,2,12,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step433473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355470 : Forces 13 101 14 [1,5,13,0,8,2,12,11,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step407120
  decide +kernel

theorem step355471 : Forces 13 101 14 [1,5,0,13,8,2,12,11,9,0,4,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step355472 : Forces 13 101 14 [1,5,0,0,8,2,12,11,9,13,4,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step265727 : Forces 13 101 13 [1,5,0,0,8,2,12,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step355469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355470⟩, step355471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355473 : Forces 13 101 14 [1,5,0,0,8,2,0,11,9,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355474 : Forces 13 101 14 [1,5,13,0,8,2,0,11,9,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step355475 : Forces 13 101 14 [1,5,0,13,8,2,0,11,9,12,4,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step355476 : Forces 13 101 14 [1,5,0,0,8,2,13,11,9,12,4,3] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step265728 : Forces 13 101 13 [1,5,0,0,8,2,0,11,9,12,4,3] [] Required := by
  refine splitGap ?_ step355473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355474⟩, step355475⟩, True.intro⟩, True.intro⟩, step355476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177796 : Forces 13 101 12 [1,5,0,0,8,2,0,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step265724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265725⟩, step265726⟩, True.intro⟩, True.intro⟩, step265727⟩, True.intro⟩, True.intro⟩, step265728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265729 : Forces 13 101 13 [1,5,0,0,8,2,0,0,9,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step265730 : Forces 13 101 13 [1,5,12,0,8,2,0,0,9,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step265731 : Forces 13 101 13 [1,5,0,12,8,2,0,0,9,11,4,3] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step265732 : Forces 13 101 13 [1,5,0,0,8,2,12,0,9,11,4,3] [] Required := by
  refine priced 10 [(1,p 0x13210710830d24318818c2),(1,p 0x13210710830d1c318818c2),(1,p 0x12840d1c318818c2)] ?_
  decide +kernel

theorem step355477 : Forces 13 101 14 [1,5,0,0,8,2,0,12,9,11,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355478 : Forces 13 101 14 [1,5,13,0,8,2,0,12,9,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step355479 : Forces 13 101 14 [1,5,0,13,8,2,0,12,9,11,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step355480 : Forces 13 101 14 [1,5,0,0,8,2,13,12,9,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step265733 : Forces 13 101 13 [1,5,0,0,8,2,0,12,9,11,4,3] [] Required := by
  refine splitGap ?_ step355477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355478⟩, step355479⟩, True.intro⟩, True.intro⟩, step355480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177797 : Forces 13 101 12 [1,5,0,0,8,2,0,0,9,11,4,3] [] Required := by
  refine splitGap ?_ step265729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265730⟩, step265731⟩, True.intro⟩, True.intro⟩, step265732⟩, step265733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110708 : Forces 13 101 11 [1,5,0,0,8,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step177792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177793⟩, step177794⟩, True.intro⟩, True.intro⟩, step177795⟩, step177796⟩, True.intro⟩, step177797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58377 : Forces 13 101 10 [1,5,0,0,8,2,0,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step110708
  decide +kernel

theorem step58378 : Forces 13 101 10 [1,5,0,0,8,2,0,0,0,9,4,3] [] Required := by
  refine priced 1 [(1,p 0x4d11ce71218c6)] ?_
  decide +kernel

theorem step26829 : Forces 13 101 9 [1,5,0,0,8,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step58372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58373⟩, step58374⟩, True.intro⟩, True.intro⟩, step58375⟩, step58376⟩, step58377⟩, step58378⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
