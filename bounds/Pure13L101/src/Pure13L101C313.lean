import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step57690 : Forces 13 101 10 [1,5,0,0,8,2,0,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step57691 : Forces 13 101 10 [1,5,9,0,8,2,0,0,0,0,3,4] [] Required := by
  refine priced 10000 [(625,p 0x32cb2992730839468c41862083102),(937,p 0x174d13c73982108),(1563,p 0x154d13c73982108),(937,p 0xaa64210)] ?_
  decide +kernel

theorem step57692 : Forces 13 101 10 [1,5,0,9,8,2,0,0,0,0,3,4] [] Required := by
  refine priced 9998 [(769,p 0x32cb2992730839441c834618830c2),(769,p 0x194d13c739818c6),(770,p 0x2a9a239ce),(769,p 0x4a52)] ?_
  decide +kernel

theorem step57693 : Forces 13 101 10 [1,5,0,0,8,2,9,0,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x5d321081218c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step176766 : Forces 13 101 12 [1,5,0,0,8,2,0,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264604 : Forces 13 101 13 [1,5,11,0,8,2,0,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step264605 : Forces 13 101 13 [1,5,11,12,8,2,0,9,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step264606 : Forces 13 101 13 [1,5,11,0,8,2,12,9,0,0,3,4] [] Required := by
  refine priced 9999 [(370,p 0xcb26250252712930949488e41862083102),(2223,p 0x194c94a02908)] ?_
  decide +kernel

theorem step354571 : Forces 13 101 14 [1,5,11,0,8,2,0,9,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354572 : Forces 13 101 14 [1,5,11,13,8,2,0,9,12,0,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step406685 : Forces 13 101 15 [1,5,11,0,8,2,13,9,12,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406686 : Forces 13 101 15 [1,5,11,14,8,2,13,9,12,0,3,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step406687 : Forces 13 101 15 [1,5,11,0,8,2,13,9,12,14,3,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step354573 : Forces 13 101 14 [1,5,11,0,8,2,13,9,12,0,3,4] [] Required := by
  refine splitGap ?_ step406685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354574 : Forces 13 101 14 [1,5,11,0,8,2,0,9,12,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step264607 : Forces 13 101 13 [1,5,11,0,8,2,0,9,12,0,3,4] [] Required := by
  refine splitGap ?_ step354571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354572⟩, True.intro⟩, True.intro⟩, step354573⟩, True.intro⟩, True.intro⟩, step354574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264608 : Forces 13 101 13 [1,5,11,0,8,2,0,9,0,12,3,4] [] Required := by
  refine priced 9998 [(588,p 0x64c4a0992730839478c41862083102),(2353,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step176767 : Forces 13 101 12 [1,5,11,0,8,2,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step264604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264605⟩, True.intro⟩, True.intro⟩, step264606⟩, True.intro⟩, step264607⟩, step264608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264609 : Forces 13 101 13 [1,5,0,11,8,2,0,9,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step264610 : Forces 13 101 13 [1,5,12,11,8,2,0,9,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step264611 : Forces 13 101 13 [1,5,0,11,8,2,12,9,0,0,3,4] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step264612 : Forces 13 101 13 [1,5,0,11,8,2,0,9,12,0,3,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step264613 : Forces 13 101 13 [1,5,0,11,8,2,0,9,0,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step176768 : Forces 13 101 12 [1,5,0,11,8,2,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step264609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264611⟩, True.intro⟩, step264612⟩, step264613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176769 : Forces 13 101 12 [1,5,0,0,8,2,11,9,0,0,3,4] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a0524e252612929134618830c2),(833,p 0x32a92940d1c318818c2),(833,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step264614 : Forces 13 101 13 [1,5,0,0,8,2,0,9,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step354575 : Forces 13 101 14 [1,5,12,0,8,2,0,9,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354576 : Forces 13 101 14 [1,5,12,13,8,2,0,9,11,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step406688 : Forces 13 101 15 [1,5,12,0,8,2,13,9,11,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406689 : Forces 13 101 15 [1,5,12,14,8,2,13,9,11,0,3,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step406690 : Forces 13 101 15 [1,5,12,0,8,2,13,9,11,14,3,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step354577 : Forces 13 101 14 [1,5,12,0,8,2,13,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step406688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354578 : Forces 13 101 14 [1,5,12,0,8,2,0,9,11,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264615 : Forces 13 101 13 [1,5,12,0,8,2,0,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step354575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354576⟩, True.intro⟩, True.intro⟩, step354577⟩, True.intro⟩, True.intro⟩, step354578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264616 : Forces 13 101 13 [1,5,0,12,8,2,0,9,11,0,3,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step354579 : Forces 13 101 14 [1,5,0,0,8,2,12,9,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step433284 : Forces 13 101 16 [1,5,13,0,8,2,12,9,11,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433285 : Forces 13 101 16 [1,5,13,15,8,2,12,9,11,0,3,4] [] Required := by
  refine collision 0 4 5 9 34 ?_
  decide +kernel

theorem step433286 : Forces 13 101 16 [1,5,13,0,8,2,12,9,11,15,3,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step406691 : Forces 13 101 15 [1,5,13,0,8,2,12,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step433284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354580 : Forces 13 101 14 [1,5,13,0,8,2,12,9,11,0,3,4] [] Required := by
  refine advance 5 7 ?_ step406691
  decide +kernel

theorem step354581 : Forces 13 101 14 [1,5,0,13,8,2,12,9,11,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step354582 : Forces 13 101 14 [1,5,0,0,8,2,12,9,11,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264617 : Forces 13 101 13 [1,5,0,0,8,2,12,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step354579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354580⟩, step354581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354583 : Forces 13 101 14 [1,5,0,0,8,2,0,9,11,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354584 : Forces 13 101 14 [1,5,13,0,8,2,0,9,11,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step354585 : Forces 13 101 14 [1,5,0,13,8,2,0,9,11,12,3,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step354586 : Forces 13 101 14 [1,5,0,0,8,2,13,9,11,12,3,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step264618 : Forces 13 101 13 [1,5,0,0,8,2,0,9,11,12,3,4] [] Required := by
  refine splitGap ?_ step354583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354584⟩, step354585⟩, True.intro⟩, True.intro⟩, step354586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176770 : Forces 13 101 12 [1,5,0,0,8,2,0,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step264614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264615⟩, step264616⟩, True.intro⟩, True.intro⟩, step264617⟩, True.intro⟩, True.intro⟩, step264618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264619 : Forces 13 101 13 [1,5,0,0,8,2,0,9,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step264620 : Forces 13 101 13 [1,5,12,0,8,2,0,9,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step354587 : Forces 13 101 14 [1,5,0,12,8,2,0,9,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step354588 : Forces 13 101 14 [1,5,13,12,8,2,0,9,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354589 : Forces 13 101 14 [1,5,0,12,8,2,13,9,0,11,3,4] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step354590 : Forces 13 101 14 [1,5,0,12,8,2,0,9,13,11,3,4] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step264621 : Forces 13 101 13 [1,5,0,12,8,2,0,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step354587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354589⟩, True.intro⟩, step354590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264622 : Forces 13 101 13 [1,5,0,0,8,2,12,9,0,11,3,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step354591 : Forces 13 101 14 [1,5,0,0,8,2,0,9,12,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354592 : Forces 13 101 14 [1,5,13,0,8,2,0,9,12,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step354593 : Forces 13 101 14 [1,5,0,13,8,2,0,9,12,11,3,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step354594 : Forces 13 101 14 [1,5,0,0,8,2,13,9,12,11,3,4] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step264623 : Forces 13 101 13 [1,5,0,0,8,2,0,9,12,11,3,4] [] Required := by
  refine splitGap ?_ step354591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354592⟩, step354593⟩, True.intro⟩, True.intro⟩, step354594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176771 : Forces 13 101 12 [1,5,0,0,8,2,0,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step264619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264620⟩, step264621⟩, True.intro⟩, True.intro⟩, step264622⟩, True.intro⟩, step264623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109942 : Forces 13 101 11 [1,5,0,0,8,2,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step176766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176767⟩, step176768⟩, True.intro⟩, True.intro⟩, step176769⟩, True.intro⟩, step176770⟩, step176771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57694 : Forces 13 101 10 [1,5,0,0,8,2,0,9,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step109942
  decide +kernel

theorem step176772 : Forces 13 101 12 [1,5,0,0,8,2,0,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step264624 : Forces 13 101 13 [1,5,11,0,8,2,0,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step264625 : Forces 13 101 13 [1,5,11,12,8,2,0,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step264626 : Forces 13 101 13 [1,5,11,0,8,2,12,0,9,0,3,4] [] Required := by
  refine priced 9998 [(588,p 0xc98a499250712830941478c41862083102),(2353,p 0x16a5084202108)] ?_
  decide +kernel

theorem step354595 : Forces 13 101 14 [1,5,11,0,8,2,0,12,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354596 : Forces 13 101 14 [1,5,11,13,8,2,0,12,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step406692 : Forces 13 101 15 [1,5,11,0,8,2,13,12,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406693 : Forces 13 101 15 [1,5,11,14,8,2,13,12,9,0,3,4] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step406694 : Forces 13 101 15 [1,5,11,0,8,2,13,12,9,14,3,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step354597 : Forces 13 101 14 [1,5,11,0,8,2,13,12,9,0,3,4] [] Required := by
  refine splitGap ?_ step406692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354598 : Forces 13 101 14 [1,5,11,0,8,2,0,12,9,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step264627 : Forces 13 101 13 [1,5,11,0,8,2,0,12,9,0,3,4] [] Required := by
  refine splitGap ?_ step354595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354596⟩, True.intro⟩, True.intro⟩, step354597⟩, True.intro⟩, True.intro⟩, step354598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264628 : Forces 13 101 13 [1,5,11,0,8,2,0,0,9,12,3,4] [] Required := by
  refine priced 2 [(1,p 0x133c73982908)] ?_
  decide +kernel

theorem step176773 : Forces 13 101 12 [1,5,11,0,8,2,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step264624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264625⟩, True.intro⟩, True.intro⟩, step264626⟩, step264627⟩, True.intro⟩, step264628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264629 : Forces 13 101 13 [1,5,0,11,8,2,0,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step264630 : Forces 13 101 13 [1,5,12,11,8,2,0,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354599 : Forces 13 101 14 [1,5,0,11,8,2,12,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step354600 : Forces 13 101 14 [1,5,13,11,8,2,12,0,9,0,3,4] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step354601 : Forces 13 101 14 [1,5,0,11,8,2,12,13,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step354602 : Forces 13 101 14 [1,5,0,11,8,2,12,0,9,13,3,4] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step264631 : Forces 13 101 13 [1,5,0,11,8,2,12,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step354599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354601⟩, True.intro⟩, step354602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264632 : Forces 13 101 13 [1,5,0,11,8,2,0,12,9,0,3,4] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step264633 : Forces 13 101 13 [1,5,0,11,8,2,0,0,9,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step176774 : Forces 13 101 12 [1,5,0,11,8,2,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step264629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264631⟩, step264632⟩, True.intro⟩, step264633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264634 : Forces 13 101 13 [1,5,0,0,8,2,11,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step406695 : Forces 13 101 15 [1,5,12,0,8,2,11,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step433287 : Forces 13 101 16 [1,5,12,14,8,2,11,0,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step433288 : Forces 13 101 16 [1,5,12,14,8,2,11,15,9,0,3,4] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step433289 : Forces 13 101 16 [1,5,12,14,8,2,11,0,9,15,3,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step406696 : Forces 13 101 15 [1,5,12,14,8,2,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step433287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433288⟩, True.intro⟩, step433289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433290 : Forces 13 101 16 [1,5,12,0,8,2,11,14,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433291 : Forces 13 101 16 [1,5,12,15,8,2,11,14,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step433292 : Forces 13 101 16 [1,5,12,0,8,2,11,14,9,15,3,4] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step406697 : Forces 13 101 15 [1,5,12,0,8,2,11,14,9,0,3,4] [] Required := by
  refine splitGap ?_ step433290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406698 : Forces 13 101 15 [1,5,12,0,8,2,11,0,9,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354603 : Forces 13 101 14 [1,5,12,0,8,2,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step406695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406697⟩, True.intro⟩, step406698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264635 : Forces 13 101 13 [1,5,12,0,8,2,11,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step354603
  decide +kernel

theorem step406699 : Forces 13 101 15 [1,5,0,12,8,2,11,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406700 : Forces 13 101 15 [1,5,14,12,8,2,11,0,9,0,3,4] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step433293 : Forces 13 101 16 [1,5,0,12,8,2,11,14,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433294 : Forces 13 101 16 [1,5,15,12,8,2,11,14,9,0,3,4] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step433295 : Forces 13 101 16 [1,5,0,12,8,2,11,14,9,15,3,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step406701 : Forces 13 101 15 [1,5,0,12,8,2,11,14,9,0,3,4] [] Required := by
  refine splitGap ?_ step433293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406702 : Forces 13 101 15 [1,5,0,12,8,2,11,0,9,14,3,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354604 : Forces 13 101 14 [1,5,0,12,8,2,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step406699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406701⟩, True.intro⟩, step406702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264636 : Forces 13 101 13 [1,5,0,12,8,2,11,0,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step354604
  decide +kernel

theorem step264637 : Forces 13 101 13 [1,5,0,0,8,2,11,12,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step264638 : Forces 13 101 13 [1,5,0,0,8,2,11,0,9,12,3,4] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step176775 : Forces 13 101 12 [1,5,0,0,8,2,11,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step264634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264635⟩, step264636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264637⟩, True.intro⟩, step264638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264639 : Forces 13 101 13 [1,5,0,0,8,2,0,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step354605 : Forces 13 101 14 [1,5,12,0,8,2,0,11,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354606 : Forces 13 101 14 [1,5,12,13,8,2,0,11,9,0,3,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step406703 : Forces 13 101 15 [1,5,12,0,8,2,13,11,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406704 : Forces 13 101 15 [1,5,12,14,8,2,13,11,9,0,3,4] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step406705 : Forces 13 101 15 [1,5,12,0,8,2,13,11,9,14,3,4] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step354607 : Forces 13 101 14 [1,5,12,0,8,2,13,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step406703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354608 : Forces 13 101 14 [1,5,12,0,8,2,0,11,9,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264640 : Forces 13 101 13 [1,5,12,0,8,2,0,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step354605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354606⟩, True.intro⟩, True.intro⟩, step354607⟩, True.intro⟩, True.intro⟩, step354608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264641 : Forces 13 101 13 [1,5,0,12,8,2,0,11,9,0,3,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step354609 : Forces 13 101 14 [1,5,0,0,8,2,12,11,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step433296 : Forces 13 101 16 [1,5,13,0,8,2,12,11,9,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433297 : Forces 13 101 16 [1,5,13,15,8,2,12,11,9,0,3,4] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step433298 : Forces 13 101 16 [1,5,13,0,8,2,12,11,9,15,3,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step406706 : Forces 13 101 15 [1,5,13,0,8,2,12,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step433296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354610 : Forces 13 101 14 [1,5,13,0,8,2,12,11,9,0,3,4] [] Required := by
  refine advance 5 7 ?_ step406706
  decide +kernel

theorem step354611 : Forces 13 101 14 [1,5,0,13,8,2,12,11,9,0,3,4] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step354612 : Forces 13 101 14 [1,5,0,0,8,2,12,11,9,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step264642 : Forces 13 101 13 [1,5,0,0,8,2,12,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step354609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354610⟩, step354611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354613 : Forces 13 101 14 [1,5,0,0,8,2,0,11,9,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354614 : Forces 13 101 14 [1,5,13,0,8,2,0,11,9,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step354615 : Forces 13 101 14 [1,5,0,13,8,2,0,11,9,12,3,4] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step354616 : Forces 13 101 14 [1,5,0,0,8,2,13,11,9,12,3,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step264643 : Forces 13 101 13 [1,5,0,0,8,2,0,11,9,12,3,4] [] Required := by
  refine splitGap ?_ step354613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354614⟩, step354615⟩, True.intro⟩, True.intro⟩, step354616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176776 : Forces 13 101 12 [1,5,0,0,8,2,0,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step264639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264640⟩, step264641⟩, True.intro⟩, True.intro⟩, step264642⟩, True.intro⟩, True.intro⟩, step264643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176777 : Forces 13 101 12 [1,5,0,0,8,2,0,0,9,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step109943 : Forces 13 101 11 [1,5,0,0,8,2,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step176772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176773⟩, step176774⟩, True.intro⟩, True.intro⟩, step176775⟩, step176776⟩, True.intro⟩, step176777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57695 : Forces 13 101 10 [1,5,0,0,8,2,0,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step109943
  decide +kernel

theorem step57696 : Forces 13 101 10 [1,5,0,0,8,2,0,0,0,9,3,4] [] Required := by
  refine priced 1 [(1,p 0x4d11ce71218c6)] ?_
  decide +kernel

theorem step26369 : Forces 13 101 9 [1,5,0,0,8,2,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step57690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57691⟩, step57692⟩, True.intro⟩, True.intro⟩, step57693⟩, step57694⟩, step57695⟩, step57696⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
