import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62901 : Forces 13 101 10 [1,3,0,0,8,0,0,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step116463 : Forces 13 101 11 [1,3,9,0,8,0,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step116464 : Forces 13 101 11 [1,3,9,10,8,0,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step185717 : Forces 13 101 12 [1,3,9,0,8,10,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step185718 : Forces 13 101 12 [1,3,9,11,8,10,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185719 : Forces 13 101 12 [1,3,9,0,8,10,11,6,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5c94a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step185720 : Forces 13 101 12 [1,3,9,0,8,10,0,6,11,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a50739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step185721 : Forces 13 101 12 [1,3,9,0,8,10,0,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116465 : Forces 13 101 11 [1,3,9,0,8,10,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185718⟩, True.intro⟩, True.intro⟩, step185719⟩, True.intro⟩, step185720⟩, step185721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116466 : Forces 13 101 11 [1,3,9,0,8,0,10,6,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb9294863182108),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step116467 : Forces 13 101 11 [1,3,9,0,8,0,0,6,10,0,2,5] [] Required := by
  refine priced 9999 [(714,p 0x19314916a41344731468a41852082902),(2143,p 0x16a5113463142108),(1429,p 0x3c63182108)] ?_
  decide +kernel

theorem step116468 : Forces 13 101 11 [1,3,9,0,8,0,0,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62902 : Forces 13 101 10 [1,3,9,0,8,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116464⟩, True.intro⟩, step116465⟩, step116466⟩, True.intro⟩, step116467⟩, step116468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116469 : Forces 13 101 11 [1,3,0,9,8,0,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step116470 : Forces 13 101 11 [1,3,10,9,8,0,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step185722 : Forces 13 101 12 [1,3,0,9,8,10,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step185723 : Forces 13 101 12 [1,3,11,9,8,10,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185724 : Forces 13 101 12 [1,3,0,9,8,10,11,6,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step185725 : Forces 13 101 12 [1,3,0,9,8,10,0,6,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step185726 : Forces 13 101 12 [1,3,0,9,8,10,0,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116471 : Forces 13 101 11 [1,3,0,9,8,10,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185724⟩, True.intro⟩, step185725⟩, step185726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185727 : Forces 13 101 12 [1,3,0,9,8,0,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185728 : Forces 13 101 12 [1,3,11,9,8,0,10,6,0,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step274039 : Forces 13 101 13 [1,3,0,9,8,11,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274040 : Forces 13 101 13 [1,3,12,9,8,11,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step274041 : Forces 13 101 13 [1,3,0,9,8,11,10,6,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274042 : Forces 13 101 13 [1,3,0,9,8,11,10,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185729 : Forces 13 101 12 [1,3,0,9,8,11,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274041⟩, step274042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185730 : Forces 13 101 12 [1,3,0,9,8,0,10,6,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step274043 : Forces 13 101 13 [1,3,0,9,8,0,10,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step274044 : Forces 13 101 13 [1,3,12,9,8,0,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step409708 : Forces 13 101 15 [1,3,0,9,8,12,10,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409709 : Forces 13 101 15 [1,3,14,9,8,12,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409710 : Forces 13 101 15 [1,3,0,9,8,12,10,6,14,11,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step360549 : Forces 13 101 14 [1,3,0,9,8,12,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step409708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274045 : Forces 13 101 13 [1,3,0,9,8,12,10,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360549
  decide +kernel

theorem step274046 : Forces 13 101 13 [1,3,0,9,8,0,10,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185731 : Forces 13 101 12 [1,3,0,9,8,0,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step274043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274044⟩, True.intro⟩, True.intro⟩, step274045⟩, True.intro⟩, True.intro⟩, step274046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116472 : Forces 13 101 11 [1,3,0,9,8,0,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185728⟩, True.intro⟩, True.intro⟩, step185729⟩, True.intro⟩, True.intro⟩, step185730⟩, step185731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185732 : Forces 13 101 12 [1,3,0,9,8,0,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step185733 : Forces 13 101 12 [1,3,11,9,8,0,0,6,10,0,2,5] [] Required := by
  refine priced 6 [(1,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step274047 : Forces 13 101 13 [1,3,0,9,8,11,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274048 : Forces 13 101 13 [1,3,12,9,8,11,0,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274049 : Forces 13 101 13 [1,3,0,9,8,11,12,6,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274050 : Forces 13 101 13 [1,3,0,9,8,11,0,6,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185734 : Forces 13 101 12 [1,3,0,9,8,11,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274049⟩, True.intro⟩, True.intro⟩, step274050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185735 : Forces 13 101 12 [1,3,0,9,8,0,11,6,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step185736 : Forces 13 101 12 [1,3,0,9,8,0,0,6,10,11,2,5] [] Required := by
  refine priced 10003 [(1429,p 0x1344731431882c418820c2),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step116473 : Forces 13 101 11 [1,3,0,9,8,0,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185733⟩, True.intro⟩, True.intro⟩, step185734⟩, step185735⟩, True.intro⟩, True.intro⟩, step185736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116474 : Forces 13 101 11 [1,3,0,9,8,0,0,6,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step62903 : Forces 13 101 10 [1,3,0,9,8,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116470⟩, True.intro⟩, True.intro⟩, step116471⟩, step116472⟩, True.intro⟩, step116473⟩, step116474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116475 : Forces 13 101 11 [1,3,0,0,8,9,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step185737 : Forces 13 101 12 [1,3,10,0,8,9,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step185738 : Forces 13 101 12 [1,3,10,11,8,9,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185739 : Forces 13 101 12 [1,3,10,0,8,9,11,6,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185740 : Forces 13 101 12 [1,3,10,0,8,9,0,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185741 : Forces 13 101 12 [1,3,10,0,8,9,0,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116476 : Forces 13 101 11 [1,3,10,0,8,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185738⟩, True.intro⟩, True.intro⟩, step185739⟩, True.intro⟩, step185740⟩, step185741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185742 : Forces 13 101 12 [1,3,0,10,8,9,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step185743 : Forces 13 101 12 [1,3,11,10,8,9,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185744 : Forces 13 101 12 [1,3,0,10,8,9,11,6,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185745 : Forces 13 101 12 [1,3,0,10,8,9,0,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185746 : Forces 13 101 12 [1,3,0,10,8,9,0,6,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116477 : Forces 13 101 11 [1,3,0,10,8,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185744⟩, True.intro⟩, step185745⟩, step185746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185747 : Forces 13 101 12 [1,3,0,0,8,9,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step274051 : Forces 13 101 13 [1,3,11,0,8,9,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step274052 : Forces 13 101 13 [1,3,11,12,8,9,10,6,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step360550 : Forces 13 101 14 [1,3,11,0,8,9,10,6,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360551 : Forces 13 101 14 [1,3,11,13,8,9,10,6,12,0,2,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step360552 : Forces 13 101 14 [1,3,11,0,8,9,10,6,12,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step274053 : Forces 13 101 13 [1,3,11,0,8,9,10,6,12,0,2,5] [] Required := by
  refine splitGap ?_ step360550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274054 : Forces 13 101 13 [1,3,11,0,8,9,10,6,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185748 : Forces 13 101 12 [1,3,11,0,8,9,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274053⟩, step274054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185749 : Forces 13 101 12 [1,3,0,11,8,9,10,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step185750 : Forces 13 101 12 [1,3,0,0,8,9,10,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step274055 : Forces 13 101 13 [1,3,0,0,8,9,10,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step274056 : Forces 13 101 13 [1,3,12,0,8,9,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step409711 : Forces 13 101 15 [1,3,0,12,8,9,10,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409712 : Forces 13 101 15 [1,3,14,12,8,9,10,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409713 : Forces 13 101 15 [1,3,0,12,8,9,10,6,14,11,2,5] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step360553 : Forces 13 101 14 [1,3,0,12,8,9,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step409711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274057 : Forces 13 101 13 [1,3,0,12,8,9,10,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360553
  decide +kernel

theorem step274058 : Forces 13 101 13 [1,3,0,0,8,9,10,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185751 : Forces 13 101 12 [1,3,0,0,8,9,10,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step274055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274056⟩, step274057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116478 : Forces 13 101 11 [1,3,0,0,8,9,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185748⟩, step185749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185750⟩, step185751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185752 : Forces 13 101 12 [1,3,0,0,8,9,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step274059 : Forces 13 101 13 [1,3,11,0,8,9,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step274060 : Forces 13 101 13 [1,3,11,12,8,9,0,6,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step360554 : Forces 13 101 14 [1,3,11,0,8,9,12,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360555 : Forces 13 101 14 [1,3,11,13,8,9,12,6,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step360556 : Forces 13 101 14 [1,3,11,0,8,9,12,6,10,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step274061 : Forces 13 101 13 [1,3,11,0,8,9,12,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274062 : Forces 13 101 13 [1,3,11,0,8,9,0,6,10,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185753 : Forces 13 101 12 [1,3,11,0,8,9,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274060⟩, True.intro⟩, True.intro⟩, step274061⟩, True.intro⟩, True.intro⟩, step274062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274063 : Forces 13 101 13 [1,3,0,11,8,9,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274064 : Forces 13 101 13 [1,3,12,11,8,9,0,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274065 : Forces 13 101 13 [1,3,0,11,8,9,12,6,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274066 : Forces 13 101 13 [1,3,0,11,8,9,0,6,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185754 : Forces 13 101 12 [1,3,0,11,8,9,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274065⟩, True.intro⟩, True.intro⟩, step274066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185755 : Forces 13 101 12 [1,3,0,0,8,9,11,6,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185756 : Forces 13 101 12 [1,3,0,0,8,9,0,6,10,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step116479 : Forces 13 101 11 [1,3,0,0,8,9,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185753⟩, step185754⟩, True.intro⟩, True.intro⟩, step185755⟩, True.intro⟩, True.intro⟩, step185756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116480 : Forces 13 101 11 [1,3,0,0,8,9,0,6,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step62904 : Forces 13 101 10 [1,3,0,0,8,9,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116476⟩, step116477⟩, True.intro⟩, True.intro⟩, step116478⟩, True.intro⟩, step116479⟩, step116480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116481 : Forces 13 101 11 [1,3,0,0,8,0,9,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step185757 : Forces 13 101 12 [1,3,10,0,8,0,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step274067 : Forces 13 101 13 [1,3,10,11,8,0,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step274068 : Forces 13 101 13 [1,3,10,11,8,12,9,6,0,0,2,5] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step274069 : Forces 13 101 13 [1,3,10,11,8,0,9,6,12,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb528318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step274070 : Forces 13 101 13 [1,3,10,11,8,0,9,6,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185758 : Forces 13 101 12 [1,3,10,11,8,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274068⟩, True.intro⟩, True.intro⟩, step274069⟩, step274070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274071 : Forces 13 101 13 [1,3,10,0,8,11,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step274072 : Forces 13 101 13 [1,3,10,12,8,11,9,6,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step274073 : Forces 13 101 13 [1,3,10,0,8,11,9,6,12,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step274074 : Forces 13 101 13 [1,3,10,0,8,11,9,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185759 : Forces 13 101 12 [1,3,10,0,8,11,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274073⟩, step274074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185760 : Forces 13 101 12 [1,3,10,0,8,0,9,6,11,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a5063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step185761 : Forces 13 101 12 [1,3,10,0,8,0,9,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116482 : Forces 13 101 11 [1,3,10,0,8,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185758⟩, True.intro⟩, step185759⟩, True.intro⟩, True.intro⟩, step185760⟩, step185761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185762 : Forces 13 101 12 [1,3,0,10,8,0,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185763 : Forces 13 101 12 [1,3,11,10,8,0,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step274075 : Forces 13 101 13 [1,3,0,10,8,11,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274076 : Forces 13 101 13 [1,3,12,10,8,11,9,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step274077 : Forces 13 101 13 [1,3,0,10,8,11,9,6,12,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step274078 : Forces 13 101 13 [1,3,0,10,8,11,9,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185764 : Forces 13 101 12 [1,3,0,10,8,11,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274077⟩, step274078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274079 : Forces 13 101 13 [1,3,0,10,8,0,9,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274080 : Forces 13 101 13 [1,3,12,10,8,0,9,6,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step360557 : Forces 13 101 14 [1,3,0,10,8,12,9,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360558 : Forces 13 101 14 [1,3,13,10,8,12,9,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360559 : Forces 13 101 14 [1,3,0,10,8,12,9,6,11,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274081 : Forces 13 101 13 [1,3,0,10,8,12,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274082 : Forces 13 101 13 [1,3,0,10,8,0,9,6,11,12,2,5] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step185765 : Forces 13 101 12 [1,3,0,10,8,0,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step274079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274080⟩, True.intro⟩, True.intro⟩, step274081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185766 : Forces 13 101 12 [1,3,0,10,8,0,9,6,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116483 : Forces 13 101 11 [1,3,0,10,8,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185763⟩, True.intro⟩, True.intro⟩, step185764⟩, True.intro⟩, True.intro⟩, step185765⟩, step185766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185767 : Forces 13 101 12 [1,3,0,0,8,10,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185768 : Forces 13 101 12 [1,3,11,0,8,10,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step185769 : Forces 13 101 12 [1,3,0,11,8,10,9,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step274083 : Forces 13 101 13 [1,3,0,0,8,10,9,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274084 : Forces 13 101 13 [1,3,12,0,8,10,9,6,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360560 : Forces 13 101 14 [1,3,0,12,8,10,9,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360561 : Forces 13 101 14 [1,3,13,12,8,10,9,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360562 : Forces 13 101 14 [1,3,0,12,8,10,9,6,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274085 : Forces 13 101 13 [1,3,0,12,8,10,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274086 : Forces 13 101 13 [1,3,0,0,8,10,9,6,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185770 : Forces 13 101 12 [1,3,0,0,8,10,9,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step274083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274084⟩, step274085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185771 : Forces 13 101 12 [1,3,0,0,8,10,9,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116484 : Forces 13 101 11 [1,3,0,0,8,10,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185768⟩, step185769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185770⟩, step185771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185772 : Forces 13 101 12 [1,3,0,0,8,0,9,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185773 : Forces 13 101 12 [1,3,11,0,8,0,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step274087 : Forces 13 101 13 [1,3,0,11,8,0,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274088 : Forces 13 101 13 [1,3,12,11,8,0,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360563 : Forces 13 101 14 [1,3,0,11,8,12,9,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360564 : Forces 13 101 14 [1,3,13,11,8,12,9,6,10,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360565 : Forces 13 101 14 [1,3,0,11,8,12,9,6,10,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274089 : Forces 13 101 13 [1,3,0,11,8,12,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274090 : Forces 13 101 13 [1,3,0,11,8,0,9,6,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185774 : Forces 13 101 12 [1,3,0,11,8,0,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274088⟩, True.intro⟩, True.intro⟩, step274089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274091 : Forces 13 101 13 [1,3,0,0,8,11,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274092 : Forces 13 101 13 [1,3,12,0,8,11,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274093 : Forces 13 101 13 [1,3,0,12,8,11,9,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step274094 : Forces 13 101 13 [1,3,0,0,8,11,9,6,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185775 : Forces 13 101 12 [1,3,0,0,8,11,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274092⟩, step274093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185776 : Forces 13 101 12 [1,3,0,0,8,0,9,6,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116485 : Forces 13 101 11 [1,3,0,0,8,0,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185773⟩, step185774⟩, True.intro⟩, step185775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185777 : Forces 13 101 12 [1,3,0,0,8,0,9,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step185778 : Forces 13 101 12 [1,3,11,0,8,0,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step360566 : Forces 13 101 14 [1,3,0,11,8,0,9,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360567 : Forces 13 101 14 [1,3,13,11,8,0,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409714 : Forces 13 101 15 [1,3,0,11,8,13,9,6,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409715 : Forces 13 101 15 [1,3,14,11,8,13,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409716 : Forces 13 101 15 [1,3,0,11,8,13,9,6,14,10,2,5] [] Required := by
  refine collision 3 6 7 11 32 ?_
  decide +kernel

theorem step360568 : Forces 13 101 14 [1,3,0,11,8,13,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step409714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360569 : Forces 13 101 14 [1,3,0,11,8,0,9,6,13,10,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step274095 : Forces 13 101 13 [1,3,0,11,8,0,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360567⟩, True.intro⟩, True.intro⟩, step360568⟩, True.intro⟩, True.intro⟩, step360569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185779 : Forces 13 101 12 [1,3,0,11,8,0,9,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274095
  decide +kernel

theorem step360570 : Forces 13 101 14 [1,3,0,0,8,11,9,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step360571 : Forces 13 101 14 [1,3,13,0,8,11,9,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step409717 : Forces 13 101 15 [1,3,0,13,8,11,9,6,0,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409718 : Forces 13 101 15 [1,3,14,13,8,11,9,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409719 : Forces 13 101 15 [1,3,0,13,8,11,9,6,14,10,2,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step360572 : Forces 13 101 14 [1,3,0,13,8,11,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step409717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360573 : Forces 13 101 14 [1,3,0,0,8,11,9,6,13,10,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step274096 : Forces 13 101 13 [1,3,0,0,8,11,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360571⟩, step360572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185780 : Forces 13 101 12 [1,3,0,0,8,11,9,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274096
  decide +kernel

theorem step185781 : Forces 13 101 12 [1,3,0,0,8,0,9,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step116486 : Forces 13 101 11 [1,3,0,0,8,0,9,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step185777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185778⟩, step185779⟩, True.intro⟩, step185780⟩, True.intro⟩, True.intro⟩, step185781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62905 : Forces 13 101 10 [1,3,0,0,8,0,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116482⟩, step116483⟩, True.intro⟩, step116484⟩, True.intro⟩, True.intro⟩, step116485⟩, step116486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116487 : Forces 13 101 11 [1,3,0,0,8,0,0,6,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step185782 : Forces 13 101 12 [1,3,10,0,8,0,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step185783 : Forces 13 101 12 [1,3,10,11,8,0,0,6,9,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x19314916a4134473143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step274097 : Forces 13 101 13 [1,3,10,0,8,11,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step274098 : Forces 13 101 13 [1,3,10,12,8,11,0,6,9,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939839ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step274099 : Forces 13 101 13 [1,3,10,0,8,11,12,6,9,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step274100 : Forces 13 101 13 [1,3,10,0,8,11,0,6,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185784 : Forces 13 101 12 [1,3,10,0,8,11,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274098⟩, True.intro⟩, True.intro⟩, step274099⟩, True.intro⟩, True.intro⟩, step274100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185785 : Forces 13 101 12 [1,3,10,0,8,0,11,6,9,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a5063182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step185786 : Forces 13 101 12 [1,3,10,0,8,0,0,6,9,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116488 : Forces 13 101 11 [1,3,10,0,8,0,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185783⟩, True.intro⟩, step185784⟩, step185785⟩, True.intro⟩, True.intro⟩, step185786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185787 : Forces 13 101 12 [1,3,0,10,8,0,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step185788 : Forces 13 101 12 [1,3,11,10,8,0,0,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274101 : Forces 13 101 13 [1,3,0,10,8,11,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274102 : Forces 13 101 13 [1,3,12,10,8,11,0,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274103 : Forces 13 101 13 [1,3,0,10,8,11,12,6,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step274104 : Forces 13 101 13 [1,3,0,10,8,11,0,6,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185789 : Forces 13 101 12 [1,3,0,10,8,11,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274103⟩, True.intro⟩, True.intro⟩, step274104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274105 : Forces 13 101 13 [1,3,0,10,8,0,11,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274106 : Forces 13 101 13 [1,3,12,10,8,0,11,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360574 : Forces 13 101 14 [1,3,0,10,8,12,11,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360575 : Forces 13 101 14 [1,3,13,10,8,12,11,6,9,0,2,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step360576 : Forces 13 101 14 [1,3,0,10,8,12,11,6,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274107 : Forces 13 101 13 [1,3,0,10,8,12,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274108 : Forces 13 101 13 [1,3,0,10,8,0,11,6,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step185790 : Forces 13 101 12 [1,3,0,10,8,0,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274106⟩, True.intro⟩, True.intro⟩, step274107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185791 : Forces 13 101 12 [1,3,0,10,8,0,0,6,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116489 : Forces 13 101 11 [1,3,0,10,8,0,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185788⟩, True.intro⟩, True.intro⟩, step185789⟩, step185790⟩, True.intro⟩, True.intro⟩, step185791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185792 : Forces 13 101 12 [1,3,0,0,8,10,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step185793 : Forces 13 101 12 [1,3,11,0,8,10,0,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274109 : Forces 13 101 13 [1,3,0,11,8,10,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274110 : Forces 13 101 13 [1,3,12,11,8,10,0,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274111 : Forces 13 101 13 [1,3,0,11,8,10,12,6,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step274112 : Forces 13 101 13 [1,3,0,11,8,10,0,6,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185794 : Forces 13 101 12 [1,3,0,11,8,10,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274111⟩, True.intro⟩, True.intro⟩, step274112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274113 : Forces 13 101 13 [1,3,0,0,8,10,11,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274114 : Forces 13 101 13 [1,3,12,0,8,10,11,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360577 : Forces 13 101 14 [1,3,0,12,8,10,11,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360578 : Forces 13 101 14 [1,3,13,12,8,10,11,6,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360579 : Forces 13 101 14 [1,3,0,12,8,10,11,6,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274115 : Forces 13 101 13 [1,3,0,12,8,10,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274116 : Forces 13 101 13 [1,3,0,0,8,10,11,6,9,12,2,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step185795 : Forces 13 101 12 [1,3,0,0,8,10,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274114⟩, step274115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185796 : Forces 13 101 12 [1,3,0,0,8,10,0,6,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116490 : Forces 13 101 11 [1,3,0,0,8,10,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185793⟩, step185794⟩, True.intro⟩, True.intro⟩, step185795⟩, True.intro⟩, True.intro⟩, step185796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185797 : Forces 13 101 12 [1,3,0,0,8,0,10,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185798 : Forces 13 101 12 [1,3,11,0,8,0,10,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274117 : Forces 13 101 13 [1,3,0,11,8,0,10,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step274118 : Forces 13 101 13 [1,3,12,11,8,0,10,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360580 : Forces 13 101 14 [1,3,0,11,8,12,10,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360581 : Forces 13 101 14 [1,3,13,11,8,12,10,6,9,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360582 : Forces 13 101 14 [1,3,0,11,8,12,10,6,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274119 : Forces 13 101 13 [1,3,0,11,8,12,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274120 : Forces 13 101 13 [1,3,0,11,8,0,10,6,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185799 : Forces 13 101 12 [1,3,0,11,8,0,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274118⟩, True.intro⟩, True.intro⟩, step274119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274121 : Forces 13 101 13 [1,3,0,0,8,11,10,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274122 : Forces 13 101 13 [1,3,12,0,8,11,10,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360583 : Forces 13 101 14 [1,3,0,12,8,11,10,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360584 : Forces 13 101 14 [1,3,13,12,8,11,10,6,9,0,2,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step360585 : Forces 13 101 14 [1,3,0,12,8,11,10,6,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step274123 : Forces 13 101 13 [1,3,0,12,8,11,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274124 : Forces 13 101 13 [1,3,0,0,8,11,10,6,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185800 : Forces 13 101 12 [1,3,0,0,8,11,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274122⟩, step274123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185801 : Forces 13 101 12 [1,3,0,0,8,0,10,6,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116491 : Forces 13 101 11 [1,3,0,0,8,0,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185798⟩, step185799⟩, True.intro⟩, step185800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116492 : Forces 13 101 11 [1,3,0,0,8,0,0,6,9,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62906 : Forces 13 101 10 [1,3,0,0,8,0,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step116487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116488⟩, step116489⟩, True.intro⟩, step116490⟩, step116491⟩, True.intro⟩, True.intro⟩, step116492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116493 : Forces 13 101 11 [1,3,0,0,8,0,0,6,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step116494 : Forces 13 101 11 [1,3,10,0,8,0,0,6,0,9,2,5] [] Required := by
  refine priced 10003 [(667,p 0xc98941344731468a41852082902),(2000,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step274125 : Forces 13 101 13 [1,3,0,10,8,0,0,6,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step274126 : Forces 13 101 13 [1,3,12,10,8,0,0,6,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360586 : Forces 13 101 14 [1,3,0,10,8,12,0,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360587 : Forces 13 101 14 [1,3,13,10,8,12,0,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409720 : Forces 13 101 15 [1,3,0,10,8,12,13,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409721 : Forces 13 101 15 [1,3,14,10,8,12,13,6,0,9,2,5] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step409722 : Forces 13 101 15 [1,3,0,10,8,12,13,6,14,9,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step360588 : Forces 13 101 14 [1,3,0,10,8,12,13,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step409720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360589 : Forces 13 101 14 [1,3,0,10,8,12,0,6,13,9,2,5] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step274127 : Forces 13 101 13 [1,3,0,10,8,12,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step360586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360588⟩, True.intro⟩, step360589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274128 : Forces 13 101 13 [1,3,0,10,8,0,12,6,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step274129 : Forces 13 101 13 [1,3,0,10,8,0,0,6,12,9,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step185802 : Forces 13 101 12 [1,3,0,10,8,0,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step274125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274126⟩, True.intro⟩, True.intro⟩, step274127⟩, step274128⟩, True.intro⟩, step274129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116495 : Forces 13 101 11 [1,3,0,10,8,0,0,6,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185802
  decide +kernel

theorem step274130 : Forces 13 101 13 [1,3,0,0,8,10,0,6,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step274131 : Forces 13 101 13 [1,3,12,0,8,10,0,6,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step360590 : Forces 13 101 14 [1,3,0,12,8,10,0,6,0,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360591 : Forces 13 101 14 [1,3,13,12,8,10,0,6,0,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step409723 : Forces 13 101 15 [1,3,0,12,8,10,13,6,0,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409724 : Forces 13 101 15 [1,3,14,12,8,10,13,6,0,9,2,5] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step409725 : Forces 13 101 15 [1,3,0,12,8,10,13,6,14,9,2,5] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step360592 : Forces 13 101 14 [1,3,0,12,8,10,13,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step409723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360593 : Forces 13 101 14 [1,3,0,12,8,10,0,6,13,9,2,5] [] Required := by
  refine collision 3 6 7 11 30 ?_
  decide +kernel

theorem step274132 : Forces 13 101 13 [1,3,0,12,8,10,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step360590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360592⟩, True.intro⟩, step360593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274133 : Forces 13 101 13 [1,3,0,0,8,10,12,6,0,9,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step274134 : Forces 13 101 13 [1,3,0,0,8,10,0,6,12,9,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step185803 : Forces 13 101 12 [1,3,0,0,8,10,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step274130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274131⟩, step274132⟩, True.intro⟩, True.intro⟩, step274133⟩, True.intro⟩, step274134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116496 : Forces 13 101 11 [1,3,0,0,8,10,0,6,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185803
  decide +kernel

theorem step116497 : Forces 13 101 11 [1,3,0,0,8,0,10,6,0,9,2,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step116498 : Forces 13 101 11 [1,3,0,0,8,0,0,6,10,9,2,5] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step62907 : Forces 13 101 10 [1,3,0,0,8,0,0,6,0,9,2,5] [] Required := by
  refine splitGap ?_ step116493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116494⟩, step116495⟩, True.intro⟩, step116496⟩, step116497⟩, True.intro⟩, step116498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29527 : Forces 13 101 9 [1,3,0,0,8,0,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step62901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62902⟩, step62903⟩, True.intro⟩, step62904⟩, step62905⟩, True.intro⟩, step62906⟩, step62907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62908 : Forces 13 101 10 [1,3,0,0,0,8,0,6,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
