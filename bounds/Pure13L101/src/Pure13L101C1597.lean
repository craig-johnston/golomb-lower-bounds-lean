import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87838 : Forces 13 101 10 [1,7,0,0,4,0,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step149903 : Forces 13 101 11 [1,7,9,0,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step228729 : Forces 13 101 12 [1,7,9,10,4,0,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step228730 : Forces 13 101 12 [1,7,9,10,4,11,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step228731 : Forces 13 101 12 [1,7,9,10,4,0,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step228732 : Forces 13 101 12 [1,7,9,10,4,0,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step228733 : Forces 13 101 12 [1,7,9,10,4,0,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149904 : Forces 13 101 11 [1,7,9,10,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228730⟩, step228731⟩, True.intro⟩, step228732⟩, step228733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228734 : Forces 13 101 12 [1,7,9,0,4,10,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step228735 : Forces 13 101 12 [1,7,9,11,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step228736 : Forces 13 101 12 [1,7,9,0,4,10,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step228737 : Forces 13 101 12 [1,7,9,0,4,10,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step228738 : Forces 13 101 12 [1,7,9,0,4,10,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149905 : Forces 13 101 11 [1,7,9,0,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228735⟩, True.intro⟩, True.intro⟩, step228736⟩, True.intro⟩, step228737⟩, step228738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149906 : Forces 13 101 11 [1,7,9,0,4,0,10,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step149907 : Forces 13 101 11 [1,7,9,0,4,0,0,6,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step149908 : Forces 13 101 11 [1,7,9,0,4,0,0,6,0,10,3,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step87839 : Forces 13 101 10 [1,7,9,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149904⟩, True.intro⟩, step149905⟩, step149906⟩, True.intro⟩, step149907⟩, step149908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149909 : Forces 13 101 11 [1,7,0,9,4,0,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step228739 : Forces 13 101 12 [1,7,10,9,4,0,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step228740 : Forces 13 101 12 [1,7,10,9,4,11,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step228741 : Forces 13 101 12 [1,7,10,9,4,0,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228742 : Forces 13 101 12 [1,7,10,9,4,0,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step228743 : Forces 13 101 12 [1,7,10,9,4,0,0,6,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step149910 : Forces 13 101 11 [1,7,10,9,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228740⟩, step228741⟩, True.intro⟩, step228742⟩, step228743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228744 : Forces 13 101 12 [1,7,0,9,4,10,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step228745 : Forces 13 101 12 [1,7,11,9,4,10,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step322327 : Forces 13 101 13 [1,7,0,9,4,10,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322328 : Forces 13 101 13 [1,7,12,9,4,10,11,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step322329 : Forces 13 101 13 [1,7,0,9,4,10,11,6,12,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322330 : Forces 13 101 13 [1,7,0,9,4,10,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228746 : Forces 13 101 12 [1,7,0,9,4,10,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322329⟩, step322330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322331 : Forces 13 101 13 [1,7,0,9,4,10,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322332 : Forces 13 101 13 [1,7,12,9,4,10,0,6,11,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520990730839439c8)] ?_
  decide +kernel

theorem step322333 : Forces 13 101 13 [1,7,0,9,4,10,12,6,11,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322334 : Forces 13 101 13 [1,7,0,9,4,10,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228747 : Forces 13 101 12 [1,7,0,9,4,10,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322333⟩, True.intro⟩, True.intro⟩, step322334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228748 : Forces 13 101 12 [1,7,0,9,4,10,0,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149911 : Forces 13 101 11 [1,7,0,9,4,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228746⟩, True.intro⟩, step228747⟩, step228748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228749 : Forces 13 101 12 [1,7,0,9,4,0,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step322335 : Forces 13 101 13 [1,7,11,9,4,0,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322336 : Forces 13 101 13 [1,7,11,9,4,12,10,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step322337 : Forces 13 101 13 [1,7,11,9,4,0,10,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step425877 : Forces 13 101 15 [1,7,11,9,4,0,10,6,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step425878 : Forces 13 101 15 [1,7,11,9,4,14,10,6,0,12,3,2] [] Required := by
  refine collision 2 5 5 7 24 ?_
  decide +kernel

theorem step425879 : Forces 13 101 15 [1,7,11,9,4,0,10,6,14,12,3,2] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step389926 : Forces 13 101 14 [1,7,11,9,4,0,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step425877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425878⟩, True.intro⟩, True.intro⟩, step425879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322338 : Forces 13 101 13 [1,7,11,9,4,0,10,6,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step389926
  decide +kernel

theorem step228750 : Forces 13 101 12 [1,7,11,9,4,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322336⟩, True.intro⟩, True.intro⟩, step322337⟩, step322338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322339 : Forces 13 101 13 [1,7,0,9,4,11,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322340 : Forces 13 101 13 [1,7,12,9,4,11,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step322341 : Forces 13 101 13 [1,7,0,9,4,11,10,6,12,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322342 : Forces 13 101 13 [1,7,0,9,4,11,10,6,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228751 : Forces 13 101 12 [1,7,0,9,4,11,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322341⟩, step322342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322343 : Forces 13 101 13 [1,7,0,9,4,0,10,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step425880 : Forces 13 101 15 [1,7,12,9,4,0,10,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step425881 : Forces 13 101 15 [1,7,12,9,4,14,10,6,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step425882 : Forces 13 101 15 [1,7,12,9,4,0,10,6,11,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step389927 : Forces 13 101 14 [1,7,12,9,4,0,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step425880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322344 : Forces 13 101 13 [1,7,12,9,4,0,10,6,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389927
  decide +kernel

theorem step322345 : Forces 13 101 13 [1,7,0,9,4,12,10,6,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step322346 : Forces 13 101 13 [1,7,0,9,4,0,10,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228752 : Forces 13 101 12 [1,7,0,9,4,0,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322344⟩, True.intro⟩, True.intro⟩, step322345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228753 : Forces 13 101 12 [1,7,0,9,4,0,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149912 : Forces 13 101 11 [1,7,0,9,4,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228750⟩, True.intro⟩, True.intro⟩, step228751⟩, True.intro⟩, True.intro⟩, step228752⟩, step228753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228754 : Forces 13 101 12 [1,7,0,9,4,0,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step322347 : Forces 13 101 13 [1,7,11,9,4,0,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step322348 : Forces 13 101 13 [1,7,11,9,4,12,0,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322349 : Forces 13 101 13 [1,7,11,9,4,0,12,6,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step322350 : Forces 13 101 13 [1,7,11,9,4,0,0,6,10,12,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step228755 : Forces 13 101 12 [1,7,11,9,4,0,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322348⟩, step322349⟩, True.intro⟩, True.intro⟩, step322350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322351 : Forces 13 101 13 [1,7,0,9,4,11,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322352 : Forces 13 101 13 [1,7,12,9,4,11,0,6,10,0,3,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520990730839439c8)] ?_
  decide +kernel

theorem step322353 : Forces 13 101 13 [1,7,0,9,4,11,12,6,10,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322354 : Forces 13 101 13 [1,7,0,9,4,11,0,6,10,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228756 : Forces 13 101 12 [1,7,0,9,4,11,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322353⟩, True.intro⟩, True.intro⟩, step322354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322355 : Forces 13 101 13 [1,7,0,9,4,0,11,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step425883 : Forces 13 101 15 [1,7,12,9,4,0,11,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step425884 : Forces 13 101 15 [1,7,12,9,4,14,11,6,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step425885 : Forces 13 101 15 [1,7,12,9,4,0,11,6,10,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step389928 : Forces 13 101 14 [1,7,12,9,4,0,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step425883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322356 : Forces 13 101 13 [1,7,12,9,4,0,11,6,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389928
  decide +kernel

theorem step322357 : Forces 13 101 13 [1,7,0,9,4,12,11,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322358 : Forces 13 101 13 [1,7,0,9,4,0,11,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228757 : Forces 13 101 12 [1,7,0,9,4,0,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322356⟩, True.intro⟩, True.intro⟩, step322357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228758 : Forces 13 101 12 [1,7,0,9,4,0,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149913 : Forces 13 101 11 [1,7,0,9,4,0,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step228754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228755⟩, True.intro⟩, True.intro⟩, step228756⟩, step228757⟩, True.intro⟩, True.intro⟩, step228758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149914 : Forces 13 101 11 [1,7,0,9,4,0,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step87840 : Forces 13 101 10 [1,7,0,9,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149910⟩, True.intro⟩, True.intro⟩, step149911⟩, step149912⟩, True.intro⟩, step149913⟩, step149914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149915 : Forces 13 101 11 [1,7,0,0,4,9,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step228759 : Forces 13 101 12 [1,7,10,0,4,9,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step228760 : Forces 13 101 12 [1,7,10,11,4,9,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step228761 : Forces 13 101 12 [1,7,10,0,4,9,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228762 : Forces 13 101 12 [1,7,10,0,4,9,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step322359 : Forces 13 101 13 [1,7,10,0,4,9,0,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step322360 : Forces 13 101 13 [1,7,10,12,4,9,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step322361 : Forces 13 101 13 [1,7,10,0,4,9,12,6,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step322362 : Forces 13 101 13 [1,7,10,0,4,9,0,6,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step228763 : Forces 13 101 12 [1,7,10,0,4,9,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step322359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322360⟩, True.intro⟩, True.intro⟩, step322361⟩, True.intro⟩, step322362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149916 : Forces 13 101 11 [1,7,10,0,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228760⟩, True.intro⟩, True.intro⟩, step228761⟩, True.intro⟩, step228762⟩, step228763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228764 : Forces 13 101 12 [1,7,0,10,4,9,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step228765 : Forces 13 101 12 [1,7,11,10,4,9,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step322363 : Forces 13 101 13 [1,7,0,10,4,9,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322364 : Forces 13 101 13 [1,7,12,10,4,9,11,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step322365 : Forces 13 101 13 [1,7,0,10,4,9,11,6,12,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322366 : Forces 13 101 13 [1,7,0,10,4,9,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228766 : Forces 13 101 12 [1,7,0,10,4,9,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322365⟩, step322366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322367 : Forces 13 101 13 [1,7,0,10,4,9,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322368 : Forces 13 101 13 [1,7,12,10,4,9,0,6,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step322369 : Forces 13 101 13 [1,7,0,10,4,9,12,6,11,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322370 : Forces 13 101 13 [1,7,0,10,4,9,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228767 : Forces 13 101 12 [1,7,0,10,4,9,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322369⟩, True.intro⟩, True.intro⟩, step322370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228768 : Forces 13 101 12 [1,7,0,10,4,9,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149917 : Forces 13 101 11 [1,7,0,10,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228766⟩, True.intro⟩, step228767⟩, step228768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228769 : Forces 13 101 12 [1,7,0,0,4,9,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step228770 : Forces 13 101 12 [1,7,11,0,4,9,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step322371 : Forces 13 101 13 [1,7,0,11,4,9,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322372 : Forces 13 101 13 [1,7,12,11,4,9,10,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step322373 : Forces 13 101 13 [1,7,0,11,4,9,10,6,12,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322374 : Forces 13 101 13 [1,7,0,11,4,9,10,6,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228771 : Forces 13 101 12 [1,7,0,11,4,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322373⟩, step322374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322375 : Forces 13 101 13 [1,7,0,0,4,9,10,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322376 : Forces 13 101 13 [1,7,12,0,4,9,10,6,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step322377 : Forces 13 101 13 [1,7,0,12,4,9,10,6,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step322378 : Forces 13 101 13 [1,7,0,0,4,9,10,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228772 : Forces 13 101 12 [1,7,0,0,4,9,10,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322376⟩, step322377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228773 : Forces 13 101 12 [1,7,0,0,4,9,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149918 : Forces 13 101 11 [1,7,0,0,4,9,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228770⟩, step228771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228772⟩, step228773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228774 : Forces 13 101 12 [1,7,0,0,4,9,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step322379 : Forces 13 101 13 [1,7,11,0,4,9,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step322380 : Forces 13 101 13 [1,7,11,12,4,9,0,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step322381 : Forces 13 101 13 [1,7,11,0,4,9,12,6,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step425886 : Forces 13 101 15 [1,7,11,0,4,9,0,6,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step425887 : Forces 13 101 15 [1,7,11,14,4,9,0,6,10,12,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step425888 : Forces 13 101 15 [1,7,11,0,4,9,14,6,10,12,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step389929 : Forces 13 101 14 [1,7,11,0,4,9,0,6,10,12,3,2] [] Required := by
  refine splitGap ?_ step425886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425887⟩, True.intro⟩, True.intro⟩, step425888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322382 : Forces 13 101 13 [1,7,11,0,4,9,0,6,10,12,3,2] [] Required := by
  refine advance 4 6 ?_ step389929
  decide +kernel

theorem step228775 : Forces 13 101 12 [1,7,11,0,4,9,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322380⟩, True.intro⟩, True.intro⟩, step322381⟩, True.intro⟩, True.intro⟩, step322382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322383 : Forces 13 101 13 [1,7,0,11,4,9,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step322384 : Forces 13 101 13 [1,7,12,11,4,9,0,6,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step322385 : Forces 13 101 13 [1,7,0,11,4,9,12,6,10,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322386 : Forces 13 101 13 [1,7,0,11,4,9,0,6,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228776 : Forces 13 101 12 [1,7,0,11,4,9,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322385⟩, True.intro⟩, True.intro⟩, step322386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322387 : Forces 13 101 13 [1,7,0,0,4,9,11,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322388 : Forces 13 101 13 [1,7,12,0,4,9,11,6,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step322389 : Forces 13 101 13 [1,7,0,12,4,9,11,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step322390 : Forces 13 101 13 [1,7,0,0,4,9,11,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228777 : Forces 13 101 12 [1,7,0,0,4,9,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322388⟩, step322389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228778 : Forces 13 101 12 [1,7,0,0,4,9,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149919 : Forces 13 101 11 [1,7,0,0,4,9,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step228774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228775⟩, step228776⟩, True.intro⟩, True.intro⟩, step228777⟩, True.intro⟩, True.intro⟩, step228778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149920 : Forces 13 101 11 [1,7,0,0,4,9,0,6,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87841 : Forces 13 101 10 [1,7,0,0,4,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149916⟩, step149917⟩, True.intro⟩, True.intro⟩, step149918⟩, True.intro⟩, step149919⟩, step149920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149921 : Forces 13 101 11 [1,7,0,0,4,0,9,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step228779 : Forces 13 101 12 [1,7,10,0,4,0,9,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step228780 : Forces 13 101 12 [1,7,10,11,4,0,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228781 : Forces 13 101 12 [1,7,10,0,4,11,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step228782 : Forces 13 101 12 [1,7,10,0,4,0,9,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step322391 : Forces 13 101 13 [1,7,10,0,4,0,9,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step322392 : Forces 13 101 13 [1,7,10,12,4,0,9,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step322393 : Forces 13 101 13 [1,7,10,0,4,12,9,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step322394 : Forces 13 101 13 [1,7,10,0,4,0,9,6,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step228783 : Forces 13 101 12 [1,7,10,0,4,0,9,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step322391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322392⟩, True.intro⟩, step322393⟩, True.intro⟩, True.intro⟩, step322394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149922 : Forces 13 101 11 [1,7,10,0,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228780⟩, True.intro⟩, step228781⟩, True.intro⟩, True.intro⟩, step228782⟩, step228783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228784 : Forces 13 101 12 [1,7,0,10,4,0,9,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step322395 : Forces 13 101 13 [1,7,11,10,4,0,9,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322396 : Forces 13 101 13 [1,7,11,10,4,12,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step322397 : Forces 13 101 13 [1,7,11,10,4,0,9,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step322398 : Forces 13 101 13 [1,7,11,10,4,0,9,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step228785 : Forces 13 101 12 [1,7,11,10,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322396⟩, True.intro⟩, True.intro⟩, step322397⟩, step322398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228786 : Forces 13 101 12 [1,7,0,10,4,11,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step322399 : Forces 13 101 13 [1,7,0,10,4,0,9,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322400 : Forces 13 101 13 [1,7,12,10,4,0,9,6,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step322401 : Forces 13 101 13 [1,7,0,10,4,12,9,6,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322402 : Forces 13 101 13 [1,7,0,10,4,0,9,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228787 : Forces 13 101 12 [1,7,0,10,4,0,9,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322400⟩, True.intro⟩, True.intro⟩, step322401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228788 : Forces 13 101 12 [1,7,0,10,4,0,9,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149923 : Forces 13 101 11 [1,7,0,10,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228785⟩, True.intro⟩, True.intro⟩, step228786⟩, True.intro⟩, True.intro⟩, step228787⟩, step228788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228789 : Forces 13 101 12 [1,7,0,0,4,10,9,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step228790 : Forces 13 101 12 [1,7,11,0,4,10,9,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step228791 : Forces 13 101 12 [1,7,0,11,4,10,9,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step322403 : Forces 13 101 13 [1,7,0,0,4,10,9,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step322404 : Forces 13 101 13 [1,7,12,0,4,10,9,6,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step322405 : Forces 13 101 13 [1,7,0,12,4,10,9,6,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322406 : Forces 13 101 13 [1,7,0,0,4,10,9,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228792 : Forces 13 101 12 [1,7,0,0,4,10,9,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322404⟩, step322405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228793 : Forces 13 101 12 [1,7,0,0,4,10,9,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149924 : Forces 13 101 11 [1,7,0,0,4,10,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228790⟩, step228791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228792⟩, step228793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228794 : Forces 13 101 12 [1,7,0,0,4,0,9,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step322407 : Forces 13 101 13 [1,7,11,0,4,0,9,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322408 : Forces 13 101 13 [1,7,11,12,4,0,9,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step322409 : Forces 13 101 13 [1,7,11,0,4,12,9,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322410 : Forces 13 101 13 [1,7,11,0,4,0,9,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step228795 : Forces 13 101 12 [1,7,11,0,4,0,9,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322408⟩, True.intro⟩, step322409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228796 : Forces 13 101 12 [1,7,0,11,4,0,9,6,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step228797 : Forces 13 101 12 [1,7,0,0,4,11,9,6,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step228798 : Forces 13 101 12 [1,7,0,0,4,0,9,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149925 : Forces 13 101 11 [1,7,0,0,4,0,9,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step228794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228795⟩, step228796⟩, True.intro⟩, step228797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149926 : Forces 13 101 11 [1,7,0,0,4,0,9,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87842 : Forces 13 101 10 [1,7,0,0,4,0,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149922⟩, step149923⟩, True.intro⟩, step149924⟩, True.intro⟩, True.intro⟩, step149925⟩, step149926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149927 : Forces 13 101 11 [1,7,0,0,4,0,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step228799 : Forces 13 101 12 [1,7,10,0,4,0,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step228800 : Forces 13 101 12 [1,7,10,11,4,0,0,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step228801 : Forces 13 101 12 [1,7,10,0,4,11,0,6,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step228802 : Forces 13 101 12 [1,7,10,0,4,0,11,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step228803 : Forces 13 101 12 [1,7,10,0,4,0,0,6,9,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x44f18c5162106),(1,p 0x113463142908)] ?_
  decide +kernel

theorem step149928 : Forces 13 101 11 [1,7,10,0,4,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step228799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228800⟩, True.intro⟩, step228801⟩, step228802⟩, True.intro⟩, True.intro⟩, step228803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228804 : Forces 13 101 12 [1,7,0,10,4,0,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step322411 : Forces 13 101 13 [1,7,11,10,4,0,0,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step322412 : Forces 13 101 13 [1,7,11,10,4,12,0,6,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step322413 : Forces 13 101 13 [1,7,11,10,4,0,12,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step322414 : Forces 13 101 13 [1,7,11,10,4,0,0,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step228805 : Forces 13 101 12 [1,7,11,10,4,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step322411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322412⟩, step322413⟩, True.intro⟩, True.intro⟩, step322414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228806 : Forces 13 101 12 [1,7,0,10,4,11,0,6,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step322415 : Forces 13 101 13 [1,7,0,10,4,0,11,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322416 : Forces 13 101 13 [1,7,12,10,4,0,11,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step322417 : Forces 13 101 13 [1,7,0,10,4,12,11,6,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322418 : Forces 13 101 13 [1,7,0,10,4,0,11,6,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228807 : Forces 13 101 12 [1,7,0,10,4,0,11,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step322415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322416⟩, True.intro⟩, True.intro⟩, step322417⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228808 : Forces 13 101 12 [1,7,0,10,4,0,0,6,9,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149929 : Forces 13 101 11 [1,7,0,10,4,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step228804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228805⟩, True.intro⟩, True.intro⟩, step228806⟩, step228807⟩, True.intro⟩, True.intro⟩, step228808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228809 : Forces 13 101 12 [1,7,0,0,4,10,0,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step322419 : Forces 13 101 13 [1,7,11,0,4,10,0,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389930 : Forces 13 101 14 [1,7,11,12,4,10,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step389931 : Forces 13 101 14 [1,7,11,12,4,10,13,6,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step389932 : Forces 13 101 14 [1,7,11,12,4,10,0,6,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step322420 : Forces 13 101 13 [1,7,11,12,4,10,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step389930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389931⟩, True.intro⟩, True.intro⟩, step389932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322421 : Forces 13 101 13 [1,7,11,0,4,10,12,6,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step322422 : Forces 13 101 13 [1,7,11,0,4,10,0,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step228810 : Forces 13 101 12 [1,7,11,0,4,10,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step322419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322420⟩, True.intro⟩, True.intro⟩, step322421⟩, True.intro⟩, True.intro⟩, step322422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228811 : Forces 13 101 12 [1,7,0,11,4,10,0,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step322423 : Forces 13 101 13 [1,7,0,0,4,10,11,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389933 : Forces 13 101 14 [1,7,12,0,4,10,11,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step389934 : Forces 13 101 14 [1,7,12,13,4,10,11,6,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step389935 : Forces 13 101 14 [1,7,12,0,4,10,11,6,9,13,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step322424 : Forces 13 101 13 [1,7,12,0,4,10,11,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step389933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322425 : Forces 13 101 13 [1,7,0,12,4,10,11,6,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step322426 : Forces 13 101 13 [1,7,0,0,4,10,11,6,9,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step228812 : Forces 13 101 12 [1,7,0,0,4,10,11,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step322423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322424⟩, step322425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228813 : Forces 13 101 12 [1,7,0,0,4,10,0,6,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step149930 : Forces 13 101 11 [1,7,0,0,4,10,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step228809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228810⟩, step228811⟩, True.intro⟩, True.intro⟩, step228812⟩, True.intro⟩, True.intro⟩, step228813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228814 : Forces 13 101 12 [1,7,0,0,4,0,10,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step322427 : Forces 13 101 13 [1,7,11,0,4,0,10,6,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322428 : Forces 13 101 13 [1,7,11,12,4,0,10,6,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step322429 : Forces 13 101 13 [1,7,11,0,4,12,10,6,9,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step322430 : Forces 13 101 13 [1,7,11,0,4,0,10,6,9,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step228815 : Forces 13 101 12 [1,7,11,0,4,0,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step322427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322428⟩, True.intro⟩, step322429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228816 : Forces 13 101 12 [1,7,0,11,4,0,10,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step228817 : Forces 13 101 12 [1,7,0,0,4,11,10,6,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step228818 : Forces 13 101 12 [1,7,0,0,4,0,10,6,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149931 : Forces 13 101 11 [1,7,0,0,4,0,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step228814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228815⟩, step228816⟩, True.intro⟩, step228817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149932 : Forces 13 101 11 [1,7,0,0,4,0,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87843 : Forces 13 101 10 [1,7,0,0,4,0,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149928⟩, step149929⟩, True.intro⟩, step149930⟩, step149931⟩, True.intro⟩, True.intro⟩, step149932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149933 : Forces 13 101 11 [1,7,0,0,4,0,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step149934 : Forces 13 101 11 [1,7,10,0,4,0,0,6,0,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step149935 : Forces 13 101 11 [1,7,0,10,4,0,0,6,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149936 : Forces 13 101 11 [1,7,0,0,4,10,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step228819 : Forces 13 101 12 [1,7,0,0,4,0,10,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step389936 : Forces 13 101 14 [1,7,11,0,4,0,10,6,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step389937 : Forces 13 101 14 [1,7,11,13,4,0,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step389938 : Forces 13 101 14 [1,7,11,0,4,13,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step389939 : Forces 13 101 14 [1,7,11,0,4,0,10,6,13,9,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step322431 : Forces 13 101 13 [1,7,11,0,4,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step389936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389937⟩, True.intro⟩, step389938⟩, True.intro⟩, True.intro⟩, step389939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228820 : Forces 13 101 12 [1,7,11,0,4,0,10,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step322431
  decide +kernel

theorem step228821 : Forces 13 101 12 [1,7,0,11,4,0,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step228822 : Forces 13 101 12 [1,7,0,0,4,11,10,6,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step228823 : Forces 13 101 12 [1,7,0,0,4,0,10,6,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step149937 : Forces 13 101 11 [1,7,0,0,4,0,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step228819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228820⟩, step228821⟩, True.intro⟩, step228822⟩, True.intro⟩, True.intro⟩, step228823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149938 : Forces 13 101 11 [1,7,0,0,4,0,0,6,10,9,3,2] [] Required := by
  refine priced 2 [(1,p 0x1134631458e18c4)] ?_
  decide +kernel

theorem step87844 : Forces 13 101 10 [1,7,0,0,4,0,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step149933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149934⟩, step149935⟩, True.intro⟩, step149936⟩, step149937⟩, True.intro⟩, step149938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42433 : Forces 13 101 9 [1,7,0,0,4,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87839⟩, step87840⟩, True.intro⟩, step87841⟩, step87842⟩, True.intro⟩, step87843⟩, step87844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19164 : Forces 13 101 8 [1,7,0,0,4,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42433
  decide +kernel

end Pure13L101
