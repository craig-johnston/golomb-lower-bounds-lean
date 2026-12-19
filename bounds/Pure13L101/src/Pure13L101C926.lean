import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70945 : Forces 13 101 10 [1,3,0,0,7,0,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step128784 : Forces 13 101 11 [1,3,9,0,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step128785 : Forces 13 101 11 [1,3,9,10,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a089e318a),(1,p 0x55325281e318c)] ?_
  decide +kernel

theorem step203225 : Forces 13 101 12 [1,3,9,0,7,10,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step203226 : Forces 13 101 12 [1,3,9,11,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step203227 : Forces 13 101 12 [1,3,9,0,7,10,11,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step203228 : Forces 13 101 12 [1,3,9,0,7,10,0,5,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step203229 : Forces 13 101 12 [1,3,9,0,7,10,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128786 : Forces 13 101 11 [1,3,9,0,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203226⟩, True.intro⟩, True.intro⟩, step203227⟩, True.intro⟩, step203228⟩, step203229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128787 : Forces 13 101 11 [1,3,9,0,7,0,10,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step128788 : Forces 13 101 11 [1,3,9,0,7,0,0,5,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step128789 : Forces 13 101 11 [1,3,9,0,7,0,0,5,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step70946 : Forces 13 101 10 [1,3,9,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128785⟩, True.intro⟩, step128786⟩, step128787⟩, True.intro⟩, step128788⟩, step128789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128790 : Forces 13 101 11 [1,3,0,9,7,0,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step128791 : Forces 13 101 11 [1,3,10,9,7,0,0,5,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x32b9494134473143188)] ?_
  decide +kernel

theorem step203230 : Forces 13 101 12 [1,3,0,9,7,10,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step203231 : Forces 13 101 12 [1,3,11,9,7,10,0,5,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step203232 : Forces 13 101 12 [1,3,0,9,7,10,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step203233 : Forces 13 101 12 [1,3,0,9,7,10,0,5,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step203234 : Forces 13 101 12 [1,3,0,9,7,10,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128792 : Forces 13 101 11 [1,3,0,9,7,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203232⟩, True.intro⟩, step203233⟩, step203234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203235 : Forces 13 101 12 [1,3,0,9,7,0,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step203236 : Forces 13 101 12 [1,3,11,9,7,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293995 : Forces 13 101 13 [1,3,0,9,7,11,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293996 : Forces 13 101 13 [1,3,12,9,7,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293997 : Forces 13 101 13 [1,3,0,9,7,11,10,5,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step293998 : Forces 13 101 13 [1,3,0,9,7,11,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step203237 : Forces 13 101 12 [1,3,0,9,7,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step293995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293997⟩, step293998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203238 : Forces 13 101 12 [1,3,0,9,7,0,10,5,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step293999 : Forces 13 101 13 [1,3,0,9,7,0,10,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step294000 : Forces 13 101 13 [1,3,12,9,7,0,10,5,0,11,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step294001 : Forces 13 101 13 [1,3,0,9,7,12,10,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294002 : Forces 13 101 13 [1,3,0,9,7,0,10,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203239 : Forces 13 101 12 [1,3,0,9,7,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step293999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294000⟩, True.intro⟩, True.intro⟩, step294001⟩, True.intro⟩, True.intro⟩, step294002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128793 : Forces 13 101 11 [1,3,0,9,7,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203236⟩, True.intro⟩, True.intro⟩, step203237⟩, True.intro⟩, True.intro⟩, step203238⟩, step203239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203240 : Forces 13 101 12 [1,3,0,9,7,0,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203241 : Forces 13 101 12 [1,3,11,9,7,0,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294003 : Forces 13 101 13 [1,3,0,9,7,11,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294004 : Forces 13 101 13 [1,3,12,9,7,11,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294005 : Forces 13 101 13 [1,3,0,9,7,11,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step294006 : Forces 13 101 13 [1,3,0,9,7,11,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step203242 : Forces 13 101 12 [1,3,0,9,7,11,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294005⟩, True.intro⟩, True.intro⟩, step294006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203243 : Forces 13 101 12 [1,3,0,9,7,0,11,5,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step294007 : Forces 13 101 13 [1,3,0,9,7,0,0,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step294008 : Forces 13 101 13 [1,3,12,9,7,0,0,5,10,11,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step294009 : Forces 13 101 13 [1,3,0,9,7,12,0,5,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294010 : Forces 13 101 13 [1,3,0,9,7,0,12,5,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step203244 : Forces 13 101 12 [1,3,0,9,7,0,0,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step294007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294008⟩, True.intro⟩, True.intro⟩, step294009⟩, step294010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128794 : Forces 13 101 11 [1,3,0,9,7,0,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203241⟩, True.intro⟩, True.intro⟩, step203242⟩, step203243⟩, True.intro⟩, True.intro⟩, step203244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128795 : Forces 13 101 11 [1,3,0,9,7,0,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70947 : Forces 13 101 10 [1,3,0,9,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128791⟩, True.intro⟩, True.intro⟩, step128792⟩, step128793⟩, True.intro⟩, step128794⟩, step128795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128796 : Forces 13 101 11 [1,3,0,0,7,9,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step203245 : Forces 13 101 12 [1,3,10,0,7,9,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step294011 : Forces 13 101 13 [1,3,10,11,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step294012 : Forces 13 101 13 [1,3,10,11,7,9,12,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step294013 : Forces 13 101 13 [1,3,10,11,7,9,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step294014 : Forces 13 101 13 [1,3,10,11,7,9,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203246 : Forces 13 101 12 [1,3,10,11,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294012⟩, True.intro⟩, step294013⟩, step294014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203247 : Forces 13 101 12 [1,3,10,0,7,9,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step203248 : Forces 13 101 12 [1,3,10,0,7,9,0,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step294015 : Forces 13 101 13 [1,3,10,0,7,9,0,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step294016 : Forces 13 101 13 [1,3,10,12,7,9,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step294017 : Forces 13 101 13 [1,3,10,0,7,9,12,5,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step294018 : Forces 13 101 13 [1,3,10,0,7,9,0,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203249 : Forces 13 101 12 [1,3,10,0,7,9,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step294015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294016⟩, True.intro⟩, True.intro⟩, step294017⟩, True.intro⟩, step294018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128797 : Forces 13 101 11 [1,3,10,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step203246⟩, True.intro⟩, True.intro⟩, step203247⟩, True.intro⟩, step203248⟩, step203249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203250 : Forces 13 101 12 [1,3,0,10,7,9,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step294019 : Forces 13 101 13 [1,3,11,10,7,9,0,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step294020 : Forces 13 101 13 [1,3,11,10,7,9,12,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step294021 : Forces 13 101 13 [1,3,11,10,7,9,0,5,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294022 : Forces 13 101 13 [1,3,11,10,7,9,0,5,0,12,6,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0990730839439c8),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step203251 : Forces 13 101 12 [1,3,11,10,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294020⟩, True.intro⟩, step294021⟩, step294022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203252 : Forces 13 101 12 [1,3,0,10,7,9,11,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step203253 : Forces 13 101 12 [1,3,0,10,7,9,0,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203254 : Forces 13 101 12 [1,3,0,10,7,9,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step128798 : Forces 13 101 11 [1,3,0,10,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203252⟩, True.intro⟩, step203253⟩, step203254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203255 : Forces 13 101 12 [1,3,0,0,7,9,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step203256 : Forces 13 101 12 [1,3,11,0,7,9,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step294023 : Forces 13 101 13 [1,3,0,11,7,9,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step294024 : Forces 13 101 13 [1,3,12,11,7,9,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step294025 : Forces 13 101 13 [1,3,0,11,7,9,10,5,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step294026 : Forces 13 101 13 [1,3,0,11,7,9,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203257 : Forces 13 101 12 [1,3,0,11,7,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294025⟩, step294026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203258 : Forces 13 101 12 [1,3,0,0,7,9,10,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step203259 : Forces 13 101 12 [1,3,0,0,7,9,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step128799 : Forces 13 101 11 [1,3,0,0,7,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203256⟩, step203257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203258⟩, step203259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203260 : Forces 13 101 12 [1,3,0,0,7,9,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step203261 : Forces 13 101 12 [1,3,11,0,7,9,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294027 : Forces 13 101 13 [1,3,0,11,7,9,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294028 : Forces 13 101 13 [1,3,12,11,7,9,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294029 : Forces 13 101 13 [1,3,0,11,7,9,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step294030 : Forces 13 101 13 [1,3,0,11,7,9,0,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203262 : Forces 13 101 12 [1,3,0,11,7,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294029⟩, True.intro⟩, True.intro⟩, step294030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203263 : Forces 13 101 12 [1,3,0,0,7,9,11,5,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step294031 : Forces 13 101 13 [1,3,0,0,7,9,0,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step294032 : Forces 13 101 13 [1,3,12,0,7,9,0,5,10,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294033 : Forces 13 101 13 [1,3,0,12,7,9,0,5,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step294034 : Forces 13 101 13 [1,3,0,0,7,9,12,5,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step203264 : Forces 13 101 12 [1,3,0,0,7,9,0,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step294031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294032⟩, step294033⟩, True.intro⟩, True.intro⟩, step294034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128800 : Forces 13 101 11 [1,3,0,0,7,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203261⟩, step203262⟩, True.intro⟩, True.intro⟩, step203263⟩, True.intro⟩, True.intro⟩, step203264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128801 : Forces 13 101 11 [1,3,0,0,7,9,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step70948 : Forces 13 101 10 [1,3,0,0,7,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128797⟩, step128798⟩, True.intro⟩, True.intro⟩, step128799⟩, True.intro⟩, step128800⟩, step128801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128802 : Forces 13 101 11 [1,3,0,0,7,0,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128803 : Forces 13 101 11 [1,3,10,0,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step203265 : Forces 13 101 12 [1,3,0,10,7,0,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step203266 : Forces 13 101 12 [1,3,11,10,7,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step294035 : Forces 13 101 13 [1,3,0,10,7,11,9,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step294036 : Forces 13 101 13 [1,3,12,10,7,11,9,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step294037 : Forces 13 101 13 [1,3,0,10,7,11,9,5,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294038 : Forces 13 101 13 [1,3,0,10,7,11,9,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step203267 : Forces 13 101 12 [1,3,0,10,7,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294037⟩, step294038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294039 : Forces 13 101 13 [1,3,0,10,7,0,9,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294040 : Forces 13 101 13 [1,3,12,10,7,0,9,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step372313 : Forces 13 101 14 [1,3,0,10,7,12,9,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372314 : Forces 13 101 14 [1,3,13,10,7,12,9,5,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372315 : Forces 13 101 14 [1,3,0,10,7,12,9,5,11,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294041 : Forces 13 101 13 [1,3,0,10,7,12,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step372313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372316 : Forces 13 101 14 [1,3,0,10,7,0,9,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step372317 : Forces 13 101 14 [1,3,13,10,7,0,9,5,11,12,6,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step372318 : Forces 13 101 14 [1,3,0,10,7,13,9,5,11,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step294042 : Forces 13 101 13 [1,3,0,10,7,0,9,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step372316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372317⟩, True.intro⟩, True.intro⟩, step372318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203268 : Forces 13 101 12 [1,3,0,10,7,0,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step294039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294040⟩, True.intro⟩, True.intro⟩, step294041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203269 : Forces 13 101 12 [1,3,0,10,7,0,9,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step128804 : Forces 13 101 11 [1,3,0,10,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203266⟩, True.intro⟩, True.intro⟩, step203267⟩, True.intro⟩, True.intro⟩, step203268⟩, step203269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203270 : Forces 13 101 12 [1,3,0,0,7,10,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step203271 : Forces 13 101 12 [1,3,11,0,7,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step294043 : Forces 13 101 13 [1,3,0,11,7,10,9,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step294044 : Forces 13 101 13 [1,3,12,11,7,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step294045 : Forces 13 101 13 [1,3,0,11,7,10,9,5,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294046 : Forces 13 101 13 [1,3,0,11,7,10,9,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203272 : Forces 13 101 12 [1,3,0,11,7,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step294043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294045⟩, step294046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294047 : Forces 13 101 13 [1,3,0,0,7,10,9,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294048 : Forces 13 101 13 [1,3,12,0,7,10,9,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294049 : Forces 13 101 13 [1,3,0,12,7,10,9,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step294050 : Forces 13 101 13 [1,3,0,0,7,10,9,5,11,12,6,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step203273 : Forces 13 101 12 [1,3,0,0,7,10,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step294047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294048⟩, step294049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203274 : Forces 13 101 12 [1,3,0,0,7,10,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step128805 : Forces 13 101 11 [1,3,0,0,7,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203271⟩, step203272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203273⟩, step203274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203275 : Forces 13 101 12 [1,3,0,0,7,0,9,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step203276 : Forces 13 101 12 [1,3,11,0,7,0,9,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294051 : Forces 13 101 13 [1,3,0,11,7,0,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294052 : Forces 13 101 13 [1,3,12,11,7,0,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372319 : Forces 13 101 14 [1,3,0,11,7,12,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372320 : Forces 13 101 14 [1,3,13,11,7,12,9,5,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step372321 : Forces 13 101 14 [1,3,0,11,7,12,9,5,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294053 : Forces 13 101 13 [1,3,0,11,7,12,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294054 : Forces 13 101 13 [1,3,0,11,7,0,9,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203277 : Forces 13 101 12 [1,3,0,11,7,0,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294052⟩, True.intro⟩, True.intro⟩, step294053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294055 : Forces 13 101 13 [1,3,0,0,7,11,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294056 : Forces 13 101 13 [1,3,12,0,7,11,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372322 : Forces 13 101 14 [1,3,0,12,7,11,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372323 : Forces 13 101 14 [1,3,13,12,7,11,9,5,10,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step372324 : Forces 13 101 14 [1,3,0,12,7,11,9,5,10,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step294057 : Forces 13 101 13 [1,3,0,12,7,11,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294058 : Forces 13 101 13 [1,3,0,0,7,11,9,5,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step203278 : Forces 13 101 12 [1,3,0,0,7,11,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step294055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294056⟩, step294057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294059 : Forces 13 101 13 [1,3,0,0,7,0,9,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step294060 : Forces 13 101 13 [1,3,12,0,7,0,9,5,10,11,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294061 : Forces 13 101 13 [1,3,0,12,7,0,9,5,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step294062 : Forces 13 101 13 [1,3,0,0,7,12,9,5,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step203279 : Forces 13 101 12 [1,3,0,0,7,0,9,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step294059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294060⟩, step294061⟩, True.intro⟩, step294062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128806 : Forces 13 101 11 [1,3,0,0,7,0,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203276⟩, step203277⟩, True.intro⟩, step203278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203280 : Forces 13 101 12 [1,3,0,0,7,0,9,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step203281 : Forces 13 101 12 [1,3,11,0,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step203282 : Forces 13 101 12 [1,3,0,11,7,0,9,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step203283 : Forces 13 101 12 [1,3,0,0,7,11,9,5,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step203284 : Forces 13 101 12 [1,3,0,0,7,0,9,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128807 : Forces 13 101 11 [1,3,0,0,7,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step203280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203281⟩, step203282⟩, True.intro⟩, step203283⟩, True.intro⟩, True.intro⟩, step203284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70949 : Forces 13 101 10 [1,3,0,0,7,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128803⟩, step128804⟩, True.intro⟩, step128805⟩, True.intro⟩, True.intro⟩, step128806⟩, step128807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128808 : Forces 13 101 11 [1,3,0,0,7,0,0,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step128809 : Forces 13 101 11 [1,3,10,0,7,0,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step203285 : Forces 13 101 12 [1,3,0,10,7,0,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203286 : Forces 13 101 12 [1,3,11,10,7,0,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294063 : Forces 13 101 13 [1,3,0,10,7,11,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372325 : Forces 13 101 14 [1,3,12,10,7,11,0,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step372326 : Forces 13 101 14 [1,3,12,10,7,11,13,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step372327 : Forces 13 101 14 [1,3,12,10,7,11,0,5,9,13,6,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step294064 : Forces 13 101 13 [1,3,12,10,7,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372326⟩, True.intro⟩, True.intro⟩, step372327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294065 : Forces 13 101 13 [1,3,0,10,7,11,12,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step294066 : Forces 13 101 13 [1,3,0,10,7,11,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step203287 : Forces 13 101 12 [1,3,0,10,7,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294065⟩, True.intro⟩, True.intro⟩, step294066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294067 : Forces 13 101 13 [1,3,0,10,7,0,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294068 : Forces 13 101 13 [1,3,12,10,7,0,11,5,9,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step372328 : Forces 13 101 14 [1,3,0,10,7,12,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372329 : Forces 13 101 14 [1,3,13,10,7,12,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372330 : Forces 13 101 14 [1,3,0,10,7,12,11,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294069 : Forces 13 101 13 [1,3,0,10,7,12,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372331 : Forces 13 101 14 [1,3,0,10,7,0,11,5,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step372332 : Forces 13 101 14 [1,3,13,10,7,0,11,5,9,12,6,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step372333 : Forces 13 101 14 [1,3,0,10,7,13,11,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step294070 : Forces 13 101 13 [1,3,0,10,7,0,11,5,9,12,6,2] [] Required := by
  refine splitGap ?_ step372331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372332⟩, True.intro⟩, True.intro⟩, step372333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203288 : Forces 13 101 12 [1,3,0,10,7,0,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294068⟩, True.intro⟩, True.intro⟩, step294069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203289 : Forces 13 101 12 [1,3,0,10,7,0,0,5,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step128810 : Forces 13 101 11 [1,3,0,10,7,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203286⟩, True.intro⟩, True.intro⟩, step203287⟩, step203288⟩, True.intro⟩, True.intro⟩, step203289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203290 : Forces 13 101 12 [1,3,0,0,7,10,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step203291 : Forces 13 101 12 [1,3,11,0,7,10,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294071 : Forces 13 101 13 [1,3,0,11,7,10,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372334 : Forces 13 101 14 [1,3,12,11,7,10,0,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step372335 : Forces 13 101 14 [1,3,12,11,7,10,13,5,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step372336 : Forces 13 101 14 [1,3,12,11,7,10,0,5,9,13,6,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step294072 : Forces 13 101 13 [1,3,12,11,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372335⟩, True.intro⟩, True.intro⟩, step372336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294073 : Forces 13 101 13 [1,3,0,11,7,10,12,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step294074 : Forces 13 101 13 [1,3,0,11,7,10,0,5,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203292 : Forces 13 101 12 [1,3,0,11,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294073⟩, True.intro⟩, True.intro⟩, step294074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294075 : Forces 13 101 13 [1,3,0,0,7,10,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294076 : Forces 13 101 13 [1,3,12,0,7,10,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step372337 : Forces 13 101 14 [1,3,0,12,7,10,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372338 : Forces 13 101 14 [1,3,13,12,7,10,11,5,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step372339 : Forces 13 101 14 [1,3,0,12,7,10,11,5,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294077 : Forces 13 101 13 [1,3,0,12,7,10,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294078 : Forces 13 101 13 [1,3,0,0,7,10,11,5,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step203293 : Forces 13 101 12 [1,3,0,0,7,10,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294076⟩, step294077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203294 : Forces 13 101 12 [1,3,0,0,7,10,0,5,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128811 : Forces 13 101 11 [1,3,0,0,7,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203291⟩, step203292⟩, True.intro⟩, True.intro⟩, step203293⟩, True.intro⟩, True.intro⟩, step203294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203295 : Forces 13 101 12 [1,3,0,0,7,0,10,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step203296 : Forces 13 101 12 [1,3,11,0,7,0,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step294079 : Forces 13 101 13 [1,3,0,11,7,0,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294080 : Forces 13 101 13 [1,3,12,11,7,0,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372340 : Forces 13 101 14 [1,3,0,11,7,12,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372341 : Forces 13 101 14 [1,3,13,11,7,12,10,5,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step372342 : Forces 13 101 14 [1,3,0,11,7,12,10,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step294081 : Forces 13 101 13 [1,3,0,11,7,12,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294082 : Forces 13 101 13 [1,3,0,11,7,0,10,5,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203297 : Forces 13 101 12 [1,3,0,11,7,0,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294080⟩, True.intro⟩, True.intro⟩, step294081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294083 : Forces 13 101 13 [1,3,0,0,7,11,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294084 : Forces 13 101 13 [1,3,12,0,7,11,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372343 : Forces 13 101 14 [1,3,0,12,7,11,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372344 : Forces 13 101 14 [1,3,13,12,7,11,10,5,9,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step372345 : Forces 13 101 14 [1,3,0,12,7,11,10,5,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step294085 : Forces 13 101 13 [1,3,0,12,7,11,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294086 : Forces 13 101 13 [1,3,0,0,7,11,10,5,9,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step203298 : Forces 13 101 12 [1,3,0,0,7,11,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step294083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294084⟩, step294085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203299 : Forces 13 101 12 [1,3,0,0,7,0,10,5,9,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x992628d2c518828c2)] ?_
  decide +kernel

theorem step128812 : Forces 13 101 11 [1,3,0,0,7,0,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203296⟩, step203297⟩, True.intro⟩, step203298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203300 : Forces 13 101 12 [1,3,0,0,7,0,0,5,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step203301 : Forces 13 101 12 [1,3,11,0,7,0,0,5,9,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step203302 : Forces 13 101 12 [1,3,0,11,7,0,0,5,9,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step203303 : Forces 13 101 12 [1,3,0,0,7,11,0,5,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step203304 : Forces 13 101 12 [1,3,0,0,7,0,11,5,9,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step128813 : Forces 13 101 11 [1,3,0,0,7,0,0,5,9,10,6,2] [] Required := by
  refine splitGap ?_ step203300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203301⟩, step203302⟩, True.intro⟩, step203303⟩, step203304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70950 : Forces 13 101 10 [1,3,0,0,7,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step128808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128809⟩, step128810⟩, True.intro⟩, step128811⟩, step128812⟩, True.intro⟩, True.intro⟩, step128813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128814 : Forces 13 101 11 [1,3,0,0,7,0,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step128815 : Forces 13 101 11 [1,3,10,0,7,0,0,5,0,9,6,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step128816 : Forces 13 101 11 [1,3,0,10,7,0,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step128817 : Forces 13 101 11 [1,3,0,0,7,10,0,5,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step128818 : Forces 13 101 11 [1,3,0,0,7,0,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step128819 : Forces 13 101 11 [1,3,0,0,7,0,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70951 : Forces 13 101 10 [1,3,0,0,7,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step128814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128815⟩, step128816⟩, True.intro⟩, step128817⟩, step128818⟩, True.intro⟩, step128819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33057 : Forces 13 101 9 [1,3,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step70945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70946⟩, step70947⟩, True.intro⟩, step70948⟩, step70949⟩, True.intro⟩, step70950⟩, step70951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14630 : Forces 13 101 8 [1,3,0,0,7,0,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33057
  decide +kernel

end Pure13L101
