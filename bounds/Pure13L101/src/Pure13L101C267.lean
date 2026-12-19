import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56581 : Forces 13 101 10 [1,5,0,0,2,0,0,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step108670 : Forces 13 101 11 [1,5,9,0,2,0,0,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step108671 : Forces 13 101 11 [1,5,9,10,2,0,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step175278 : Forces 13 101 12 [1,5,9,0,2,10,0,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step175279 : Forces 13 101 12 [1,5,9,11,2,10,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step353614 : Forces 13 101 14 [1,5,9,0,2,10,11,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step353615 : Forces 13 101 14 [1,5,9,13,2,10,11,8,0,0,3,4] [] Required := by
  refine collision 1 5 5 8 29 ?_
  decide +kernel

theorem step353616 : Forces 13 101 14 [1,5,9,0,2,10,11,8,13,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step353617 : Forces 13 101 14 [1,5,9,0,2,10,11,8,0,13,3,4] [] Required := by
  refine priced 10006 [(455,p 0x326250292712930949488c41862083102),(1818,p 0x4c94a02908),(909,p 0x4a52)] ?_
  decide +kernel

theorem step263334 : Forces 13 101 13 [1,5,9,0,2,10,11,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step353614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353616⟩, step353617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175280 : Forces 13 101 12 [1,5,9,0,2,10,11,8,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263334
  decide +kernel

theorem step353618 : Forces 13 101 14 [1,5,9,0,2,10,0,8,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353619 : Forces 13 101 14 [1,5,9,13,2,10,0,8,11,0,3,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step444809 : Forces 13 101 17 [1,5,9,0,2,10,13,8,11,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444810 : Forces 13 101 17 [1,5,9,16,2,10,13,8,11,0,3,4] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step444811 : Forces 13 101 17 [1,5,9,0,2,10,13,8,11,16,3,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step433070 : Forces 13 101 16 [1,5,9,0,2,10,13,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step444809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406154 : Forces 13 101 15 [1,5,9,0,2,10,13,8,11,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433070
  decide +kernel

theorem step353620 : Forces 13 101 14 [1,5,9,0,2,10,13,8,11,0,3,4] [] Required := by
  refine advance 1 3 ?_ step406154
  decide +kernel

theorem step353621 : Forces 13 101 14 [1,5,9,0,2,10,0,8,11,13,3,4] [] Required := by
  refine priced 2 [(1,p 0x739c2908),(1,p 0x39ce)] ?_
  decide +kernel

theorem step263335 : Forces 13 101 13 [1,5,9,0,2,10,0,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step353618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353619⟩, True.intro⟩, True.intro⟩, step353620⟩, True.intro⟩, True.intro⟩, step353621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175281 : Forces 13 101 12 [1,5,9,0,2,10,0,8,11,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263335
  decide +kernel

theorem step175282 : Forces 13 101 12 [1,5,9,0,2,10,0,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108672 : Forces 13 101 11 [1,5,9,0,2,10,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step175278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175279⟩, True.intro⟩, True.intro⟩, step175280⟩, True.intro⟩, step175281⟩, step175282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175283 : Forces 13 101 12 [1,5,9,0,2,0,10,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175284 : Forces 13 101 12 [1,5,9,11,2,0,10,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step263336 : Forces 13 101 13 [1,5,9,0,2,11,10,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step263337 : Forces 13 101 13 [1,5,9,12,2,11,10,8,0,0,3,4] [] Required := by
  refine collision 0 5 5 8 29 ?_
  decide +kernel

theorem step444812 : Forces 13 101 17 [1,5,9,0,2,11,10,8,12,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444813 : Forces 13 101 17 [1,5,9,16,2,11,10,8,12,0,3,4] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step444814 : Forces 13 101 17 [1,5,9,0,2,11,10,8,12,16,3,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step433071 : Forces 13 101 16 [1,5,9,0,2,11,10,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step444812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406155 : Forces 13 101 15 [1,5,9,0,2,11,10,8,12,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433071
  decide +kernel

theorem step353622 : Forces 13 101 14 [1,5,9,0,2,11,10,8,12,0,3,4] [] Required := by
  refine advance 1 3 ?_ step406155
  decide +kernel

theorem step263338 : Forces 13 101 13 [1,5,9,0,2,11,10,8,12,0,3,4] [] Required := by
  refine advance 4 6 ?_ step353622
  decide +kernel

theorem step263339 : Forces 13 101 13 [1,5,9,0,2,11,10,8,0,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step175285 : Forces 13 101 12 [1,5,9,0,2,11,10,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step263336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263338⟩, step263339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263340 : Forces 13 101 13 [1,5,9,0,2,0,10,8,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263341 : Forces 13 101 13 [1,5,9,12,2,0,10,8,11,0,3,4] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step263342 : Forces 13 101 13 [1,5,9,0,2,12,10,8,11,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263343 : Forces 13 101 13 [1,5,9,0,2,0,10,8,11,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175286 : Forces 13 101 12 [1,5,9,0,2,0,10,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step263340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263341⟩, True.intro⟩, step263342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175287 : Forces 13 101 12 [1,5,9,0,2,0,10,8,0,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step108673 : Forces 13 101 11 [1,5,9,0,2,0,10,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step175283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175284⟩, True.intro⟩, step175285⟩, True.intro⟩, True.intro⟩, step175286⟩, step175287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175288 : Forces 13 101 12 [1,5,9,0,2,0,0,8,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175289 : Forces 13 101 12 [1,5,9,11,2,0,0,8,10,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step263344 : Forces 13 101 13 [1,5,9,0,2,11,0,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step263345 : Forces 13 101 13 [1,5,9,12,2,11,0,8,10,0,3,4] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step444815 : Forces 13 101 17 [1,5,9,0,2,11,12,8,10,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444816 : Forces 13 101 17 [1,5,9,16,2,11,12,8,10,0,3,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step444817 : Forces 13 101 17 [1,5,9,0,2,11,12,8,10,16,3,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step433072 : Forces 13 101 16 [1,5,9,0,2,11,12,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step444815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406156 : Forces 13 101 15 [1,5,9,0,2,11,12,8,10,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433072
  decide +kernel

theorem step353623 : Forces 13 101 14 [1,5,9,0,2,11,12,8,10,0,3,4] [] Required := by
  refine advance 1 3 ?_ step406156
  decide +kernel

theorem step263346 : Forces 13 101 13 [1,5,9,0,2,11,12,8,10,0,3,4] [] Required := by
  refine advance 4 6 ?_ step353623
  decide +kernel

theorem step263347 : Forces 13 101 13 [1,5,9,0,2,11,0,8,10,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step175290 : Forces 13 101 12 [1,5,9,0,2,11,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step263344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263345⟩, True.intro⟩, True.intro⟩, step263346⟩, True.intro⟩, True.intro⟩, step263347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263348 : Forces 13 101 13 [1,5,9,0,2,0,11,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263349 : Forces 13 101 13 [1,5,9,12,2,0,11,8,10,0,3,4] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step263350 : Forces 13 101 13 [1,5,9,0,2,12,11,8,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263351 : Forces 13 101 13 [1,5,9,0,2,0,11,8,10,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175291 : Forces 13 101 12 [1,5,9,0,2,0,11,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step263348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263349⟩, True.intro⟩, step263350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175292 : Forces 13 101 12 [1,5,9,0,2,0,0,8,10,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108674 : Forces 13 101 11 [1,5,9,0,2,0,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step175288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175289⟩, True.intro⟩, step175290⟩, step175291⟩, True.intro⟩, True.intro⟩, step175292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108675 : Forces 13 101 11 [1,5,9,0,2,0,0,8,0,10,3,4] [] Required := by
  refine priced 4 [(1,p 0xa9294113463142908),(1,p 0x1294913463142908)] ?_
  decide +kernel

theorem step56582 : Forces 13 101 10 [1,5,9,0,2,0,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step108670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108671⟩, True.intro⟩, step108672⟩, step108673⟩, True.intro⟩, step108674⟩, step108675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56583 : Forces 13 101 10 [1,5,0,9,2,0,0,8,0,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32c98941344831441882c518828c2)] ?_
  decide +kernel

theorem step108676 : Forces 13 101 11 [1,5,0,0,2,9,0,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263352 : Forces 13 101 13 [1,5,10,0,2,9,0,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step263353 : Forces 13 101 13 [1,5,10,12,2,9,0,8,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step353624 : Forces 13 101 14 [1,5,10,0,2,9,12,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step353625 : Forces 13 101 14 [1,5,10,13,2,9,12,8,0,0,3,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step353626 : Forces 13 101 14 [1,5,10,0,2,9,12,8,13,0,3,4] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step353627 : Forces 13 101 14 [1,5,10,0,2,9,12,8,0,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263354 : Forces 13 101 13 [1,5,10,0,2,9,12,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step353624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353626⟩, step353627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353628 : Forces 13 101 14 [1,5,10,0,2,9,0,8,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step353629 : Forces 13 101 14 [1,5,10,13,2,9,0,8,12,0,3,4] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step406157 : Forces 13 101 15 [1,5,10,0,2,9,13,8,12,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406158 : Forces 13 101 15 [1,5,10,14,2,9,13,8,12,0,3,4] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step406159 : Forces 13 101 15 [1,5,10,0,2,9,13,8,12,14,3,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step353630 : Forces 13 101 14 [1,5,10,0,2,9,13,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step406157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353631 : Forces 13 101 14 [1,5,10,0,2,9,0,8,12,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263355 : Forces 13 101 13 [1,5,10,0,2,9,0,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step353628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353629⟩, True.intro⟩, True.intro⟩, step353630⟩, True.intro⟩, True.intro⟩, step353631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263356 : Forces 13 101 13 [1,5,10,0,2,9,0,8,0,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175293 : Forces 13 101 12 [1,5,10,0,2,9,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step263352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263353⟩, True.intro⟩, True.intro⟩, step263354⟩, True.intro⟩, step263355⟩, step263356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108677 : Forces 13 101 11 [1,5,10,0,2,9,0,8,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step175293
  decide +kernel

theorem step108678 : Forces 13 101 11 [1,5,0,10,2,9,0,8,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step263357 : Forces 13 101 13 [1,5,0,0,2,9,10,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step263358 : Forces 13 101 13 [1,5,12,0,2,9,10,8,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step263359 : Forces 13 101 13 [1,5,0,12,2,9,10,8,0,0,3,4] [] Required := by
  refine priced 9999 [(645,p 0x65931281693894984a4a34618830c2),(645,p 0xca64a501c318818c2),(323,p 0x6494a418c6)] ?_
  decide +kernel

theorem step353632 : Forces 13 101 14 [1,5,0,0,2,9,10,8,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353633 : Forces 13 101 14 [1,5,13,0,2,9,10,8,12,0,3,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step353634 : Forces 13 101 14 [1,5,0,13,2,9,10,8,12,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step353635 : Forces 13 101 14 [1,5,0,0,2,9,10,8,12,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step263360 : Forces 13 101 13 [1,5,0,0,2,9,10,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step353632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353633⟩, step353634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263361 : Forces 13 101 13 [1,5,0,0,2,9,10,8,0,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175294 : Forces 13 101 12 [1,5,0,0,2,9,10,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step263357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263358⟩, step263359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263360⟩, step263361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108679 : Forces 13 101 11 [1,5,0,0,2,9,10,8,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step175294
  decide +kernel

theorem step263362 : Forces 13 101 13 [1,5,0,0,2,9,0,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step263363 : Forces 13 101 13 [1,5,12,0,2,9,0,8,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step263364 : Forces 13 101 13 [1,5,0,12,2,9,0,8,10,0,3,4] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step353636 : Forces 13 101 14 [1,5,0,0,2,9,12,8,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353637 : Forces 13 101 14 [1,5,13,0,2,9,12,8,10,0,3,4] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step353638 : Forces 13 101 14 [1,5,0,13,2,9,12,8,10,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step353639 : Forces 13 101 14 [1,5,0,0,2,9,12,8,10,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263365 : Forces 13 101 13 [1,5,0,0,2,9,12,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step353636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353637⟩, step353638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353640 : Forces 13 101 14 [1,5,0,0,2,9,0,8,10,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353641 : Forces 13 101 14 [1,5,13,0,2,9,0,8,10,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step353642 : Forces 13 101 14 [1,5,0,13,2,9,0,8,10,12,3,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step353643 : Forces 13 101 14 [1,5,0,0,2,9,13,8,10,12,3,4] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step263366 : Forces 13 101 13 [1,5,0,0,2,9,0,8,10,12,3,4] [] Required := by
  refine splitGap ?_ step353640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353641⟩, step353642⟩, True.intro⟩, True.intro⟩, step353643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175295 : Forces 13 101 12 [1,5,0,0,2,9,0,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step263362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263363⟩, step263364⟩, True.intro⟩, True.intro⟩, step263365⟩, True.intro⟩, True.intro⟩, step263366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108680 : Forces 13 101 11 [1,5,0,0,2,9,0,8,10,0,3,4] [] Required := by
  refine advance 4 6 ?_ step175295
  decide +kernel

theorem step263367 : Forces 13 101 13 [1,5,0,0,2,9,0,8,0,10,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step263368 : Forces 13 101 13 [1,5,12,0,2,9,0,8,0,10,3,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step263369 : Forces 13 101 13 [1,5,0,12,2,9,0,8,0,10,3,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step406160 : Forces 13 101 15 [1,5,0,0,2,9,12,8,0,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step406161 : Forces 13 101 15 [1,5,14,0,2,9,12,8,0,10,3,4] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step406162 : Forces 13 101 15 [1,5,0,14,2,9,12,8,0,10,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step406163 : Forces 13 101 15 [1,5,0,0,2,9,12,8,14,10,3,4] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step353644 : Forces 13 101 14 [1,5,0,0,2,9,12,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step406160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406161⟩, step406162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263370 : Forces 13 101 13 [1,5,0,0,2,9,12,8,0,10,3,4] [] Required := by
  refine advance 9 11 ?_ step353644
  decide +kernel

theorem step406164 : Forces 13 101 15 [1,5,0,0,2,9,0,8,12,10,3,4] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step406165 : Forces 13 101 15 [1,5,14,0,2,9,0,8,12,10,3,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step406166 : Forces 13 101 15 [1,5,0,14,2,9,0,8,12,10,3,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step406167 : Forces 13 101 15 [1,5,0,0,2,9,14,8,12,10,3,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step353645 : Forces 13 101 14 [1,5,0,0,2,9,0,8,12,10,3,4] [] Required := by
  refine splitGap ?_ step406164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406165⟩, step406166⟩, True.intro⟩, True.intro⟩, step406167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263371 : Forces 13 101 13 [1,5,0,0,2,9,0,8,12,10,3,4] [] Required := by
  refine advance 9 11 ?_ step353645
  decide +kernel

theorem step175296 : Forces 13 101 12 [1,5,0,0,2,9,0,8,0,10,3,4] [] Required := by
  refine splitGap ?_ step263367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263368⟩, step263369⟩, True.intro⟩, True.intro⟩, step263370⟩, True.intro⟩, step263371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108681 : Forces 13 101 11 [1,5,0,0,2,9,0,8,0,10,3,4] [] Required := by
  refine advance 4 6 ?_ step175296
  decide +kernel

theorem step56584 : Forces 13 101 10 [1,5,0,0,2,9,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step108676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108677⟩, step108678⟩, True.intro⟩, True.intro⟩, step108679⟩, True.intro⟩, step108680⟩, step108681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108682 : Forces 13 101 11 [1,5,0,0,2,0,9,8,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175297 : Forces 13 101 12 [1,5,10,0,2,0,9,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175298 : Forces 13 101 12 [1,5,10,11,2,0,9,8,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step263372 : Forces 13 101 13 [1,5,10,0,2,11,9,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step263373 : Forces 13 101 13 [1,5,10,12,2,11,9,8,0,0,3,4] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step263374 : Forces 13 101 13 [1,5,10,0,2,11,9,8,12,0,3,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step263375 : Forces 13 101 13 [1,5,10,0,2,11,9,8,0,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175299 : Forces 13 101 12 [1,5,10,0,2,11,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step263372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263374⟩, step263375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263376 : Forces 13 101 13 [1,5,10,0,2,0,9,8,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263377 : Forces 13 101 13 [1,5,10,12,2,0,9,8,11,0,3,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step353646 : Forces 13 101 14 [1,5,10,0,2,12,9,8,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step353647 : Forces 13 101 14 [1,5,10,13,2,12,9,8,11,0,3,4] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step353648 : Forces 13 101 14 [1,5,10,0,2,12,9,8,11,13,3,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263378 : Forces 13 101 13 [1,5,10,0,2,12,9,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step353646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263379 : Forces 13 101 13 [1,5,10,0,2,0,9,8,11,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175300 : Forces 13 101 12 [1,5,10,0,2,0,9,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step263376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263377⟩, True.intro⟩, step263378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175301 : Forces 13 101 12 [1,5,10,0,2,0,9,8,0,11,3,4] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step108683 : Forces 13 101 11 [1,5,10,0,2,0,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step175297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175298⟩, True.intro⟩, step175299⟩, True.intro⟩, True.intro⟩, step175300⟩, step175301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175302 : Forces 13 101 12 [1,5,0,10,2,0,9,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step175303 : Forces 13 101 12 [1,5,11,10,2,0,9,8,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175304 : Forces 13 101 12 [1,5,0,10,2,11,9,8,0,0,3,4] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step175305 : Forces 13 101 12 [1,5,0,10,2,0,9,8,11,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step353649 : Forces 13 101 14 [1,5,0,10,2,0,9,8,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353650 : Forces 13 101 14 [1,5,13,10,2,0,9,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353651 : Forces 13 101 14 [1,5,0,10,2,13,9,8,0,11,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step353652 : Forces 13 101 14 [1,5,0,10,2,0,9,8,13,11,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step263380 : Forces 13 101 13 [1,5,0,10,2,0,9,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step353649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353650⟩, True.intro⟩, True.intro⟩, step353651⟩, True.intro⟩, True.intro⟩, step353652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175306 : Forces 13 101 12 [1,5,0,10,2,0,9,8,0,11,3,4] [] Required := by
  refine advance 3 5 ?_ step263380
  decide +kernel

theorem step108684 : Forces 13 101 11 [1,5,0,10,2,0,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step175302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175303⟩, True.intro⟩, True.intro⟩, step175304⟩, True.intro⟩, True.intro⟩, step175305⟩, step175306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175307 : Forces 13 101 12 [1,5,0,0,2,10,9,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step175308 : Forces 13 101 12 [1,5,11,0,2,10,9,8,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175309 : Forces 13 101 12 [1,5,0,11,2,10,9,8,0,0,3,4] [] Required := by
  refine priced 10003 [(189,p 0x65931281693894984a4a3c618830c2),(377,p 0x65931281493894984a4a3c618830c2),(189,p 0x65931281493894984a4a34518828c2),(754,p 0x6494a418c6)] ?_
  decide +kernel

theorem step175310 : Forces 13 101 12 [1,5,0,0,2,10,9,8,11,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step353653 : Forces 13 101 14 [1,5,0,0,2,10,9,8,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step353654 : Forces 13 101 14 [1,5,13,0,2,10,9,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353655 : Forces 13 101 14 [1,5,0,13,2,10,9,8,0,11,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step353656 : Forces 13 101 14 [1,5,0,0,2,10,9,8,13,11,3,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step263381 : Forces 13 101 13 [1,5,0,0,2,10,9,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step353653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353654⟩, step353655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175311 : Forces 13 101 12 [1,5,0,0,2,10,9,8,0,11,3,4] [] Required := by
  refine advance 4 6 ?_ step263381
  decide +kernel

theorem step108685 : Forces 13 101 11 [1,5,0,0,2,10,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step175307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175308⟩, step175309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175310⟩, step175311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175312 : Forces 13 101 12 [1,5,0,0,2,0,9,8,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step175313 : Forces 13 101 12 [1,5,11,0,2,0,9,8,10,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175314 : Forces 13 101 12 [1,5,0,11,2,0,9,8,10,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step263382 : Forces 13 101 13 [1,5,0,0,2,11,9,8,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step263383 : Forces 13 101 13 [1,5,12,0,2,11,9,8,10,0,3,4] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step263384 : Forces 13 101 13 [1,5,0,12,2,11,9,8,10,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step263385 : Forces 13 101 13 [1,5,0,0,2,11,9,8,10,12,3,4] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step175315 : Forces 13 101 12 [1,5,0,0,2,11,9,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step263382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263383⟩, step263384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175316 : Forces 13 101 12 [1,5,0,0,2,0,9,8,10,11,3,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step108686 : Forces 13 101 11 [1,5,0,0,2,0,9,8,10,0,3,4] [] Required := by
  refine splitGap ?_ step175312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175313⟩, step175314⟩, True.intro⟩, step175315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108687 : Forces 13 101 11 [1,5,0,0,2,0,9,8,0,10,3,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step56585 : Forces 13 101 10 [1,5,0,0,2,0,9,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step108682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108683⟩, step108684⟩, True.intro⟩, step108685⟩, True.intro⟩, True.intro⟩, step108686⟩, step108687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108688 : Forces 13 101 11 [1,5,0,0,2,0,0,8,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step175317 : Forces 13 101 12 [1,5,10,0,2,0,0,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step175318 : Forces 13 101 12 [1,5,10,11,2,0,0,8,9,0,3,4] [] Required := by
  refine priced 10000 [(294,p 0x32629231482a99262873103186),(294,p 0x19314916a4134483143988),(294,p 0x19314916a4134483143188),(589,p 0x64a52489e398a)] ?_
  decide +kernel

theorem step263386 : Forces 13 101 13 [1,5,10,0,2,11,0,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step263387 : Forces 13 101 13 [1,5,10,12,2,11,0,8,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step406168 : Forces 13 101 15 [1,5,10,0,2,11,12,8,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406169 : Forces 13 101 15 [1,5,10,14,2,11,12,8,9,0,3,4] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step406170 : Forces 13 101 15 [1,5,10,0,2,11,12,8,9,14,3,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step353657 : Forces 13 101 14 [1,5,10,0,2,11,12,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step406168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263388 : Forces 13 101 13 [1,5,10,0,2,11,12,8,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step353657
  decide +kernel

theorem step263389 : Forces 13 101 13 [1,5,10,0,2,11,0,8,9,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175319 : Forces 13 101 12 [1,5,10,0,2,11,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step263386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263387⟩, True.intro⟩, True.intro⟩, step263388⟩, True.intro⟩, True.intro⟩, step263389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263390 : Forces 13 101 13 [1,5,10,0,2,0,11,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263391 : Forces 13 101 13 [1,5,10,12,2,0,11,8,9,0,3,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step353658 : Forces 13 101 14 [1,5,10,0,2,12,11,8,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step353659 : Forces 13 101 14 [1,5,10,13,2,12,11,8,9,0,3,4] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step353660 : Forces 13 101 14 [1,5,10,0,2,12,11,8,9,13,3,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263392 : Forces 13 101 13 [1,5,10,0,2,12,11,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step353658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263393 : Forces 13 101 13 [1,5,10,0,2,0,11,8,9,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175320 : Forces 13 101 12 [1,5,10,0,2,0,11,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step263390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263391⟩, True.intro⟩, step263392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175321 : Forces 13 101 12 [1,5,10,0,2,0,0,8,9,11,3,4] [] Required := by
  refine priced 2 [(1,p 0xf3463142908)] ?_
  decide +kernel

theorem step108689 : Forces 13 101 11 [1,5,10,0,2,0,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step175317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175318⟩, True.intro⟩, step175319⟩, step175320⟩, True.intro⟩, True.intro⟩, step175321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108690 : Forces 13 101 11 [1,5,0,10,2,0,0,8,9,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step175322 : Forces 13 101 12 [1,5,0,0,2,10,0,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step175323 : Forces 13 101 12 [1,5,11,0,2,10,0,8,9,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175324 : Forces 13 101 12 [1,5,0,11,2,10,0,8,9,0,3,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step353661 : Forces 13 101 14 [1,5,0,0,2,10,11,8,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353662 : Forces 13 101 14 [1,5,13,0,2,10,11,8,9,0,3,4] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step353663 : Forces 13 101 14 [1,5,0,13,2,10,11,8,9,0,3,4] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step353664 : Forces 13 101 14 [1,5,0,0,2,10,11,8,9,13,3,4] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step263394 : Forces 13 101 13 [1,5,0,0,2,10,11,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step353661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353662⟩, step353663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175325 : Forces 13 101 12 [1,5,0,0,2,10,11,8,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263394
  decide +kernel

theorem step353665 : Forces 13 101 14 [1,5,0,0,2,10,0,8,9,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step353666 : Forces 13 101 14 [1,5,13,0,2,10,0,8,9,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353667 : Forces 13 101 14 [1,5,0,13,2,10,0,8,9,11,3,4] [] Required := by
  refine priced 1 [(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step353668 : Forces 13 101 14 [1,5,0,0,2,10,13,8,9,11,3,4] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step263395 : Forces 13 101 13 [1,5,0,0,2,10,0,8,9,11,3,4] [] Required := by
  refine splitGap ?_ step353665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353666⟩, step353667⟩, True.intro⟩, True.intro⟩, step353668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175326 : Forces 13 101 12 [1,5,0,0,2,10,0,8,9,11,3,4] [] Required := by
  refine advance 4 6 ?_ step263395
  decide +kernel

theorem step108691 : Forces 13 101 11 [1,5,0,0,2,10,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step175322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175323⟩, step175324⟩, True.intro⟩, True.intro⟩, step175325⟩, True.intro⟩, True.intro⟩, step175326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175327 : Forces 13 101 12 [1,5,0,0,2,0,10,8,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step175328 : Forces 13 101 12 [1,5,11,0,2,0,10,8,9,0,3,4] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step175329 : Forces 13 101 12 [1,5,0,11,2,0,10,8,9,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step263396 : Forces 13 101 13 [1,5,0,0,2,11,10,8,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step263397 : Forces 13 101 13 [1,5,12,0,2,11,10,8,9,0,3,4] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step263398 : Forces 13 101 13 [1,5,0,12,2,11,10,8,9,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step263399 : Forces 13 101 13 [1,5,0,0,2,11,10,8,9,12,3,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step175330 : Forces 13 101 12 [1,5,0,0,2,11,10,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step263396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263397⟩, step263398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175331 : Forces 13 101 12 [1,5,0,0,2,0,10,8,9,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step108692 : Forces 13 101 11 [1,5,0,0,2,0,10,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step175327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175328⟩, step175329⟩, True.intro⟩, step175330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108693 : Forces 13 101 11 [1,5,0,0,2,0,0,8,9,10,3,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56586 : Forces 13 101 10 [1,5,0,0,2,0,0,8,9,0,3,4] [] Required := by
  refine splitGap ?_ step108688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108689⟩, step108690⟩, True.intro⟩, step108691⟩, step108692⟩, True.intro⟩, True.intro⟩, step108693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108694 : Forces 13 101 11 [1,5,0,0,2,0,0,8,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step108695 : Forces 13 101 11 [1,5,10,0,2,0,0,8,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step108696 : Forces 13 101 11 [1,5,0,10,2,0,0,8,0,9,3,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step108697 : Forces 13 101 11 [1,5,0,0,2,10,0,8,0,9,3,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step175332 : Forces 13 101 12 [1,5,0,0,2,0,10,8,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175333 : Forces 13 101 12 [1,5,11,0,2,0,10,8,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step175334 : Forces 13 101 12 [1,5,0,11,2,0,10,8,0,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x64c4a04a4e44831439882c518828c2),(1,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step175335 : Forces 13 101 12 [1,5,0,0,2,11,10,8,0,9,3,4] [] Required := by
  refine priced 4 [(1,p 0xa92940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step175336 : Forces 13 101 12 [1,5,0,0,2,0,10,8,11,9,3,4] [] Required := by
  refine priced 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step108698 : Forces 13 101 11 [1,5,0,0,2,0,10,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step175332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175333⟩, step175334⟩, True.intro⟩, step175335⟩, True.intro⟩, True.intro⟩, step175336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108699 : Forces 13 101 11 [1,5,0,0,2,0,0,8,10,9,3,4] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] ?_
  decide +kernel

theorem step56587 : Forces 13 101 10 [1,5,0,0,2,0,0,8,0,9,3,4] [] Required := by
  refine splitGap ?_ step108694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108695⟩, step108696⟩, True.intro⟩, step108697⟩, step108698⟩, True.intro⟩, step108699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25660 : Forces 13 101 9 [1,5,0,0,2,0,0,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step56581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56582⟩, step56583⟩, True.intro⟩, step56584⟩, step56585⟩, True.intro⟩, step56586⟩, step56587⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
