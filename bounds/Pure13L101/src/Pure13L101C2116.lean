import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9715 : Forces 13 101 7 [2,0,0,0,1,0,0,5,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step98778 : Forces 13 101 10 [2,6,0,0,1,0,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164849 : Forces 13 101 11 [2,6,9,0,1,0,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step164850 : Forces 13 101 11 [2,6,9,10,1,0,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step348304 : Forces 13 101 13 [2,6,9,0,1,10,0,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348305 : Forces 13 101 13 [2,6,9,12,1,10,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348306 : Forces 13 101 13 [2,6,9,0,1,10,12,5,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step348307 : Forces 13 101 13 [2,6,9,0,1,10,0,5,12,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step348308 : Forces 13 101 13 [2,6,9,0,1,10,0,5,0,12,4,3] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step252061 : Forces 13 101 12 [2,6,9,0,1,10,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step348304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348305⟩, True.intro⟩, True.intro⟩, step348306⟩, True.intro⟩, step348307⟩, step348308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164851 : Forces 13 101 11 [2,6,9,0,1,10,0,5,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step252061
  decide +kernel

theorem step164852 : Forces 13 101 11 [2,6,9,0,1,0,10,5,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step164853 : Forces 13 101 11 [2,6,9,0,1,0,0,5,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step164854 : Forces 13 101 11 [2,6,9,0,1,0,0,5,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98779 : Forces 13 101 10 [2,6,9,0,1,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step164849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164850⟩, True.intro⟩, step164851⟩, step164852⟩, True.intro⟩, step164853⟩, step164854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98780 : Forces 13 101 10 [2,6,0,9,1,0,0,5,0,0,4,3] [] Required := by
  refine priced 28 [(1,p 0x32c9894134c8314418834518828c2),(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step252062 : Forces 13 101 12 [2,6,0,0,1,9,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348309 : Forces 13 101 13 [2,6,11,0,1,9,0,5,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step348310 : Forces 13 101 13 [2,6,11,12,1,9,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step348311 : Forces 13 101 13 [2,6,11,0,1,9,12,5,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step348312 : Forces 13 101 13 [2,6,11,0,1,9,0,5,12,0,4,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step348313 : Forces 13 101 13 [2,6,11,0,1,9,0,5,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step252063 : Forces 13 101 12 [2,6,11,0,1,9,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step348309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348310⟩, True.intro⟩, True.intro⟩, step348311⟩, True.intro⟩, step348312⟩, step348313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252064 : Forces 13 101 12 [2,6,0,11,1,9,0,5,0,0,4,3] [] Required := by
  refine priced 9999 [(533,p 0x1964c4a0a94730939441c834618830c2),(267,p 0x1964c4a0992730839439c834618830c2),(133,p 0xcaa4a5044839839ca1c318818c2)] ?_
  decide +kernel

theorem step252065 : Forces 13 101 12 [2,6,0,0,1,9,11,5,0,0,4,3] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a0624e292612929134618828c2),(362,p 0x1964c4a0524e252612929134618828c2),(120,p 0x1964c4a0524e25261292912c518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step252066 : Forces 13 101 12 [2,6,0,0,1,9,0,5,11,0,4,3] [] Required := by
  refine priced 10005 [(435,p 0x19314918a41724e612728f34618828c2),(435,p 0x19314918a41524e612728f34518828c2),(869,p 0xa52818c6)] ?_
  decide +kernel

theorem step348314 : Forces 13 101 13 [2,6,0,0,1,9,0,5,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348315 : Forces 13 101 13 [2,6,12,0,1,9,0,5,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step348316 : Forces 13 101 13 [2,6,0,12,1,9,0,5,0,11,4,3] [] Required := by
  refine priced 125 [(8,p 0x64c4a0a94730939441c834618830c2),(2,p 0x64c4a0990730839439c834618830c2),(1,p 0x2a4a5044839839ca24418818c2)] ?_
  decide +kernel

theorem step348317 : Forces 13 101 13 [2,6,0,0,1,9,12,5,0,11,4,3] [] Required := by
  refine priced 16 [(1,p 0x64c4a0524e252612929134518828c2),(2,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step348318 : Forces 13 101 13 [2,6,0,0,1,9,0,5,12,11,4,3] [] Required := by
  refine priced 11 [(1,p 0x1524e612728f34518828c2)] ?_
  decide +kernel

theorem step252067 : Forces 13 101 12 [2,6,0,0,1,9,0,5,0,11,4,3] [] Required := by
  refine splitGap ?_ step348314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348315⟩, step348316⟩, True.intro⟩, True.intro⟩, step348317⟩, True.intro⟩, step348318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164855 : Forces 13 101 11 [2,6,0,0,1,9,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step252062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252063⟩, step252064⟩, True.intro⟩, True.intro⟩, step252065⟩, True.intro⟩, step252066⟩, step252067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98781 : Forces 13 101 10 [2,6,0,0,1,9,0,5,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step164855
  decide +kernel

theorem step164856 : Forces 13 101 11 [2,6,0,0,1,0,9,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252068 : Forces 13 101 12 [2,6,10,0,1,0,9,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step252069 : Forces 13 101 12 [2,6,10,11,1,0,9,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step252070 : Forces 13 101 12 [2,6,10,0,1,11,9,5,0,0,4,3] [] Required := by
  refine priced 25 [(1,p 0xcb26250292712930949488e41862083102),(5,p 0x194c94a02908),(3,p 0x4a52)] ?_
  decide +kernel

theorem step252071 : Forces 13 101 12 [2,6,10,0,1,0,9,5,11,0,4,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step252072 : Forces 13 101 12 [2,6,10,0,1,0,9,5,0,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step164857 : Forces 13 101 11 [2,6,10,0,1,0,9,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step252068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252069⟩, True.intro⟩, step252070⟩, True.intro⟩, True.intro⟩, step252071⟩, step252072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164858 : Forces 13 101 11 [2,6,0,10,1,0,9,5,0,0,4,3] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a05a4e4c8314418834618828c2),(435,p 0x1964c4a04a4e44831439882c518828c2),(434,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step164859 : Forces 13 101 11 [2,6,0,0,1,10,9,5,0,0,4,3] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164860 : Forces 13 101 11 [2,6,0,0,1,0,9,5,10,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step164861 : Forces 13 101 11 [2,6,0,0,1,0,9,5,0,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step98782 : Forces 13 101 10 [2,6,0,0,1,0,9,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step164856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164857⟩, step164858⟩, True.intro⟩, step164859⟩, True.intro⟩, True.intro⟩, step164860⟩, step164861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98783 : Forces 13 101 10 [2,6,0,0,1,0,0,5,9,0,4,3] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step164862 : Forces 13 101 11 [2,6,0,0,1,0,0,5,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step164863 : Forces 13 101 11 [2,6,10,0,1,0,0,5,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step164864 : Forces 13 101 11 [2,6,0,10,1,0,0,5,0,9,4,3] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step348319 : Forces 13 101 13 [2,6,0,0,1,10,0,5,0,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step348320 : Forces 13 101 13 [2,6,12,0,1,10,0,5,0,9,4,3] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step348321 : Forces 13 101 13 [2,6,0,12,1,10,0,5,0,9,4,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step431842 : Forces 13 101 15 [2,6,0,0,1,10,12,5,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step431843 : Forces 13 101 15 [2,6,14,0,1,10,12,5,0,9,4,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step431844 : Forces 13 101 15 [2,6,0,14,1,10,12,5,0,9,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step431845 : Forces 13 101 15 [2,6,0,0,1,10,12,5,14,9,4,3] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step403404 : Forces 13 101 14 [2,6,0,0,1,10,12,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step431842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431843⟩, step431844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348322 : Forces 13 101 13 [2,6,0,0,1,10,12,5,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step403404
  decide +kernel

theorem step348323 : Forces 13 101 13 [2,6,0,0,1,10,0,5,12,9,4,3] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d2c518828c2),(715,p 0x1320e610728d2c318818c2)] ?_
  decide +kernel

theorem step252073 : Forces 13 101 12 [2,6,0,0,1,10,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step348319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348320⟩, step348321⟩, True.intro⟩, True.intro⟩, step348322⟩, True.intro⟩, step348323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164865 : Forces 13 101 11 [2,6,0,0,1,10,0,5,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step252073
  decide +kernel

theorem step252074 : Forces 13 101 12 [2,6,0,0,1,0,10,5,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step252075 : Forces 13 101 12 [2,6,11,0,1,0,10,5,0,9,4,3] [] Required := by
  refine priced 10003 [(667,p 0x64c4a0524e44831468a41852082902),(1333,p 0x264a503c63142908),(667,p 0x4a523463142908)] ?_
  decide +kernel

theorem step252076 : Forces 13 101 12 [2,6,0,11,1,0,10,5,0,9,4,3] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831441882c518828c2),(527,p 0x64b4a04a4e44831439882c518828c2),(526,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step252077 : Forces 13 101 12 [2,6,0,0,1,11,10,5,0,9,4,3] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e252612929134518828c2),(3,p 0x992940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step252078 : Forces 13 101 12 [2,6,0,0,1,0,10,5,11,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step164866 : Forces 13 101 11 [2,6,0,0,1,0,10,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step252074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252075⟩, step252076⟩, True.intro⟩, step252077⟩, True.intro⟩, True.intro⟩, step252078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164867 : Forces 13 101 11 [2,6,0,0,1,0,0,5,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step98784 : Forces 13 101 10 [2,6,0,0,1,0,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step164862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164863⟩, step164864⟩, True.intro⟩, step164865⟩, step164866⟩, True.intro⟩, step164867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48362 : Forces 13 101 9 [2,6,0,0,1,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step98778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98779⟩, step98780⟩, True.intro⟩, step98781⟩, step98782⟩, True.intro⟩, step98783⟩, step98784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21167 : Forces 13 101 8 [2,6,0,0,1,0,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48362
  decide +kernel

theorem step9716 : Forces 13 101 7 [2,6,0,0,1,0,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21167
  decide +kernel

theorem step48363 : Forces 13 101 9 [2,0,6,0,1,0,0,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step98785 : Forces 13 101 10 [2,8,6,0,1,0,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step98786 : Forces 13 101 10 [2,8,6,9,1,0,0,5,0,0,4,3] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step98787 : Forces 13 101 10 [2,8,6,0,1,9,0,5,0,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step98788 : Forces 13 101 10 [2,8,6,0,1,0,9,5,0,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step98789 : Forces 13 101 10 [2,8,6,0,1,0,0,5,9,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step98790 : Forces 13 101 10 [2,8,6,0,1,0,0,5,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step48364 : Forces 13 101 9 [2,8,6,0,1,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step98785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98786⟩, True.intro⟩, step98787⟩, step98788⟩, True.intro⟩, step98789⟩, step98790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48365 : Forces 13 101 9 [2,0,6,8,1,0,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step48366 : Forces 13 101 9 [2,0,6,0,1,8,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(323,p 0x32c98941524e612728f18831a2882),(161,p 0x32c98941524e612728d1883162882),(322,p 0x32c98941320e610728d1883162882),(646,p 0xca64a5044739839ca14840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step98791 : Forces 13 101 10 [2,0,6,0,1,0,8,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step164868 : Forces 13 101 11 [2,9,6,0,1,0,8,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step164869 : Forces 13 101 11 [2,9,6,10,1,0,8,5,0,0,4,3] [] Required := by
  refine collision 0 2 3 5 11 ?_
  decide +kernel

theorem step164870 : Forces 13 101 11 [2,9,6,0,1,10,8,5,0,0,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step164871 : Forces 13 101 11 [2,9,6,0,1,0,8,5,10,0,4,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step164872 : Forces 13 101 11 [2,9,6,0,1,0,8,5,0,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98792 : Forces 13 101 10 [2,9,6,0,1,0,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step164868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164869⟩, True.intro⟩, step164870⟩, True.intro⟩, True.intro⟩, step164871⟩, step164872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98793 : Forces 13 101 10 [2,0,6,9,1,0,8,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step98794 : Forces 13 101 10 [2,0,6,0,1,9,8,5,0,0,4,3] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e2d2612929120831a3082),(139,p 0x653252812938b1483122082),(416,p 0x653252812938b10830e1882),(139,p 0x32992940b10830e1882),(139,p 0xca64a5014840e1882),(556,p 0xca64a5010840e1882)] ?_
  decide +kernel

theorem step98795 : Forces 13 101 10 [2,0,6,0,1,0,8,5,9,0,4,3] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98796 : Forces 13 101 10 [2,0,6,0,1,0,8,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48367 : Forces 13 101 9 [2,0,6,0,1,0,8,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step98791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98792⟩, True.intro⟩, step98793⟩, True.intro⟩, step98794⟩, True.intro⟩, True.intro⟩, step98795⟩, step98796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48368 : Forces 13 101 9 [2,0,6,0,1,0,0,5,8,0,4,3] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48369 : Forces 13 101 9 [2,0,6,0,1,0,0,5,0,8,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step21168 : Forces 13 101 8 [2,0,6,0,1,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step48363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48364⟩, True.intro⟩, step48365⟩, True.intro⟩, step48366⟩, step48367⟩, True.intro⟩, step48368⟩, step48369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9717 : Forces 13 101 7 [2,0,6,0,1,0,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21168
  decide +kernel

theorem step9718 : Forces 13 101 7 [2,0,0,6,1,0,0,5,0,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9719 : Forces 13 101 7 [2,0,0,0,1,6,0,5,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9720 : Forces 13 101 7 [2,0,0,0,1,0,6,5,0,0,4,3] [] Required := by
  refine priced 9998 [(714,p 0x659312818939324c52279a2882),(1429,p 0xa52838a1082),(714,p 0x1084)] ?_
  decide +kernel

theorem step9721 : Forces 13 101 7 [2,0,0,0,1,0,0,5,6,0,4,3] [] Required := by
  refine priced 10000 [(333,p 0x64c52462905d524c51e6962882),(334,p 0x64c52462904d320c51e5962882),(333,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step9722 : Forces 13 101 7 [2,0,0,0,1,0,0,5,0,6,4,3] [] Required := by
  refine priced 9998 [(784,p 0x32625055120c51e6962882),(196,p 0x3262504d120c51a58e1882),(196,p 0x264a5044d18c51638e1882),(589,p 0x1134631438a1082)] ?_
  decide +kernel

theorem step3807 : Forces 13 101 6 [2,0,0,0,1,0,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step9715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9716⟩, step9717⟩, step9718⟩, True.intro⟩, step9719⟩, step9720⟩, True.intro⟩, step9721⟩, step9722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9723 : Forces 13 101 7 [2,0,0,0,1,0,0,0,5,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d320c51e5962882),(1,p 0xc98a4934d11cc51a4922082),(1,p 0x18a51344f18c51638e1882)] ?_
  decide +kernel

theorem step98797 : Forces 13 101 10 [2,6,0,0,1,0,0,0,5,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step164873 : Forces 13 101 11 [2,6,9,0,1,0,0,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step164874 : Forces 13 101 11 [2,6,9,10,1,0,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step348324 : Forces 13 101 13 [2,6,9,0,1,10,0,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step348325 : Forces 13 101 13 [2,6,9,12,1,10,0,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step403405 : Forces 13 101 14 [2,6,9,0,1,10,12,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403406 : Forces 13 101 14 [2,6,9,13,1,10,12,0,5,0,4,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step431846 : Forces 13 101 15 [2,6,9,0,1,10,12,13,5,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431847 : Forces 13 101 15 [2,6,9,14,1,10,12,13,5,0,4,3] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step431848 : Forces 13 101 15 [2,6,9,0,1,10,12,13,5,14,4,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step403407 : Forces 13 101 14 [2,6,9,0,1,10,12,13,5,0,4,3] [] Required := by
  refine splitGap ?_ step431846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403408 : Forces 13 101 14 [2,6,9,0,1,10,12,0,5,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step348326 : Forces 13 101 13 [2,6,9,0,1,10,12,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step403405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403407⟩, True.intro⟩, step403408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348327 : Forces 13 101 13 [2,6,9,0,1,10,0,12,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step348328 : Forces 13 101 13 [2,6,9,0,1,10,0,0,5,12,4,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step252079 : Forces 13 101 12 [2,6,9,0,1,10,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step348324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step348325⟩, True.intro⟩, True.intro⟩, step348326⟩, step348327⟩, True.intro⟩, step348328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164875 : Forces 13 101 11 [2,6,9,0,1,10,0,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step252079
  decide +kernel

theorem step252080 : Forces 13 101 12 [2,6,9,0,1,0,10,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252081 : Forces 13 101 12 [2,6,9,11,1,0,10,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403409 : Forces 13 101 14 [2,6,9,0,1,11,10,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403410 : Forces 13 101 14 [2,6,9,13,1,11,10,0,5,0,4,3] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step403411 : Forces 13 101 14 [2,6,9,0,1,11,10,13,5,0,4,3] [] Required := by
  refine priced 10004 [(870,p 0x19314918a40a51c78c41852082902),(217,p 0x64c5242908)] ?_
  decide +kernel

theorem step403412 : Forces 13 101 14 [2,6,9,0,1,11,10,0,5,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step348329 : Forces 13 101 13 [2,6,9,0,1,11,10,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step403409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403411⟩, True.intro⟩, step403412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252082 : Forces 13 101 12 [2,6,9,0,1,11,10,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step348329
  decide +kernel

theorem step252083 : Forces 13 101 12 [2,6,9,0,1,0,10,11,5,0,4,3] [] Required := by
  refine priced 10003 [(323,p 0xc98a48c5205a8e4c931478c41852082902),(322,p 0xc98a48c520528e4c931478c41852082902),(323,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step252084 : Forces 13 101 12 [2,6,9,0,1,0,10,0,5,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step164876 : Forces 13 101 11 [2,6,9,0,1,0,10,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step252080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252081⟩, True.intro⟩, step252082⟩, True.intro⟩, step252083⟩, True.intro⟩, step252084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164877 : Forces 13 101 11 [2,6,9,0,1,0,0,10,5,0,4,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step164878 : Forces 13 101 11 [2,6,9,0,1,0,0,0,5,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step98798 : Forces 13 101 10 [2,6,9,0,1,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step164873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164874⟩, True.intro⟩, step164875⟩, step164876⟩, step164877⟩, True.intro⟩, step164878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98799 : Forces 13 101 10 [2,6,0,9,1,0,0,0,5,0,4,3] [] Required := by
  refine priced 10004 [(122,p 0x3262926534c8314398834518828c2),(488,p 0x3262926534c831439882c518828c2),(366,p 0x32629265344831439882c518828c2),(122,p 0x3262925533c731439882c518828c2),(365,p 0xa52879a318a)] ?_
  decide +kernel

theorem step98800 : Forces 13 101 10 [2,6,0,0,1,9,0,0,5,0,4,3] [] Required := by
  refine priced 10000 [(127,p 0x32629265524e612728f34618828c2),(506,p 0x32629265324e612728f34618828c2),(126,p 0x32629265324e612728f34518828c2),(507,p 0x3262924d11ce60e728b1c318818c2),(253,p 0x739c18c6)] ?_
  decide +kernel

theorem step164879 : Forces 13 101 11 [2,6,0,0,1,0,9,0,5,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step252085 : Forces 13 101 12 [2,6,10,0,1,0,9,0,5,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step252086 : Forces 13 101 12 [2,6,10,11,1,0,9,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step403413 : Forces 13 101 14 [2,6,10,0,1,11,9,0,5,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403414 : Forces 13 101 14 [2,6,10,13,1,11,9,0,5,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step403415 : Forces 13 101 14 [2,6,10,0,1,11,9,13,5,0,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step403416 : Forces 13 101 14 [2,6,10,0,1,11,9,0,5,13,4,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step348330 : Forces 13 101 13 [2,6,10,0,1,11,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step403413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403415⟩, True.intro⟩, step403416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252087 : Forces 13 101 12 [2,6,10,0,1,11,9,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step348330
  decide +kernel

theorem step252088 : Forces 13 101 12 [2,6,10,0,1,0,9,11,5,0,4,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step252089 : Forces 13 101 12 [2,6,10,0,1,0,9,0,5,11,4,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step164880 : Forces 13 101 11 [2,6,10,0,1,0,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step252085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252086⟩, True.intro⟩, step252087⟩, True.intro⟩, step252088⟩, True.intro⟩, step252089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164881 : Forces 13 101 11 [2,6,0,10,1,0,9,0,5,0,4,3] [] Required := by
  refine priced 10000 [(556,p 0x193149324a0e4c831439882c518828c2),(555,p 0x1931492e4a0e44831439882c518828c2),(278,p 0x294a1a318a),(278,p 0x5294)] ?_
  decide +kernel

theorem step348331 : Forces 13 101 13 [2,6,0,0,1,10,9,0,5,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step348332 : Forces 13 101 13 [2,6,12,0,1,10,9,0,5,0,4,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step348333 : Forces 13 101 13 [2,6,0,12,1,10,9,0,5,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x64c524c9883894184a0a34618830c2),(123,p 0x64c524c9283894184a0a34618830c2),(247,p 0x64c524c9283894184a0a34518828c2),(618,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step348334 : Forces 13 101 13 [2,6,0,0,1,10,9,12,5,0,4,3] [] Required := by
  refine priced 21 [(1,p 0x326292314818a38f34518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step348335 : Forces 13 101 13 [2,6,0,0,1,10,9,0,5,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step252090 : Forces 13 101 12 [2,6,0,0,1,10,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step348331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348332⟩, step348333⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348334⟩, True.intro⟩, step348335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164882 : Forces 13 101 11 [2,6,0,0,1,10,9,0,5,0,4,3] [] Required := by
  refine advance 4 6 ?_ step252090
  decide +kernel

theorem step164883 : Forces 13 101 11 [2,6,0,0,1,0,9,10,5,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f34518828c2),(1,p 0x19314918a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step164884 : Forces 13 101 11 [2,6,0,0,1,0,9,0,5,10,4,3] [] Required := by
  refine priced 10000 [(588,p 0x64a41c890628f2c518828c2),(588,p 0x4c941c78e628d2c318818c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98801 : Forces 13 101 10 [2,6,0,0,1,0,9,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step164879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164880⟩, step164881⟩, True.intro⟩, step164882⟩, True.intro⟩, step164883⟩, True.intro⟩, step164884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98802 : Forces 13 101 10 [2,6,0,0,1,0,0,9,5,0,4,3] [] Required := by
  refine priced 49 [(2,p 0x32629231482e992628f34618828c2),(1,p 0x326292314826990628d2c518828c2),(2,p 0x326292314826990628d2c518820c2),(1,p 0xf18c60e18c4)] ?_
  decide +kernel

theorem step98803 : Forces 13 101 10 [2,6,0,0,1,0,0,0,5,9,4,3] [] Required := by
  refine priced 10001 [(625,p 0xcaa890628f2c518828c2),(313,p 0x9a278e628d2c318818c2),(312,p 0x9a278e628d1c318818c2),(625,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step48370 : Forces 13 101 9 [2,6,0,0,1,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step98797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98798⟩, step98799⟩, True.intro⟩, step98800⟩, step98801⟩, step98802⟩, True.intro⟩, step98803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21169 : Forces 13 101 8 [2,6,0,0,1,0,0,0,5,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48370
  decide +kernel

theorem step9724 : Forces 13 101 7 [2,6,0,0,1,0,0,0,5,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21169
  decide +kernel

theorem step9725 : Forces 13 101 7 [2,0,6,0,1,0,0,0,5,0,4,3] [] Required := by
  refine priced 10001 [(313,p 0x64c524caa992628f18831a3082),(312,p 0x64c524caa992628f1883162882),(625,p 0x64c5249a678e628b14830e1882),(1875,p 0x1084)] ?_
  decide +kernel

theorem step9726 : Forces 13 101 7 [2,0,0,6,1,0,0,0,5,0,4,3] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9727 : Forces 13 101 7 [2,0,0,0,1,6,0,0,5,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9728 : Forces 13 101 7 [2,0,0,0,1,0,6,0,5,0,4,3] [] Required := by
  refine priced 9998 [(588,p 0x64c524c96839324c51e7962882),(588,p 0x64c524992838f1cc51a58e1882),(589,p 0x38a1082),(1764,p 0x1084)] ?_
  decide +kernel

theorem step9729 : Forces 13 101 7 [2,0,0,0,1,0,0,6,5,0,4,3] [] Required := by
  refine priced 10000 [(333,p 0x64c52462905d524c51e6962882),(334,p 0x64c52462904d320c51e5962882),(333,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step9730 : Forces 13 101 7 [2,0,0,0,1,0,0,0,5,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x194d320c51e5962882),(1,p 0x134d11cc51a4922082),(1,p 0x1344f18c51638e1882)] ?_
  decide +kernel

theorem step3808 : Forces 13 101 6 [2,0,0,0,1,0,0,0,5,0,4,3] [] Required := by
  refine splitGap ?_ step9723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9724⟩, step9725⟩, step9726⟩, True.intro⟩, step9727⟩, step9728⟩, step9729⟩, True.intro⟩, step9730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3809 : Forces 13 101 6 [2,0,0,0,1,0,0,0,0,5,4,3] [] Required := by
  refine priced 9999 [(63,p 0x6595d120c51e6962882),(570,p 0x65955120c51e6962882),(63,p 0x65955120c51e5962882),(443,p 0x5d344f1cc51638e1882),(127,p 0x55144f1cc51638e1882),(316,p 0x55144d18c51638e1882),(317,p 0x4d144d18c51638a1082),(126,p 0x44f34631438a1082)] ?_
  decide +kernel

theorem step58 : Forces 13 101 3 [0,2,0,0,1,0,0,0,0,0,0,0] [] Required := by
  refine priced 10000 [(294,p 0x1965965955324c51e68a310b),(294,p 0x196596574d120c51e58a310b),(294,p 0x196596574d120c51a58a310b),(589,p 0x1965955344f1cc5163863107),(1176,p 0xc96b583),(2647,p 0x18c603)] ?_
  decide +kernel

theorem step59 : Forces 13 101 3 [0,0,2,0,1,0,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(233,p 0x1965965965528c51e39063cf),(310,p 0x1965965955120c51a31062cb),(38,p 0x1965965555120c51a31062cb),(310,p 0x196596554d120c51629062cb),(39,p 0x196596534d120c51629062cb),(58,p 0x32cb2aa289e398a1c7),(349,p 0x32cae9a279a318a1c7),(1589,p 0xc96b583),(2074,p 0x18c603)] ?_
  decide +kernel

theorem step60 : Forces 13 101 3 [0,0,0,2,1,0,0,0,0,0,0,0] [] Required := by
  refine priced 100 [(1,p 0x196596594d320c510620f3cb),(8,p 0x196596594d320c50e620b2cb),(1,p 0x196596534d120c50e620b2cb),(1,p 0x196596514511cc50c6209249),(46,p 0x18c603)] ?_
  decide +kernel

theorem step61 : Forces 13 101 3 [0,0,0,0,1,2,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(61,p 0x1965965964c39861ca3cf3cf),(106,p 0x196596594c939849ca3cf34d),(580,p 0x196596594c939841ca3cb2cb),(228,p 0x196595d344739839ca3471c7),(301,p 0xcb2ca69a239cc2c71c7),(228,p 0xcb2ca689e39cc2c71c7),(73,p 0x19316b1294871c7),(3548,p 0x18c603)] ?_
  decide +kernel

theorem step62 : Forces 13 101 3 [0,0,0,0,1,0,2,0,0,0,0,0] [] Required := by
  refine priced 40 [(1,p 0x19659659310726498a3cb2cb),(2,p 0x19659655250722418a3cb2cb),(1,p 0x19659653250722418a2cb2c7),(1,p 0x1965955325071e398a2c71c7),(1,p 0x1965955121071e398a2c71c7),(1,p 0x3262d6145),(2,p 0xc96b583),(12,p 0x18c603)] ?_
  decide +kernel

theorem step63 : Forces 13 101 3 [0,0,0,0,1,0,0,2,0,0,0,0] [] Required := by
  refine priced 10000 [(833,p 0x1965964c4a09a6418a3cb2cb),(834,p 0x196594c94a089e318a2c71c7),(3333,p 0x18c603)] ?_
  decide +kernel

theorem step64 : Forces 13 101 3 [0,0,0,0,1,0,0,0,2,0,0,0] [] Required := by
  refine priced 10002 [(247,p 0x19659314932ca6498a3cd34d),(123,p 0x196593149329a6498a3cd34d),(247,p 0x196593149329a6498a3cd2cb),(618,p 0x1965931492699e398a2cb1c7),(4197,p 0x18c603)] ?_
  decide +kernel

theorem step65 : Forces 13 101 3 [0,0,0,0,1,0,0,0,0,2,0,0] [] Required := by
  refine priced 10002 [(75,p 0x1964c5a8cb2aa6418a3cd2cb),(298,p 0x1964c5a8cb2aa6418a3cb2cb),(75,p 0x1964c5a8cb29a6418a3cb2cb),(74,p 0x1964c5a8cb29a2418a3cb2cb),(299,p 0x1964c5a8cb29a2418a34b2cb),(75,p 0x1964c5a8caa8a2418a34b2c7),(149,p 0x1964c5a8aa689e398a3471c7),(373,p 0x1964c5a8aa289e398a2c71c7),(149,p 0x1964c5a89a279e318a2c71c7),(75,p 0x1964c5a839ce145),(149,p 0x6318143),(3209,p 0x18c603)] ?_
  decide +kernel

end Pure13L101
