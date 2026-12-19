import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32853 : Forces 13 101 9 [1,3,0,0,6,7,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step70422 : Forces 13 101 10 [1,3,8,0,6,7,0,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step70423 : Forces 13 101 10 [1,3,8,9,6,7,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step70424 : Forces 13 101 10 [1,3,8,0,6,7,9,5,0,0,0,2] [] Required := by
  refine priced 10007 [(385,p 0x32cb26250312714930a49489041882084102),(769,p 0x6554c94a02108),(1538,p 0x195494a42108),(770,p 0xcaa4a52)] ?_
  decide +kernel

theorem step70425 : Forces 13 101 10 [1,3,8,0,6,7,0,5,9,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step128068 : Forces 13 101 11 [1,3,8,0,6,7,0,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128069 : Forces 13 101 11 [1,3,8,10,6,7,0,5,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128070 : Forces 13 101 11 [1,3,8,0,6,7,10,5,0,9,0,2] [] Required := by
  refine priced 10003 [(435,p 0x19316a326250312714930a49488e41872083902),(217,p 0x3262d45494a02108),(2391,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step128071 : Forces 13 101 11 [1,3,8,0,6,7,0,5,10,9,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step128072 : Forces 13 101 11 [1,3,8,0,6,7,0,5,0,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70426 : Forces 13 101 10 [1,3,8,0,6,7,0,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128069⟩, True.intro⟩, True.intro⟩, step128070⟩, True.intro⟩, step128071⟩, True.intro⟩, step128072⟩, True.intro⟩
  decide +kernel

theorem step70427 : Forces 13 101 10 [1,3,8,0,6,7,0,5,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32854 : Forces 13 101 9 [1,3,8,0,6,7,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70423⟩, True.intro⟩, True.intro⟩, step70424⟩, True.intro⟩, step70425⟩, step70426⟩, step70427⟩, True.intro⟩
  decide +kernel

theorem step32855 : Forces 13 101 9 [1,3,0,8,6,7,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step32856 : Forces 13 101 9 [1,3,0,0,6,7,8,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step32857 : Forces 13 101 9 [1,3,0,0,6,7,0,5,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step70428 : Forces 13 101 10 [1,3,0,0,6,7,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step70429 : Forces 13 101 10 [1,3,9,0,6,7,0,5,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step70430 : Forces 13 101 10 [1,3,0,9,6,7,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step70431 : Forces 13 101 10 [1,3,0,0,6,7,9,5,0,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a0524e292612929134618830c2),(833,p 0x64c5a8a92940d1c318818c2),(417,p 0x64c5a8a92940b1c318818c2),(416,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128073 : Forces 13 101 11 [1,3,0,0,6,7,0,5,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step128074 : Forces 13 101 11 [1,3,10,0,6,7,0,5,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step128075 : Forces 13 101 11 [1,3,0,10,6,7,0,5,9,8,0,2] [] Required := by
  refine priced 12 [(1,p 0x19316a18b48c5a0a94730939439c834618830c2)] ?_
  decide +kernel

theorem step128076 : Forces 13 101 11 [1,3,0,0,6,7,10,5,9,8,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step202567 : Forces 13 101 12 [1,3,0,0,6,7,0,5,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step202568 : Forces 13 101 12 [1,3,11,0,6,7,0,5,9,8,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step202569 : Forces 13 101 12 [1,3,0,11,6,7,0,5,9,8,10,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step202570 : Forces 13 101 12 [1,3,0,0,6,7,11,5,9,8,10,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step128077 : Forces 13 101 11 [1,3,0,0,6,7,0,5,9,8,10,2] [] Required := by
  refine splitGap ?_ step202567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202568⟩, step202569⟩, True.intro⟩, True.intro⟩, step202570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70432 : Forces 13 101 10 [1,3,0,0,6,7,0,5,9,8,0,2] [] Required := by
  refine splitGap ?_ step128073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128074⟩, step128075⟩, True.intro⟩, True.intro⟩, step128076⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128077⟩, True.intro⟩
  decide +kernel

theorem step128078 : Forces 13 101 11 [1,3,0,0,6,7,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128079 : Forces 13 101 11 [1,3,10,0,6,7,0,5,0,8,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step293133 : Forces 13 101 13 [1,3,0,10,6,7,0,5,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293134 : Forces 13 101 13 [1,3,12,10,6,7,0,5,0,8,9,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step293135 : Forces 13 101 13 [1,3,0,10,6,7,12,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step293136 : Forces 13 101 13 [1,3,0,10,6,7,0,5,12,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202571 : Forces 13 101 12 [1,3,0,10,6,7,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step293133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293135⟩, True.intro⟩, step293136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128080 : Forces 13 101 11 [1,3,0,10,6,7,0,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202571
  decide +kernel

theorem step128081 : Forces 13 101 11 [1,3,0,0,6,7,10,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step293137 : Forces 13 101 13 [1,3,0,0,6,7,0,5,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293138 : Forces 13 101 13 [1,3,12,0,6,7,0,5,10,8,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293139 : Forces 13 101 13 [1,3,0,12,6,7,0,5,10,8,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step293140 : Forces 13 101 13 [1,3,0,0,6,7,12,5,10,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202572 : Forces 13 101 12 [1,3,0,0,6,7,0,5,10,8,9,2] [] Required := by
  refine splitGap ?_ step293137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293138⟩, step293139⟩, True.intro⟩, True.intro⟩, step293140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128082 : Forces 13 101 11 [1,3,0,0,6,7,0,5,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202572
  decide +kernel

theorem step70433 : Forces 13 101 10 [1,3,0,0,6,7,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step128078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128079⟩, step128080⟩, True.intro⟩, True.intro⟩, step128081⟩, True.intro⟩, step128082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32858 : Forces 13 101 9 [1,3,0,0,6,7,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70429⟩, step70430⟩, True.intro⟩, True.intro⟩, step70431⟩, True.intro⟩, step70432⟩, True.intro⟩, step70433⟩, True.intro⟩
  decide +kernel

theorem step70434 : Forces 13 101 10 [1,3,0,0,6,7,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step70435 : Forces 13 101 10 [1,3,9,0,6,7,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step70436 : Forces 13 101 10 [1,3,0,9,6,7,0,5,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step202573 : Forces 13 101 12 [1,3,0,0,6,7,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202574 : Forces 13 101 12 [1,3,11,0,6,7,9,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step293141 : Forces 13 101 13 [1,3,0,11,6,7,9,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293142 : Forces 13 101 13 [1,3,12,11,6,7,9,5,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step293143 : Forces 13 101 13 [1,3,0,11,6,7,9,5,12,0,8,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step293144 : Forces 13 101 13 [1,3,0,11,6,7,9,5,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step202575 : Forces 13 101 12 [1,3,0,11,6,7,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step293141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293143⟩, step293144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202576 : Forces 13 101 12 [1,3,0,0,6,7,9,5,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202577 : Forces 13 101 12 [1,3,0,0,6,7,9,5,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step128083 : Forces 13 101 11 [1,3,0,0,6,7,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202574⟩, step202575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202576⟩, step202577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70437 : Forces 13 101 10 [1,3,0,0,6,7,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128083
  decide +kernel

theorem step202578 : Forces 13 101 12 [1,3,0,0,6,7,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step202579 : Forces 13 101 12 [1,3,11,0,6,7,0,5,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step293145 : Forces 13 101 13 [1,3,0,11,6,7,0,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293146 : Forces 13 101 13 [1,3,12,11,6,7,0,5,9,0,8,2] [] Required := by
  refine priced 9999 [(909,p 0xc98a48c520a92730839441c8)] ?_
  decide +kernel

theorem step293147 : Forces 13 101 13 [1,3,0,11,6,7,12,5,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step436905 : Forces 13 101 16 [1,3,0,11,6,7,0,5,9,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436906 : Forces 13 101 16 [1,3,15,11,6,7,0,5,9,12,8,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step436907 : Forces 13 101 16 [1,3,0,11,6,7,15,5,9,12,8,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step415365 : Forces 13 101 15 [1,3,0,11,6,7,0,5,9,12,8,2] [] Required := by
  refine splitGap ?_ step436905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371576 : Forces 13 101 14 [1,3,0,11,6,7,0,5,9,12,8,2] [] Required := by
  refine advance 7 9 ?_ step415365
  decide +kernel

theorem step293148 : Forces 13 101 13 [1,3,0,11,6,7,0,5,9,12,8,2] [] Required := by
  refine advance 4 6 ?_ step371576
  decide +kernel

theorem step202580 : Forces 13 101 12 [1,3,0,11,6,7,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293147⟩, True.intro⟩, True.intro⟩, step293148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293149 : Forces 13 101 13 [1,3,0,0,6,7,11,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293150 : Forces 13 101 13 [1,3,12,0,6,7,11,5,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step293151 : Forces 13 101 13 [1,3,0,12,6,7,11,5,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step293152 : Forces 13 101 13 [1,3,0,0,6,7,11,5,9,12,8,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step202581 : Forces 13 101 12 [1,3,0,0,6,7,11,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293150⟩, step293151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293153 : Forces 13 101 13 [1,3,0,0,6,7,0,5,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step449668 : Forces 13 101 18 [1,3,12,0,6,7,0,5,9,11,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449669 : Forces 13 101 18 [1,3,12,17,6,7,0,5,9,11,8,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step449670 : Forces 13 101 18 [1,3,12,0,6,7,17,5,9,11,8,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step446063 : Forces 13 101 17 [1,3,12,0,6,7,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step449668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449669⟩, True.intro⟩, True.intro⟩, step449670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436908 : Forces 13 101 16 [1,3,12,0,6,7,0,5,9,11,8,2] [] Required := by
  refine advance 0 3 ?_ step446063
  decide +kernel

theorem step415366 : Forces 13 101 15 [1,3,12,0,6,7,0,5,9,11,8,2] [] Required := by
  refine advance 1 3 ?_ step436908
  decide +kernel

theorem step371577 : Forces 13 101 14 [1,3,12,0,6,7,0,5,9,11,8,2] [] Required := by
  refine advance 7 9 ?_ step415366
  decide +kernel

theorem step293154 : Forces 13 101 13 [1,3,12,0,6,7,0,5,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step371577
  decide +kernel

theorem step293155 : Forces 13 101 13 [1,3,0,12,6,7,0,5,9,11,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step293156 : Forces 13 101 13 [1,3,0,0,6,7,12,5,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step202582 : Forces 13 101 12 [1,3,0,0,6,7,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step293153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293154⟩, step293155⟩, True.intro⟩, True.intro⟩, step293156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128084 : Forces 13 101 11 [1,3,0,0,6,7,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step202578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202579⟩, step202580⟩, True.intro⟩, True.intro⟩, step202581⟩, True.intro⟩, True.intro⟩, step202582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70438 : Forces 13 101 10 [1,3,0,0,6,7,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128084
  decide +kernel

theorem step202583 : Forces 13 101 12 [1,3,0,0,6,7,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step293157 : Forces 13 101 13 [1,3,11,0,6,7,0,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step293158 : Forces 13 101 13 [1,3,11,12,6,7,0,5,0,9,8,2] [] Required := by
  refine priced 10001 [(769,p 0x64c4a0990730839439c8),(385,p 0x32625044839841ca),(1538,p 0x39ce)] ?_
  decide +kernel

theorem step293159 : Forces 13 101 13 [1,3,11,0,6,7,12,5,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step293160 : Forces 13 101 13 [1,3,11,0,6,7,0,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202584 : Forces 13 101 12 [1,3,11,0,6,7,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step293157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293158⟩, True.intro⟩, True.intro⟩, step293159⟩, True.intro⟩, step293160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202585 : Forces 13 101 12 [1,3,0,11,6,7,0,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step293161 : Forces 13 101 13 [1,3,0,0,6,7,11,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step293162 : Forces 13 101 13 [1,3,12,0,6,7,11,5,0,9,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step293163 : Forces 13 101 13 [1,3,0,12,6,7,11,5,0,9,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step293164 : Forces 13 101 13 [1,3,0,0,6,7,11,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202586 : Forces 13 101 12 [1,3,0,0,6,7,11,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step293161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293162⟩, step293163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293165 : Forces 13 101 13 [1,3,0,0,6,7,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293166 : Forces 13 101 13 [1,3,12,0,6,7,0,5,11,9,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293167 : Forces 13 101 13 [1,3,0,12,6,7,0,5,11,9,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step293168 : Forces 13 101 13 [1,3,0,0,6,7,12,5,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202587 : Forces 13 101 12 [1,3,0,0,6,7,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step293165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293166⟩, step293167⟩, True.intro⟩, True.intro⟩, step293168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128085 : Forces 13 101 11 [1,3,0,0,6,7,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202584⟩, step202585⟩, True.intro⟩, True.intro⟩, step202586⟩, True.intro⟩, step202587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70439 : Forces 13 101 10 [1,3,0,0,6,7,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128085
  decide +kernel

theorem step32859 : Forces 13 101 9 [1,3,0,0,6,7,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70435⟩, step70436⟩, True.intro⟩, True.intro⟩, step70437⟩, True.intro⟩, step70438⟩, step70439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14590 : Forces 13 101 8 [1,3,0,0,6,7,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32854⟩, step32855⟩, True.intro⟩, True.intro⟩, step32856⟩, True.intro⟩, step32857⟩, step32858⟩, step32859⟩, True.intro⟩
  decide +kernel

theorem step32860 : Forces 13 101 9 [1,3,0,0,6,0,7,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step32861 : Forces 13 101 9 [1,3,8,0,6,0,7,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step70440 : Forces 13 101 10 [1,3,0,8,6,0,7,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step70441 : Forces 13 101 10 [1,3,9,8,6,0,7,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step70442 : Forces 13 101 10 [1,3,0,8,6,9,7,5,0,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x32cb2625031271493094944a4844818840c2),(555,p 0xcb2c98940949c4a4c2c518828c2),(1389,p 0x325294)] ?_
  decide +kernel

theorem step70443 : Forces 13 101 10 [1,3,0,8,6,0,7,5,9,0,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step128086 : Forces 13 101 11 [1,3,0,8,6,0,7,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128087 : Forces 13 101 11 [1,3,10,8,6,0,7,5,0,9,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step128088 : Forces 13 101 11 [1,3,0,8,6,10,7,5,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step128089 : Forces 13 101 11 [1,3,0,8,6,0,7,5,10,9,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step128090 : Forces 13 101 11 [1,3,0,8,6,0,7,5,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70444 : Forces 13 101 10 [1,3,0,8,6,0,7,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128087⟩, True.intro⟩, True.intro⟩, step128088⟩, True.intro⟩, True.intro⟩, step128089⟩, True.intro⟩, step128090⟩, True.intro⟩
  decide +kernel

theorem step128091 : Forces 13 101 11 [1,3,0,8,6,0,7,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128092 : Forces 13 101 11 [1,3,10,8,6,0,7,5,0,0,9,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step128093 : Forces 13 101 11 [1,3,0,8,6,10,7,5,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step128094 : Forces 13 101 11 [1,3,0,8,6,0,7,5,10,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step371578 : Forces 13 101 14 [1,3,0,8,6,0,7,5,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371579 : Forces 13 101 14 [1,3,13,8,6,0,7,5,0,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step371580 : Forces 13 101 14 [1,3,0,8,6,13,7,5,0,10,9,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step371581 : Forces 13 101 14 [1,3,0,8,6,0,7,5,13,10,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step293169 : Forces 13 101 13 [1,3,0,8,6,0,7,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step371578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371579⟩, True.intro⟩, True.intro⟩, step371580⟩, True.intro⟩, True.intro⟩, step371581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202588 : Forces 13 101 12 [1,3,0,8,6,0,7,5,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step293169
  decide +kernel

theorem step128095 : Forces 13 101 11 [1,3,0,8,6,0,7,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step202588
  decide +kernel

theorem step70445 : Forces 13 101 10 [1,3,0,8,6,0,7,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step128091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128092⟩, True.intro⟩, True.intro⟩, step128093⟩, True.intro⟩, True.intro⟩, step128094⟩, step128095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32862 : Forces 13 101 9 [1,3,0,8,6,0,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70441⟩, True.intro⟩, True.intro⟩, step70442⟩, True.intro⟩, True.intro⟩, step70443⟩, step70444⟩, step70445⟩, True.intro⟩
  decide +kernel

theorem step32863 : Forces 13 101 9 [1,3,0,0,6,8,7,5,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step32864 : Forces 13 101 9 [1,3,0,0,6,0,7,5,8,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step70446 : Forces 13 101 10 [1,3,0,0,6,0,7,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step70447 : Forces 13 101 10 [1,3,9,0,6,0,7,5,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step128096 : Forces 13 101 11 [1,3,0,9,6,0,7,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128097 : Forces 13 101 11 [1,3,10,9,6,0,7,5,0,8,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128098 : Forces 13 101 11 [1,3,0,9,6,10,7,5,0,8,0,2] [] Required := by
  refine priced 33 [(1,p 0x19316a326250312714930a4944a483c718838c2),(2,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step128099 : Forces 13 101 11 [1,3,0,9,6,0,7,5,10,8,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step128100 : Forces 13 101 11 [1,3,0,9,6,0,7,5,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70448 : Forces 13 101 10 [1,3,0,9,6,0,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128097⟩, True.intro⟩, True.intro⟩, step128098⟩, True.intro⟩, True.intro⟩, step128099⟩, True.intro⟩, step128100⟩, True.intro⟩
  decide +kernel

theorem step128101 : Forces 13 101 11 [1,3,0,0,6,9,7,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128102 : Forces 13 101 11 [1,3,10,0,6,9,7,5,0,8,0,2] [] Required := by
  refine priced 10003 [(435,p 0x19316a326250312714930a49488e41872083902),(217,p 0x3262d45494a02108),(2391,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step128103 : Forces 13 101 11 [1,3,0,10,6,9,7,5,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step128104 : Forces 13 101 11 [1,3,0,0,6,9,7,5,10,8,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step128105 : Forces 13 101 11 [1,3,0,0,6,9,7,5,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70449 : Forces 13 101 10 [1,3,0,0,6,9,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128102⟩, step128103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128104⟩, True.intro⟩, step128105⟩, True.intro⟩
  decide +kernel

theorem step70450 : Forces 13 101 10 [1,3,0,0,6,0,7,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step128106 : Forces 13 101 11 [1,3,0,0,6,0,7,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step436909 : Forces 13 101 16 [1,3,10,0,6,0,7,5,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step446064 : Forces 13 101 17 [1,3,10,15,6,0,7,5,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step446065 : Forces 13 101 17 [1,3,10,15,6,16,7,5,0,8,9,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step446066 : Forces 13 101 17 [1,3,10,15,6,0,7,5,16,8,9,2] [] Required := by
  refine collision 0 5 8 12 35 ?_
  decide +kernel

theorem step436910 : Forces 13 101 16 [1,3,10,15,6,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step446064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446065⟩, True.intro⟩, True.intro⟩, step446066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446067 : Forces 13 101 17 [1,3,10,0,6,15,7,5,0,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446068 : Forces 13 101 17 [1,3,10,16,6,15,7,5,0,8,9,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step446069 : Forces 13 101 17 [1,3,10,0,6,15,7,5,16,8,9,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step436911 : Forces 13 101 16 [1,3,10,0,6,15,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step446067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446070 : Forces 13 101 17 [1,3,10,0,6,0,7,5,15,8,9,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446071 : Forces 13 101 17 [1,3,10,16,6,0,7,5,15,8,9,2] [] Required := by
  refine collision 2 5 8 11 32 ?_
  decide +kernel

theorem step446072 : Forces 13 101 17 [1,3,10,0,6,16,7,5,15,8,9,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step436912 : Forces 13 101 16 [1,3,10,0,6,0,7,5,15,8,9,2] [] Required := by
  refine splitGap ?_ step446070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446071⟩, True.intro⟩, step446072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415367 : Forces 13 101 15 [1,3,10,0,6,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step436909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436910⟩, True.intro⟩, step436911⟩, True.intro⟩, True.intro⟩, step436912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371582 : Forces 13 101 14 [1,3,10,0,6,0,7,5,0,8,9,2] [] Required := by
  refine advance 0 3 ?_ step415367
  decide +kernel

theorem step293170 : Forces 13 101 13 [1,3,10,0,6,0,7,5,0,8,9,2] [] Required := by
  refine advance 1 3 ?_ step371582
  decide +kernel

theorem step202589 : Forces 13 101 12 [1,3,10,0,6,0,7,5,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step293170
  decide +kernel

theorem step128107 : Forces 13 101 11 [1,3,10,0,6,0,7,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202589
  decide +kernel

theorem step371583 : Forces 13 101 14 [1,3,0,10,6,0,7,5,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step371584 : Forces 13 101 14 [1,3,13,10,6,0,7,5,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371585 : Forces 13 101 14 [1,3,0,10,6,13,7,5,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step371586 : Forces 13 101 14 [1,3,0,10,6,0,7,5,13,8,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step293171 : Forces 13 101 13 [1,3,0,10,6,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step371583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371584⟩, True.intro⟩, True.intro⟩, step371585⟩, True.intro⟩, True.intro⟩, step371586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202590 : Forces 13 101 12 [1,3,0,10,6,0,7,5,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step293171
  decide +kernel

theorem step128108 : Forces 13 101 11 [1,3,0,10,6,0,7,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202590
  decide +kernel

theorem step128109 : Forces 13 101 11 [1,3,0,0,6,10,7,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step128110 : Forces 13 101 11 [1,3,0,0,6,0,7,5,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step70451 : Forces 13 101 10 [1,3,0,0,6,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step128106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128107⟩, step128108⟩, True.intro⟩, step128109⟩, True.intro⟩, True.intro⟩, step128110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32865 : Forces 13 101 9 [1,3,0,0,6,0,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70447⟩, step70448⟩, True.intro⟩, step70449⟩, True.intro⟩, True.intro⟩, step70450⟩, True.intro⟩, step70451⟩, True.intro⟩
  decide +kernel

theorem step70452 : Forces 13 101 10 [1,3,0,0,6,0,7,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step70453 : Forces 13 101 10 [1,3,9,0,6,0,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step202591 : Forces 13 101 12 [1,3,0,9,6,0,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202592 : Forces 13 101 12 [1,3,11,9,6,0,7,5,0,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step371587 : Forces 13 101 14 [1,3,0,9,6,11,7,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371588 : Forces 13 101 14 [1,3,13,9,6,11,7,5,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step371589 : Forces 13 101 14 [1,3,0,9,6,11,7,5,13,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step371590 : Forces 13 101 14 [1,3,0,9,6,11,7,5,0,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step293172 : Forces 13 101 13 [1,3,0,9,6,11,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step371587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371589⟩, step371590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202593 : Forces 13 101 12 [1,3,0,9,6,11,7,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step293172
  decide +kernel

theorem step371591 : Forces 13 101 14 [1,3,0,9,6,0,7,5,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371592 : Forces 13 101 14 [1,3,13,9,6,0,7,5,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step371593 : Forces 13 101 14 [1,3,0,9,6,13,7,5,11,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371594 : Forces 13 101 14 [1,3,0,9,6,0,7,5,11,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293173 : Forces 13 101 13 [1,3,0,9,6,0,7,5,11,0,8,2] [] Required := by
  refine splitGap ?_ step371591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371592⟩, True.intro⟩, True.intro⟩, step371593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202594 : Forces 13 101 12 [1,3,0,9,6,0,7,5,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step293173
  decide +kernel

theorem step371595 : Forces 13 101 14 [1,3,0,9,6,0,7,5,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step415368 : Forces 13 101 15 [1,3,13,9,6,0,7,5,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step415369 : Forces 13 101 15 [1,3,13,9,6,14,7,5,0,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step415370 : Forces 13 101 15 [1,3,13,9,6,0,7,5,14,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371596 : Forces 13 101 14 [1,3,13,9,6,0,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step415368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415369⟩, True.intro⟩, True.intro⟩, step415370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371597 : Forces 13 101 14 [1,3,0,9,6,13,7,5,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step415371 : Forces 13 101 15 [1,3,0,9,6,0,7,5,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415372 : Forces 13 101 15 [1,3,14,9,6,0,7,5,13,11,8,2] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step415373 : Forces 13 101 15 [1,3,0,9,6,14,7,5,13,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step371598 : Forces 13 101 14 [1,3,0,9,6,0,7,5,13,11,8,2] [] Required := by
  refine splitGap ?_ step415371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415372⟩, True.intro⟩, True.intro⟩, step415373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293174 : Forces 13 101 13 [1,3,0,9,6,0,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step371595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371596⟩, True.intro⟩, True.intro⟩, step371597⟩, True.intro⟩, True.intro⟩, step371598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202595 : Forces 13 101 12 [1,3,0,9,6,0,7,5,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step293174
  decide +kernel

theorem step128111 : Forces 13 101 11 [1,3,0,9,6,0,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202592⟩, True.intro⟩, True.intro⟩, step202593⟩, True.intro⟩, True.intro⟩, step202594⟩, step202595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70454 : Forces 13 101 10 [1,3,0,9,6,0,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128111
  decide +kernel

theorem step202596 : Forces 13 101 12 [1,3,0,0,6,9,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202597 : Forces 13 101 12 [1,3,11,0,6,9,7,5,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step371599 : Forces 13 101 14 [1,3,0,11,6,9,7,5,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step371600 : Forces 13 101 14 [1,3,13,11,6,9,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step371601 : Forces 13 101 14 [1,3,0,11,6,9,7,5,13,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371602 : Forces 13 101 14 [1,3,0,11,6,9,7,5,0,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step293175 : Forces 13 101 13 [1,3,0,11,6,9,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step371599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371601⟩, step371602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202598 : Forces 13 101 12 [1,3,0,11,6,9,7,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step293175
  decide +kernel

theorem step202599 : Forces 13 101 12 [1,3,0,0,6,9,7,5,11,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step202600 : Forces 13 101 12 [1,3,0,0,6,9,7,5,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step128112 : Forces 13 101 11 [1,3,0,0,6,9,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202597⟩, step202598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202599⟩, step202600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70455 : Forces 13 101 10 [1,3,0,0,6,9,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128112
  decide +kernel

theorem step202601 : Forces 13 101 12 [1,3,0,0,6,0,7,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step202602 : Forces 13 101 12 [1,3,11,0,6,0,7,5,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step371603 : Forces 13 101 14 [1,3,0,11,6,0,7,5,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step371604 : Forces 13 101 14 [1,3,13,11,6,0,7,5,9,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step371605 : Forces 13 101 14 [1,3,0,11,6,13,7,5,9,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371606 : Forces 13 101 14 [1,3,0,11,6,0,7,5,9,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step293176 : Forces 13 101 13 [1,3,0,11,6,0,7,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step371603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371604⟩, True.intro⟩, True.intro⟩, step371605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202603 : Forces 13 101 12 [1,3,0,11,6,0,7,5,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step293176
  decide +kernel

theorem step371607 : Forces 13 101 14 [1,3,0,0,6,11,7,5,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step371608 : Forces 13 101 14 [1,3,13,0,6,11,7,5,9,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step371609 : Forces 13 101 14 [1,3,0,13,6,11,7,5,9,0,8,2] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40a51c528c34618830c2),(313,p 0x19314918a40a51c528c34518828c2),(313,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step371610 : Forces 13 101 14 [1,3,0,0,6,11,7,5,9,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step293177 : Forces 13 101 13 [1,3,0,0,6,11,7,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step371607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371608⟩, step371609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202604 : Forces 13 101 12 [1,3,0,0,6,11,7,5,9,0,8,2] [] Required := by
  refine advance 6 8 ?_ step293177
  decide +kernel

theorem step202605 : Forces 13 101 12 [1,3,0,0,6,0,7,5,9,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step128113 : Forces 13 101 11 [1,3,0,0,6,0,7,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step202601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202602⟩, step202603⟩, True.intro⟩, step202604⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70456 : Forces 13 101 10 [1,3,0,0,6,0,7,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128113
  decide +kernel

theorem step202606 : Forces 13 101 12 [1,3,0,0,6,0,7,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step371611 : Forces 13 101 14 [1,3,11,0,6,0,7,5,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step371612 : Forces 13 101 14 [1,3,11,13,6,0,7,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step371613 : Forces 13 101 14 [1,3,11,0,6,13,7,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step371614 : Forces 13 101 14 [1,3,11,0,6,0,7,5,13,9,8,2] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step293178 : Forces 13 101 13 [1,3,11,0,6,0,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step371611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step371612⟩, True.intro⟩, step371613⟩, True.intro⟩, True.intro⟩, step371614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202607 : Forces 13 101 12 [1,3,11,0,6,0,7,5,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step293178
  decide +kernel

theorem step202608 : Forces 13 101 12 [1,3,0,11,6,0,7,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step202609 : Forces 13 101 12 [1,3,0,0,6,11,7,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step202610 : Forces 13 101 12 [1,3,0,0,6,0,7,5,11,9,8,2] [] Required := by
  refine priced 10000 [(476,p 0x990628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step128114 : Forces 13 101 11 [1,3,0,0,6,0,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202607⟩, step202608⟩, True.intro⟩, step202609⟩, True.intro⟩, True.intro⟩, step202610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70457 : Forces 13 101 10 [1,3,0,0,6,0,7,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128114
  decide +kernel

theorem step32866 : Forces 13 101 9 [1,3,0,0,6,0,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70453⟩, step70454⟩, True.intro⟩, step70455⟩, True.intro⟩, True.intro⟩, step70456⟩, step70457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14591 : Forces 13 101 8 [1,3,0,0,6,0,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32861⟩, step32862⟩, True.intro⟩, step32863⟩, True.intro⟩, True.intro⟩, step32864⟩, step32865⟩, step32866⟩, True.intro⟩
  decide +kernel

end Pure13L101
