import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32902 : Forces 13 101 9 [1,3,0,0,7,6,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step70548 : Forces 13 101 10 [1,3,8,0,7,6,0,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step70549 : Forces 13 101 10 [1,3,8,9,7,6,0,5,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step70550 : Forces 13 101 10 [1,3,8,0,7,6,9,5,0,0,0,2] [] Required := by
  refine priced 10007 [(385,p 0x32cb26250312714930a49489041882084102),(769,p 0x6554c94a02108),(1538,p 0x195494a42108),(770,p 0xcaa4a52)] ?_
  decide +kernel

theorem step70551 : Forces 13 101 10 [1,3,8,0,7,6,0,5,9,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step128251 : Forces 13 101 11 [1,3,8,0,7,6,0,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step128252 : Forces 13 101 11 [1,3,8,10,7,6,0,5,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step128253 : Forces 13 101 11 [1,3,8,0,7,6,10,5,0,9,0,2] [] Required := by
  refine priced 10003 [(435,p 0x19316a326250312714930a49488e41872083902),(217,p 0x3262d45494a02108),(2391,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step128254 : Forces 13 101 11 [1,3,8,0,7,6,0,5,10,9,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0xc98b50739c2108),(714,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step128255 : Forces 13 101 11 [1,3,8,0,7,6,0,5,0,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step70552 : Forces 13 101 10 [1,3,8,0,7,6,0,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128252⟩, True.intro⟩, True.intro⟩, step128253⟩, True.intro⟩, step128254⟩, True.intro⟩, step128255⟩, True.intro⟩
  decide +kernel

theorem step70553 : Forces 13 101 10 [1,3,8,0,7,6,0,5,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32903 : Forces 13 101 9 [1,3,8,0,7,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step70549⟩, True.intro⟩, True.intro⟩, step70550⟩, True.intro⟩, step70551⟩, step70552⟩, step70553⟩, True.intro⟩
  decide +kernel

theorem step32904 : Forces 13 101 9 [1,3,0,8,7,6,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step32905 : Forces 13 101 9 [1,3,0,0,7,6,8,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step32906 : Forces 13 101 9 [1,3,0,0,7,6,0,5,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step70554 : Forces 13 101 10 [1,3,0,0,7,6,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step70555 : Forces 13 101 10 [1,3,9,0,7,6,0,5,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step70556 : Forces 13 101 10 [1,3,0,9,7,6,0,5,0,8,0,2] [] Required := by
  refine priced 9997 [(417,p 0x3262d464c4a0a94730939441c834618830c2),(416,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step70557 : Forces 13 101 10 [1,3,0,0,7,6,9,5,0,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a0524e292612929134618830c2),(833,p 0x64c5a8a92940d1c318818c2),(417,p 0x64c5a8a92940b1c318818c2),(416,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128256 : Forces 13 101 11 [1,3,0,0,7,6,0,5,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step128257 : Forces 13 101 11 [1,3,10,0,7,6,0,5,9,8,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step128258 : Forces 13 101 11 [1,3,0,10,7,6,0,5,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step128259 : Forces 13 101 11 [1,3,0,0,7,6,10,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step202783 : Forces 13 101 12 [1,3,0,0,7,6,0,5,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step202784 : Forces 13 101 12 [1,3,11,0,7,6,0,5,9,8,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step202785 : Forces 13 101 12 [1,3,0,11,7,6,0,5,9,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step202786 : Forces 13 101 12 [1,3,0,0,7,6,11,5,9,8,10,2] [] Required := by
  refine collision 4 8 8 12 29 ?_
  decide +kernel

theorem step128260 : Forces 13 101 11 [1,3,0,0,7,6,0,5,9,8,10,2] [] Required := by
  refine splitGap ?_ step202783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202784⟩, step202785⟩, True.intro⟩, True.intro⟩, step202786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70558 : Forces 13 101 10 [1,3,0,0,7,6,0,5,9,8,0,2] [] Required := by
  refine splitGap ?_ step128256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128257⟩, step128258⟩, True.intro⟩, True.intro⟩, step128259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128260⟩, True.intro⟩
  decide +kernel

theorem step128261 : Forces 13 101 11 [1,3,0,0,7,6,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128262 : Forces 13 101 11 [1,3,10,0,7,6,0,5,0,8,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step128263 : Forces 13 101 11 [1,3,0,10,7,6,0,5,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step128264 : Forces 13 101 11 [1,3,0,0,7,6,10,5,0,8,9,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step293376 : Forces 13 101 13 [1,3,0,0,7,6,0,5,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293377 : Forces 13 101 13 [1,3,12,0,7,6,0,5,10,8,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293378 : Forces 13 101 13 [1,3,0,12,7,6,0,5,10,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293379 : Forces 13 101 13 [1,3,0,0,7,6,12,5,10,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202787 : Forces 13 101 12 [1,3,0,0,7,6,0,5,10,8,9,2] [] Required := by
  refine splitGap ?_ step293376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293377⟩, step293378⟩, True.intro⟩, True.intro⟩, step293379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128265 : Forces 13 101 11 [1,3,0,0,7,6,0,5,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202787
  decide +kernel

theorem step70559 : Forces 13 101 10 [1,3,0,0,7,6,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step128261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128262⟩, step128263⟩, True.intro⟩, True.intro⟩, step128264⟩, True.intro⟩, step128265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32907 : Forces 13 101 9 [1,3,0,0,7,6,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70555⟩, step70556⟩, True.intro⟩, True.intro⟩, step70557⟩, True.intro⟩, step70558⟩, True.intro⟩, step70559⟩, True.intro⟩
  decide +kernel

theorem step70560 : Forces 13 101 10 [1,3,0,0,7,6,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step70561 : Forces 13 101 10 [1,3,9,0,7,6,0,5,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step202788 : Forces 13 101 12 [1,3,0,9,7,6,0,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202789 : Forces 13 101 12 [1,3,11,9,7,6,0,5,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step202790 : Forces 13 101 12 [1,3,0,9,7,6,11,5,0,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step202791 : Forces 13 101 12 [1,3,0,9,7,6,0,5,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step293380 : Forces 13 101 13 [1,3,0,9,7,6,0,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293381 : Forces 13 101 13 [1,3,12,9,7,6,0,5,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step415393 : Forces 13 101 15 [1,3,0,9,7,6,12,5,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415394 : Forces 13 101 15 [1,3,14,9,7,6,12,5,0,11,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415395 : Forces 13 101 15 [1,3,0,9,7,6,12,5,14,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371696 : Forces 13 101 14 [1,3,0,9,7,6,12,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step415393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293382 : Forces 13 101 13 [1,3,0,9,7,6,12,5,0,11,8,2] [] Required := by
  refine advance 4 6 ?_ step371696
  decide +kernel

theorem step415396 : Forces 13 101 15 [1,3,0,9,7,6,0,5,12,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step415397 : Forces 13 101 15 [1,3,14,9,7,6,0,5,12,11,8,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step415398 : Forces 13 101 15 [1,3,0,9,7,6,14,5,12,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step371697 : Forces 13 101 14 [1,3,0,9,7,6,0,5,12,11,8,2] [] Required := by
  refine splitGap ?_ step415396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293383 : Forces 13 101 13 [1,3,0,9,7,6,0,5,12,11,8,2] [] Required := by
  refine advance 4 6 ?_ step371697
  decide +kernel

theorem step202792 : Forces 13 101 12 [1,3,0,9,7,6,0,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step293380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293382⟩, True.intro⟩, step293383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128266 : Forces 13 101 11 [1,3,0,9,7,6,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202790⟩, True.intro⟩, step202791⟩, step202792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70562 : Forces 13 101 10 [1,3,0,9,7,6,0,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128266
  decide +kernel

theorem step202793 : Forces 13 101 12 [1,3,0,0,7,6,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202794 : Forces 13 101 12 [1,3,11,0,7,6,9,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step202795 : Forces 13 101 12 [1,3,0,11,7,6,9,5,0,0,8,2] [] Required := by
  refine priced 10006 [(556,p 0x659312816938a4984a4a34618830c2),(1111,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step202796 : Forces 13 101 12 [1,3,0,0,7,6,9,5,11,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x64c5246290294714a31134618830c2),(5,p 0xc94a48d1c318818c2),(2,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step202797 : Forces 13 101 12 [1,3,0,0,7,6,9,5,0,11,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938d1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step128267 : Forces 13 101 11 [1,3,0,0,7,6,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202794⟩, step202795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202796⟩, step202797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70563 : Forces 13 101 10 [1,3,0,0,7,6,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128267
  decide +kernel

theorem step202798 : Forces 13 101 12 [1,3,0,0,7,6,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step202799 : Forces 13 101 12 [1,3,11,0,7,6,0,5,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step293384 : Forces 13 101 13 [1,3,0,11,7,6,0,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293385 : Forces 13 101 13 [1,3,12,11,7,6,0,5,9,0,8,2] [] Required := by
  refine priced 9999 [(909,p 0xc98a48c520a92730839441c8)] ?_
  decide +kernel

theorem step293386 : Forces 13 101 13 [1,3,0,11,7,6,12,5,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step436917 : Forces 13 101 16 [1,3,0,11,7,6,0,5,9,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436918 : Forces 13 101 16 [1,3,15,11,7,6,0,5,9,12,8,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step436919 : Forces 13 101 16 [1,3,0,11,7,6,15,5,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step415399 : Forces 13 101 15 [1,3,0,11,7,6,0,5,9,12,8,2] [] Required := by
  refine splitGap ?_ step436917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371698 : Forces 13 101 14 [1,3,0,11,7,6,0,5,9,12,8,2] [] Required := by
  refine advance 7 9 ?_ step415399
  decide +kernel

theorem step293387 : Forces 13 101 13 [1,3,0,11,7,6,0,5,9,12,8,2] [] Required := by
  refine advance 4 6 ?_ step371698
  decide +kernel

theorem step202800 : Forces 13 101 12 [1,3,0,11,7,6,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293386⟩, True.intro⟩, True.intro⟩, step293387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293388 : Forces 13 101 13 [1,3,0,0,7,6,11,5,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293389 : Forces 13 101 13 [1,3,12,0,7,6,11,5,9,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step293390 : Forces 13 101 13 [1,3,0,12,7,6,11,5,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step293391 : Forces 13 101 13 [1,3,0,0,7,6,11,5,9,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step202801 : Forces 13 101 12 [1,3,0,0,7,6,11,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step293388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293389⟩, step293390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293392 : Forces 13 101 13 [1,3,0,0,7,6,0,5,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step449679 : Forces 13 101 18 [1,3,12,0,7,6,0,5,9,11,8,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449680 : Forces 13 101 18 [1,3,12,17,7,6,0,5,9,11,8,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step449681 : Forces 13 101 18 [1,3,12,0,7,6,17,5,9,11,8,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step446081 : Forces 13 101 17 [1,3,12,0,7,6,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step449679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449680⟩, True.intro⟩, True.intro⟩, step449681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436920 : Forces 13 101 16 [1,3,12,0,7,6,0,5,9,11,8,2] [] Required := by
  refine advance 0 3 ?_ step446081
  decide +kernel

theorem step415400 : Forces 13 101 15 [1,3,12,0,7,6,0,5,9,11,8,2] [] Required := by
  refine advance 1 3 ?_ step436920
  decide +kernel

theorem step371699 : Forces 13 101 14 [1,3,12,0,7,6,0,5,9,11,8,2] [] Required := by
  refine advance 7 9 ?_ step415400
  decide +kernel

theorem step293393 : Forces 13 101 13 [1,3,12,0,7,6,0,5,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step371699
  decide +kernel

theorem step293394 : Forces 13 101 13 [1,3,0,12,7,6,0,5,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step293395 : Forces 13 101 13 [1,3,0,0,7,6,12,5,9,11,8,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step202802 : Forces 13 101 12 [1,3,0,0,7,6,0,5,9,11,8,2] [] Required := by
  refine splitGap ?_ step293392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293393⟩, step293394⟩, True.intro⟩, True.intro⟩, step293395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128268 : Forces 13 101 11 [1,3,0,0,7,6,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step202798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202799⟩, step202800⟩, True.intro⟩, True.intro⟩, step202801⟩, True.intro⟩, True.intro⟩, step202802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70564 : Forces 13 101 10 [1,3,0,0,7,6,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128268
  decide +kernel

theorem step202803 : Forces 13 101 12 [1,3,0,0,7,6,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step293396 : Forces 13 101 13 [1,3,11,0,7,6,0,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step293397 : Forces 13 101 13 [1,3,11,12,7,6,0,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293398 : Forces 13 101 13 [1,3,11,0,7,6,12,5,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step293399 : Forces 13 101 13 [1,3,11,0,7,6,0,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202804 : Forces 13 101 12 [1,3,11,0,7,6,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step293396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293397⟩, True.intro⟩, True.intro⟩, step293398⟩, True.intro⟩, step293399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293400 : Forces 13 101 13 [1,3,0,11,7,6,0,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293401 : Forces 13 101 13 [1,3,12,11,7,6,0,5,0,9,8,2] [] Required := by
  refine priced 17 [(1,p 0x64c4a0992730839439c8),(1,p 0x64a4a0990730839439c8)] ?_
  decide +kernel

theorem step293402 : Forces 13 101 13 [1,3,0,11,7,6,12,5,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step293403 : Forces 13 101 13 [1,3,0,11,7,6,0,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202805 : Forces 13 101 12 [1,3,0,11,7,6,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step293400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293402⟩, True.intro⟩, step293403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202806 : Forces 13 101 12 [1,3,0,0,7,6,11,5,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step293404 : Forces 13 101 13 [1,3,0,0,7,6,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293405 : Forces 13 101 13 [1,3,12,0,7,6,0,5,11,9,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293406 : Forces 13 101 13 [1,3,0,12,7,6,0,5,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293407 : Forces 13 101 13 [1,3,0,0,7,6,12,5,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202807 : Forces 13 101 12 [1,3,0,0,7,6,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step293404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293405⟩, step293406⟩, True.intro⟩, True.intro⟩, step293407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128269 : Forces 13 101 11 [1,3,0,0,7,6,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202804⟩, step202805⟩, True.intro⟩, True.intro⟩, step202806⟩, True.intro⟩, step202807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70565 : Forces 13 101 10 [1,3,0,0,7,6,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128269
  decide +kernel

theorem step32908 : Forces 13 101 9 [1,3,0,0,7,6,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70561⟩, step70562⟩, True.intro⟩, True.intro⟩, step70563⟩, True.intro⟩, step70564⟩, step70565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14598 : Forces 13 101 8 [1,3,0,0,7,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32903⟩, step32904⟩, True.intro⟩, True.intro⟩, step32905⟩, True.intro⟩, step32906⟩, step32907⟩, step32908⟩, True.intro⟩
  decide +kernel

theorem step32909 : Forces 13 101 9 [1,3,0,0,0,6,7,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step32910 : Forces 13 101 9 [1,3,8,0,0,6,7,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step70566 : Forces 13 101 10 [1,3,0,8,0,6,7,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step70567 : Forces 13 101 10 [1,3,9,8,0,6,7,5,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step70568 : Forces 13 101 10 [1,3,0,8,9,6,7,5,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x19659312814938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step70569 : Forces 13 101 10 [1,3,0,8,0,6,7,5,9,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step128270 : Forces 13 101 11 [1,3,0,8,0,6,7,5,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128271 : Forces 13 101 11 [1,3,10,8,0,6,7,5,0,9,0,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step128272 : Forces 13 101 11 [1,3,0,8,10,6,7,5,0,9,0,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step128273 : Forces 13 101 11 [1,3,0,8,0,6,7,5,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step128274 : Forces 13 101 11 [1,3,0,8,0,6,7,5,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70570 : Forces 13 101 10 [1,3,0,8,0,6,7,5,0,9,0,2] [] Required := by
  refine splitGap ?_ step128270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128271⟩, True.intro⟩, step128272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128273⟩, True.intro⟩, step128274⟩, True.intro⟩
  decide +kernel

theorem step128275 : Forces 13 101 11 [1,3,0,8,0,6,7,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step128276 : Forces 13 101 11 [1,3,10,8,0,6,7,5,0,0,9,2] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step128277 : Forces 13 101 11 [1,3,0,8,10,6,7,5,0,0,9,2] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step128278 : Forces 13 101 11 [1,3,0,8,0,6,7,5,10,0,9,2] [] Required := by
  refine priced 6 [(1,p 0x325a92294822314824418820c2)] ?_
  decide +kernel

theorem step415401 : Forces 13 101 15 [1,3,0,8,0,6,7,5,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step415402 : Forces 13 101 15 [1,3,14,8,0,6,7,5,0,10,9,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step436921 : Forces 13 101 16 [1,3,0,8,14,6,7,5,0,10,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436922 : Forces 13 101 16 [1,3,15,8,14,6,7,5,0,10,9,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step436923 : Forces 13 101 16 [1,3,0,8,14,6,7,5,15,10,9,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step415403 : Forces 13 101 15 [1,3,0,8,14,6,7,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step436921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415404 : Forces 13 101 15 [1,3,0,8,0,6,7,5,14,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371700 : Forces 13 101 14 [1,3,0,8,0,6,7,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step415401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415402⟩, True.intro⟩, step415403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293408 : Forces 13 101 13 [1,3,0,8,0,6,7,5,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step371700
  decide +kernel

theorem step202808 : Forces 13 101 12 [1,3,0,8,0,6,7,5,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step293408
  decide +kernel

theorem step128279 : Forces 13 101 11 [1,3,0,8,0,6,7,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step202808
  decide +kernel

theorem step70571 : Forces 13 101 10 [1,3,0,8,0,6,7,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step128275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128276⟩, True.intro⟩, step128277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128278⟩, step128279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32911 : Forces 13 101 9 [1,3,0,8,0,6,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step70566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70567⟩, True.intro⟩, step70568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70569⟩, step70570⟩, step70571⟩, True.intro⟩
  decide +kernel

theorem step32912 : Forces 13 101 9 [1,3,0,0,8,6,7,5,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step32913 : Forces 13 101 9 [1,3,0,0,0,6,7,5,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step70572 : Forces 13 101 10 [1,3,0,0,0,6,7,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step70573 : Forces 13 101 10 [1,3,9,0,0,6,7,5,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step128280 : Forces 13 101 11 [1,3,0,9,0,6,7,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128281 : Forces 13 101 11 [1,3,10,9,0,6,7,5,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step128282 : Forces 13 101 11 [1,3,0,9,10,6,7,5,0,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x19316a326250312718930a4944a4844818840c2),(416,p 0x3262d454a4a04a4e24418820c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step128283 : Forces 13 101 11 [1,3,0,9,0,6,7,5,10,8,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step128284 : Forces 13 101 11 [1,3,0,9,0,6,7,5,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70574 : Forces 13 101 10 [1,3,0,9,0,6,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step128280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128281⟩, True.intro⟩, step128282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128283⟩, True.intro⟩, step128284⟩, True.intro⟩
  decide +kernel

theorem step70575 : Forces 13 101 10 [1,3,0,0,9,6,7,5,0,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x3262d464c4a0524e292612929134618830c2),(833,p 0x64c5a8a92940d1c318818c2),(417,p 0x64c5a8a92940b1c318818c2),(416,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step70576 : Forces 13 101 10 [1,3,0,0,0,6,7,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step128285 : Forces 13 101 11 [1,3,0,0,0,6,7,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step128286 : Forces 13 101 11 [1,3,10,0,0,6,7,5,0,8,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step415405 : Forces 13 101 15 [1,3,0,10,0,6,7,5,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step415406 : Forces 13 101 15 [1,3,14,10,0,6,7,5,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step436924 : Forces 13 101 16 [1,3,0,10,14,6,7,5,0,8,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436925 : Forces 13 101 16 [1,3,15,10,14,6,7,5,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436926 : Forces 13 101 16 [1,3,0,10,14,6,7,5,15,8,9,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step415407 : Forces 13 101 15 [1,3,0,10,14,6,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step436924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415408 : Forces 13 101 15 [1,3,0,10,0,6,7,5,14,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371701 : Forces 13 101 14 [1,3,0,10,0,6,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step415405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415406⟩, True.intro⟩, step415407⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293409 : Forces 13 101 13 [1,3,0,10,0,6,7,5,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step371701
  decide +kernel

theorem step202809 : Forces 13 101 12 [1,3,0,10,0,6,7,5,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step293409
  decide +kernel

theorem step128287 : Forces 13 101 11 [1,3,0,10,0,6,7,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step202809
  decide +kernel

theorem step128288 : Forces 13 101 11 [1,3,0,0,10,6,7,5,0,8,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step128289 : Forces 13 101 11 [1,3,0,0,0,6,7,5,10,8,9,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step70577 : Forces 13 101 10 [1,3,0,0,0,6,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step128285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128286⟩, step128287⟩, step128288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32914 : Forces 13 101 9 [1,3,0,0,0,6,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step70572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70573⟩, step70574⟩, step70575⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70576⟩, True.intro⟩, step70577⟩, True.intro⟩
  decide +kernel

theorem step70578 : Forces 13 101 10 [1,3,0,0,0,6,7,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step70579 : Forces 13 101 10 [1,3,9,0,0,6,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step202810 : Forces 13 101 12 [1,3,0,9,0,6,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step202811 : Forces 13 101 12 [1,3,11,9,0,6,7,5,0,0,8,2] [] Required := by
  refine priced 9 [(2,p 0xca64a5025271e2948),(1,p 0x32992940949c294a)] ?_
  decide +kernel

theorem step415409 : Forces 13 101 15 [1,3,0,9,11,6,7,5,0,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step415410 : Forces 13 101 15 [1,3,14,9,11,6,7,5,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step415411 : Forces 13 101 15 [1,3,0,9,11,6,7,5,14,0,8,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step415412 : Forces 13 101 15 [1,3,0,9,11,6,7,5,0,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step371702 : Forces 13 101 14 [1,3,0,9,11,6,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step415409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415411⟩, step415412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293410 : Forces 13 101 13 [1,3,0,9,11,6,7,5,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step371702
  decide +kernel

theorem step202812 : Forces 13 101 12 [1,3,0,9,11,6,7,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step293410
  decide +kernel

theorem step415413 : Forces 13 101 15 [1,3,0,9,0,6,7,5,11,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415414 : Forces 13 101 15 [1,3,14,9,0,6,7,5,11,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step415415 : Forces 13 101 15 [1,3,0,9,14,6,7,5,11,0,8,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step436927 : Forces 13 101 16 [1,3,0,9,0,6,7,5,11,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step436928 : Forces 13 101 16 [1,3,15,9,0,6,7,5,11,14,8,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step436929 : Forces 13 101 16 [1,3,0,9,15,6,7,5,11,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step415416 : Forces 13 101 15 [1,3,0,9,0,6,7,5,11,14,8,2] [] Required := by
  refine splitGap ?_ step436927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436928⟩, True.intro⟩, step436929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371703 : Forces 13 101 14 [1,3,0,9,0,6,7,5,11,0,8,2] [] Required := by
  refine splitGap ?_ step415413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415414⟩, True.intro⟩, step415415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293411 : Forces 13 101 13 [1,3,0,9,0,6,7,5,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step371703
  decide +kernel

theorem step202813 : Forces 13 101 12 [1,3,0,9,0,6,7,5,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step293411
  decide +kernel

theorem step415417 : Forces 13 101 15 [1,3,0,9,0,6,7,5,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step415418 : Forces 13 101 15 [1,3,14,9,0,6,7,5,0,11,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step436930 : Forces 13 101 16 [1,3,0,9,14,6,7,5,0,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436931 : Forces 13 101 16 [1,3,15,9,14,6,7,5,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step436932 : Forces 13 101 16 [1,3,0,9,14,6,7,5,15,11,8,2] [] Required := by
  refine collision 3 7 8 12 36 ?_
  decide +kernel

theorem step415419 : Forces 13 101 15 [1,3,0,9,14,6,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step436930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415420 : Forces 13 101 15 [1,3,0,9,0,6,7,5,14,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371704 : Forces 13 101 14 [1,3,0,9,0,6,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step415417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415418⟩, True.intro⟩, step415419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293412 : Forces 13 101 13 [1,3,0,9,0,6,7,5,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step371704
  decide +kernel

theorem step202814 : Forces 13 101 12 [1,3,0,9,0,6,7,5,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step293412
  decide +kernel

theorem step128290 : Forces 13 101 11 [1,3,0,9,0,6,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step202810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202811⟩, True.intro⟩, step202812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202813⟩, step202814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70580 : Forces 13 101 10 [1,3,0,9,0,6,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128290
  decide +kernel

theorem step70581 : Forces 13 101 10 [1,3,0,0,9,6,7,5,0,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e312614929344818840c2),(2,p 0x655252812938d1c318818c2),(3,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step70582 : Forces 13 101 10 [1,3,0,0,0,6,7,5,9,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c524529044d24418820c2),(834,p 0x64a524529044d24418820c2)] ?_
  decide +kernel

theorem step202815 : Forces 13 101 12 [1,3,0,0,0,6,7,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step202816 : Forces 13 101 12 [1,3,11,0,0,6,7,5,0,9,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x1525281a48841842082102),(1666,p 0x1325281a2108),(1667,p 0x25291a2108)] ?_
  decide +kernel

theorem step415421 : Forces 13 101 15 [1,3,0,11,0,6,7,5,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step415422 : Forces 13 101 15 [1,3,14,11,0,6,7,5,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step436933 : Forces 13 101 16 [1,3,0,11,14,6,7,5,0,9,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436934 : Forces 13 101 16 [1,3,15,11,14,6,7,5,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step436935 : Forces 13 101 16 [1,3,0,11,14,6,7,5,15,9,8,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step415423 : Forces 13 101 15 [1,3,0,11,14,6,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step436933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415424 : Forces 13 101 15 [1,3,0,11,0,6,7,5,14,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step371705 : Forces 13 101 14 [1,3,0,11,0,6,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step415421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415422⟩, True.intro⟩, step415423⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293413 : Forces 13 101 13 [1,3,0,11,0,6,7,5,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step371705
  decide +kernel

theorem step202817 : Forces 13 101 12 [1,3,0,11,0,6,7,5,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step293413
  decide +kernel

theorem step202818 : Forces 13 101 12 [1,3,0,0,11,6,7,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step202819 : Forces 13 101 12 [1,3,0,0,0,6,7,5,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step128291 : Forces 13 101 11 [1,3,0,0,0,6,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step202815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202816⟩, step202817⟩, step202818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70583 : Forces 13 101 10 [1,3,0,0,0,6,7,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step128291
  decide +kernel

theorem step32915 : Forces 13 101 9 [1,3,0,0,0,6,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step70578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70579⟩, step70580⟩, step70581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70582⟩, step70583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14599 : Forces 13 101 8 [1,3,0,0,0,6,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step32909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32910⟩, step32911⟩, step32912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32913⟩, step32914⟩, step32915⟩, True.intro⟩
  decide +kernel

end Pure13L101
