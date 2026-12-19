import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24636 : Forces 13 101 9 [1,2,0,0,7,0,0,6,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step24637 : Forces 13 101 9 [1,2,8,0,7,0,0,6,0,0,5,4] [] Required := by
  refine priced 11 [(1,p 0x32c96941344831468a41852082902),(1,p 0x2e4a524463182108),(1,p 0x2a4a523c63182108),(1,p 0x25291e318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step106737 : Forces 13 101 11 [1,2,0,8,7,0,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step106738 : Forces 13 101 11 [1,2,10,8,7,0,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step172959 : Forces 13 101 12 [1,2,0,8,7,10,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172960 : Forces 13 101 12 [1,2,11,8,7,10,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step172961 : Forces 13 101 12 [1,2,0,8,7,10,11,6,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step172962 : Forces 13 101 12 [1,2,0,8,7,10,0,6,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step260968 : Forces 13 101 13 [1,2,0,8,7,10,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260969 : Forces 13 101 13 [1,2,12,8,7,10,0,6,0,11,5,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step352353 : Forces 13 101 14 [1,2,0,8,7,10,12,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352354 : Forces 13 101 14 [1,2,13,8,7,10,12,6,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352355 : Forces 13 101 14 [1,2,0,8,7,10,12,6,13,11,5,4] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step260970 : Forces 13 101 13 [1,2,0,8,7,10,12,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step352353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352356 : Forces 13 101 14 [1,2,0,8,7,10,0,6,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352357 : Forces 13 101 14 [1,2,13,8,7,10,0,6,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352358 : Forces 13 101 14 [1,2,0,8,7,10,13,6,12,11,5,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step260971 : Forces 13 101 13 [1,2,0,8,7,10,0,6,12,11,5,4] [] Required := by
  refine splitGap ?_ step352356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172963 : Forces 13 101 12 [1,2,0,8,7,10,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step260968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260970⟩, True.intro⟩, step260971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106739 : Forces 13 101 11 [1,2,0,8,7,10,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172961⟩, True.intro⟩, step172962⟩, step172963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172964 : Forces 13 101 12 [1,2,0,8,7,0,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172965 : Forces 13 101 12 [1,2,11,8,7,0,10,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step260972 : Forces 13 101 13 [1,2,0,8,7,11,10,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step260973 : Forces 13 101 13 [1,2,12,8,7,11,10,6,0,0,5,4] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step260974 : Forces 13 101 13 [1,2,0,8,7,11,10,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step260975 : Forces 13 101 13 [1,2,0,8,7,11,10,6,0,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step172966 : Forces 13 101 12 [1,2,0,8,7,11,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step260972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260974⟩, step260975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260976 : Forces 13 101 13 [1,2,0,8,7,0,10,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260977 : Forces 13 101 13 [1,2,12,8,7,0,10,6,11,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step260978 : Forces 13 101 13 [1,2,0,8,7,12,10,6,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260979 : Forces 13 101 13 [1,2,0,8,7,0,10,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172967 : Forces 13 101 12 [1,2,0,8,7,0,10,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step260976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260977⟩, True.intro⟩, True.intro⟩, step260978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172968 : Forces 13 101 12 [1,2,0,8,7,0,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106740 : Forces 13 101 11 [1,2,0,8,7,0,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172965⟩, True.intro⟩, True.intro⟩, step172966⟩, True.intro⟩, True.intro⟩, step172967⟩, step172968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172969 : Forces 13 101 12 [1,2,0,8,7,0,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step172970 : Forces 13 101 12 [1,2,11,8,7,0,0,6,10,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step260980 : Forces 13 101 13 [1,2,0,8,7,11,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260981 : Forces 13 101 13 [1,2,12,8,7,11,0,6,10,0,5,4] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step260982 : Forces 13 101 13 [1,2,0,8,7,11,12,6,10,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step352359 : Forces 13 101 14 [1,2,0,8,7,11,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352360 : Forces 13 101 14 [1,2,13,8,7,11,0,6,10,12,5,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step352361 : Forces 13 101 14 [1,2,0,8,7,11,13,6,10,12,5,4] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step260983 : Forces 13 101 13 [1,2,0,8,7,11,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step352359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172971 : Forces 13 101 12 [1,2,0,8,7,11,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260982⟩, True.intro⟩, True.intro⟩, step260983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260984 : Forces 13 101 13 [1,2,0,8,7,0,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step260985 : Forces 13 101 13 [1,2,12,8,7,0,11,6,10,0,5,4] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step260986 : Forces 13 101 13 [1,2,0,8,7,12,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260987 : Forces 13 101 13 [1,2,0,8,7,0,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172972 : Forces 13 101 12 [1,2,0,8,7,0,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260985⟩, True.intro⟩, True.intro⟩, step260986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172973 : Forces 13 101 12 [1,2,0,8,7,0,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106741 : Forces 13 101 11 [1,2,0,8,7,0,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step172969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172970⟩, True.intro⟩, True.intro⟩, step172971⟩, step172972⟩, True.intro⟩, True.intro⟩, step172973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106742 : Forces 13 101 11 [1,2,0,8,7,0,0,6,0,10,5,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step55040 : Forces 13 101 10 [1,2,0,8,7,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106738⟩, True.intro⟩, True.intro⟩, step106739⟩, step106740⟩, True.intro⟩, step106741⟩, step106742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24638 : Forces 13 101 9 [1,2,0,8,7,0,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55040
  decide +kernel

theorem step106743 : Forces 13 101 11 [1,2,0,0,7,8,0,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step106744 : Forces 13 101 11 [1,2,10,0,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step172974 : Forces 13 101 12 [1,2,0,10,7,8,0,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step172975 : Forces 13 101 12 [1,2,11,10,7,8,0,6,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step172976 : Forces 13 101 12 [1,2,0,10,7,8,11,6,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step172977 : Forces 13 101 12 [1,2,0,10,7,8,0,6,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step260988 : Forces 13 101 13 [1,2,0,10,7,8,0,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step260989 : Forces 13 101 13 [1,2,12,10,7,8,0,6,0,11,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step260990 : Forces 13 101 13 [1,2,0,10,7,8,12,6,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step352362 : Forces 13 101 14 [1,2,0,10,7,8,0,6,12,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352363 : Forces 13 101 14 [1,2,13,10,7,8,0,6,12,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352364 : Forces 13 101 14 [1,2,0,10,7,8,13,6,12,11,5,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step260991 : Forces 13 101 13 [1,2,0,10,7,8,0,6,12,11,5,4] [] Required := by
  refine splitGap ?_ step352362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172978 : Forces 13 101 12 [1,2,0,10,7,8,0,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step260988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260990⟩, True.intro⟩, step260991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106745 : Forces 13 101 11 [1,2,0,10,7,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172975⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172976⟩, True.intro⟩, step172977⟩, step172978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172979 : Forces 13 101 12 [1,2,0,0,7,8,10,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172980 : Forces 13 101 12 [1,2,11,0,7,8,10,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step172981 : Forces 13 101 12 [1,2,0,11,7,8,10,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step260992 : Forces 13 101 13 [1,2,0,0,7,8,10,6,11,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step260993 : Forces 13 101 13 [1,2,12,0,7,8,10,6,11,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step260994 : Forces 13 101 13 [1,2,0,12,7,8,10,6,11,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step260995 : Forces 13 101 13 [1,2,0,0,7,8,10,6,11,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step172982 : Forces 13 101 12 [1,2,0,0,7,8,10,6,11,0,5,4] [] Required := by
  refine splitGap ?_ step260992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260993⟩, step260994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172983 : Forces 13 101 12 [1,2,0,0,7,8,10,6,0,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106746 : Forces 13 101 11 [1,2,0,0,7,8,10,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172980⟩, step172981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172982⟩, step172983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172984 : Forces 13 101 12 [1,2,0,0,7,8,0,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step172985 : Forces 13 101 12 [1,2,11,0,7,8,0,6,10,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step260996 : Forces 13 101 13 [1,2,0,11,7,8,0,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step260997 : Forces 13 101 13 [1,2,12,11,7,8,0,6,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step260998 : Forces 13 101 13 [1,2,0,11,7,8,12,6,10,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step352365 : Forces 13 101 14 [1,2,0,11,7,8,0,6,10,12,5,4] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step352366 : Forces 13 101 14 [1,2,13,11,7,8,0,6,10,12,5,4] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step352367 : Forces 13 101 14 [1,2,0,11,7,8,13,6,10,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step260999 : Forces 13 101 13 [1,2,0,11,7,8,0,6,10,12,5,4] [] Required := by
  refine splitGap ?_ step352365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172986 : Forces 13 101 12 [1,2,0,11,7,8,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step260996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step260997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step260998⟩, True.intro⟩, True.intro⟩, step260999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261000 : Forces 13 101 13 [1,2,0,0,7,8,11,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261001 : Forces 13 101 13 [1,2,12,0,7,8,11,6,10,0,5,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step261002 : Forces 13 101 13 [1,2,0,12,7,8,11,6,10,0,5,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step261003 : Forces 13 101 13 [1,2,0,0,7,8,11,6,10,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step172987 : Forces 13 101 12 [1,2,0,0,7,8,11,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261001⟩, step261002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172988 : Forces 13 101 12 [1,2,0,0,7,8,0,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106747 : Forces 13 101 11 [1,2,0,0,7,8,0,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step172984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172985⟩, step172986⟩, True.intro⟩, True.intro⟩, step172987⟩, True.intro⟩, True.intro⟩, step172988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106748 : Forces 13 101 11 [1,2,0,0,7,8,0,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step55041 : Forces 13 101 10 [1,2,0,0,7,8,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106744⟩, step106745⟩, True.intro⟩, True.intro⟩, step106746⟩, True.intro⟩, step106747⟩, step106748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24639 : Forces 13 101 9 [1,2,0,0,7,8,0,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55041
  decide +kernel

theorem step106749 : Forces 13 101 11 [1,2,0,0,7,0,8,6,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step106750 : Forces 13 101 11 [1,2,10,0,7,0,8,6,0,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step172989 : Forces 13 101 12 [1,2,0,10,7,0,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step172990 : Forces 13 101 12 [1,2,11,10,7,0,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step261004 : Forces 13 101 13 [1,2,0,10,7,11,8,6,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step261005 : Forces 13 101 13 [1,2,12,10,7,11,8,6,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step261006 : Forces 13 101 13 [1,2,0,10,7,11,8,6,12,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step261007 : Forces 13 101 13 [1,2,0,10,7,11,8,6,0,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step172991 : Forces 13 101 12 [1,2,0,10,7,11,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step261004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261006⟩, step261007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172992 : Forces 13 101 12 [1,2,0,10,7,0,8,6,11,0,5,4] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step261008 : Forces 13 101 13 [1,2,0,10,7,0,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step261009 : Forces 13 101 13 [1,2,12,10,7,0,8,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step261010 : Forces 13 101 13 [1,2,0,10,7,12,8,6,0,11,5,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step261011 : Forces 13 101 13 [1,2,0,10,7,0,8,6,12,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step172993 : Forces 13 101 12 [1,2,0,10,7,0,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261009⟩, True.intro⟩, True.intro⟩, step261010⟩, True.intro⟩, True.intro⟩, step261011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106751 : Forces 13 101 11 [1,2,0,10,7,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172990⟩, True.intro⟩, True.intro⟩, step172991⟩, True.intro⟩, True.intro⟩, step172992⟩, step172993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172994 : Forces 13 101 12 [1,2,0,0,7,10,8,6,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step172995 : Forces 13 101 12 [1,2,11,0,7,10,8,6,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step172996 : Forces 13 101 12 [1,2,0,11,7,10,8,6,0,0,5,4] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step172997 : Forces 13 101 12 [1,2,0,0,7,10,8,6,11,0,5,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step261012 : Forces 13 101 13 [1,2,0,0,7,10,8,6,0,11,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step261013 : Forces 13 101 13 [1,2,12,0,7,10,8,6,0,11,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352368 : Forces 13 101 14 [1,2,0,12,7,10,8,6,0,11,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step352369 : Forces 13 101 14 [1,2,13,12,7,10,8,6,0,11,5,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step352370 : Forces 13 101 14 [1,2,0,12,7,10,8,6,13,11,5,4] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step261014 : Forces 13 101 13 [1,2,0,12,7,10,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step352368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261015 : Forces 13 101 13 [1,2,0,0,7,10,8,6,12,11,5,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step172998 : Forces 13 101 12 [1,2,0,0,7,10,8,6,0,11,5,4] [] Required := by
  refine splitGap ?_ step261012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261013⟩, step261014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106752 : Forces 13 101 11 [1,2,0,0,7,10,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step172994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172995⟩, step172996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172997⟩, step172998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172999 : Forces 13 101 12 [1,2,0,0,7,0,8,6,10,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173000 : Forces 13 101 12 [1,2,11,0,7,0,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step261016 : Forces 13 101 13 [1,2,0,11,7,0,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261017 : Forces 13 101 13 [1,2,12,11,7,0,8,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step352371 : Forces 13 101 14 [1,2,0,11,7,12,8,6,10,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352372 : Forces 13 101 14 [1,2,13,11,7,12,8,6,10,0,5,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step352373 : Forces 13 101 14 [1,2,0,11,7,12,8,6,10,13,5,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step261018 : Forces 13 101 13 [1,2,0,11,7,12,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step352371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261019 : Forces 13 101 13 [1,2,0,11,7,0,8,6,10,12,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step173001 : Forces 13 101 12 [1,2,0,11,7,0,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261017⟩, True.intro⟩, True.intro⟩, step261018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261020 : Forces 13 101 13 [1,2,0,0,7,11,8,6,10,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261021 : Forces 13 101 13 [1,2,12,0,7,11,8,6,10,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step261022 : Forces 13 101 13 [1,2,0,12,7,11,8,6,10,0,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step261023 : Forces 13 101 13 [1,2,0,0,7,11,8,6,10,12,5,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step173002 : Forces 13 101 12 [1,2,0,0,7,11,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step261020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261021⟩, step261022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173003 : Forces 13 101 12 [1,2,0,0,7,0,8,6,10,11,5,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step106753 : Forces 13 101 11 [1,2,0,0,7,0,8,6,10,0,5,4] [] Required := by
  refine splitGap ?_ step172999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173000⟩, step173001⟩, True.intro⟩, step173002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173004 : Forces 13 101 12 [1,2,0,0,7,0,8,6,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step173005 : Forces 13 101 12 [1,2,11,0,7,0,8,6,0,10,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step261024 : Forces 13 101 13 [1,2,0,11,7,0,8,6,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step261025 : Forces 13 101 13 [1,2,12,11,7,0,8,6,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step261026 : Forces 13 101 13 [1,2,0,11,7,12,8,6,0,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step261027 : Forces 13 101 13 [1,2,0,11,7,0,8,6,12,10,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173006 : Forces 13 101 12 [1,2,0,11,7,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step261024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261025⟩, True.intro⟩, True.intro⟩, step261026⟩, True.intro⟩, True.intro⟩, step261027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173007 : Forces 13 101 12 [1,2,0,0,7,11,8,6,0,10,5,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step173008 : Forces 13 101 12 [1,2,0,0,7,0,8,6,11,10,5,4] [] Required := by
  refine priced 5001 [(128,p 0x992628f2c518828c2),(385,p 0x990628d2c518828c2),(128,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step106754 : Forces 13 101 11 [1,2,0,0,7,0,8,6,0,10,5,4] [] Required := by
  refine splitGap ?_ step173004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173005⟩, step173006⟩, True.intro⟩, step173007⟩, True.intro⟩, True.intro⟩, step173008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55042 : Forces 13 101 10 [1,2,0,0,7,0,8,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step106749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106750⟩, step106751⟩, True.intro⟩, step106752⟩, True.intro⟩, True.intro⟩, step106753⟩, step106754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24640 : Forces 13 101 9 [1,2,0,0,7,0,8,6,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55042
  decide +kernel

theorem step106755 : Forces 13 101 11 [1,2,0,0,7,0,0,6,8,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step106756 : Forces 13 101 11 [1,2,10,0,7,0,0,6,8,0,5,4] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step173009 : Forces 13 101 12 [1,2,0,10,7,0,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173010 : Forces 13 101 12 [1,2,11,10,7,0,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261028 : Forces 13 101 13 [1,2,0,10,7,11,0,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261029 : Forces 13 101 13 [1,2,12,10,7,11,0,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261030 : Forces 13 101 13 [1,2,0,10,7,11,12,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step261031 : Forces 13 101 13 [1,2,0,10,7,11,0,6,8,12,5,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step173011 : Forces 13 101 12 [1,2,0,10,7,11,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261030⟩, True.intro⟩, True.intro⟩, step261031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173012 : Forces 13 101 12 [1,2,0,10,7,0,11,6,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step173013 : Forces 13 101 12 [1,2,0,10,7,0,0,6,8,11,5,4] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step106757 : Forces 13 101 11 [1,2,0,10,7,0,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173010⟩, True.intro⟩, True.intro⟩, step173011⟩, step173012⟩, True.intro⟩, True.intro⟩, step173013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173014 : Forces 13 101 12 [1,2,0,0,7,10,0,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173015 : Forces 13 101 12 [1,2,11,0,7,10,0,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261032 : Forces 13 101 13 [1,2,0,11,7,10,0,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261033 : Forces 13 101 13 [1,2,12,11,7,10,0,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step261034 : Forces 13 101 13 [1,2,0,11,7,10,12,6,8,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step261035 : Forces 13 101 13 [1,2,0,11,7,10,0,6,8,12,5,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step173016 : Forces 13 101 12 [1,2,0,11,7,10,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261034⟩, True.intro⟩, True.intro⟩, step261035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173017 : Forces 13 101 12 [1,2,0,0,7,10,11,6,8,0,5,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step173018 : Forces 13 101 12 [1,2,0,0,7,10,0,6,8,11,5,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step106758 : Forces 13 101 11 [1,2,0,0,7,10,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173015⟩, step173016⟩, True.intro⟩, True.intro⟩, step173017⟩, True.intro⟩, True.intro⟩, step173018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173019 : Forces 13 101 12 [1,2,0,0,7,0,10,6,8,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173020 : Forces 13 101 12 [1,2,11,0,7,0,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step261036 : Forces 13 101 13 [1,2,0,11,7,0,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261037 : Forces 13 101 13 [1,2,12,11,7,0,10,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352374 : Forces 13 101 14 [1,2,0,11,7,12,10,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352375 : Forces 13 101 14 [1,2,13,11,7,12,10,6,8,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step352376 : Forces 13 101 14 [1,2,0,11,7,12,10,6,8,13,5,4] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step261038 : Forces 13 101 13 [1,2,0,11,7,12,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step352374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261039 : Forces 13 101 13 [1,2,0,11,7,0,10,6,8,12,5,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step173021 : Forces 13 101 12 [1,2,0,11,7,0,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261037⟩, True.intro⟩, True.intro⟩, step261038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261040 : Forces 13 101 13 [1,2,0,0,7,11,10,6,8,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261041 : Forces 13 101 13 [1,2,12,0,7,11,10,6,8,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step352377 : Forces 13 101 14 [1,2,0,12,7,11,10,6,8,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step352378 : Forces 13 101 14 [1,2,13,12,7,11,10,6,8,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step352379 : Forces 13 101 14 [1,2,0,12,7,11,10,6,8,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step261042 : Forces 13 101 13 [1,2,0,12,7,11,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step352377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261043 : Forces 13 101 13 [1,2,0,0,7,11,10,6,8,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173022 : Forces 13 101 12 [1,2,0,0,7,11,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step261040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261041⟩, step261042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173023 : Forces 13 101 12 [1,2,0,0,7,0,10,6,8,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step106759 : Forces 13 101 11 [1,2,0,0,7,0,10,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step173019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173020⟩, step173021⟩, True.intro⟩, step173022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106760 : Forces 13 101 11 [1,2,0,0,7,0,0,6,8,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step55043 : Forces 13 101 10 [1,2,0,0,7,0,0,6,8,0,5,4] [] Required := by
  refine splitGap ?_ step106755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106756⟩, step106757⟩, True.intro⟩, step106758⟩, step106759⟩, True.intro⟩, True.intro⟩, step106760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24641 : Forces 13 101 9 [1,2,0,0,7,0,0,6,8,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55043
  decide +kernel

theorem step106761 : Forces 13 101 11 [1,2,0,0,7,0,0,6,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step106762 : Forces 13 101 11 [1,2,10,0,7,0,0,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step106763 : Forces 13 101 11 [1,2,0,10,7,0,0,6,0,8,5,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step106764 : Forces 13 101 11 [1,2,0,0,7,10,0,6,0,8,5,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step173024 : Forces 13 101 12 [1,2,0,0,7,0,10,6,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step173025 : Forces 13 101 12 [1,2,11,0,7,0,10,6,0,8,5,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step261044 : Forces 13 101 13 [1,2,0,11,7,0,10,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step261045 : Forces 13 101 13 [1,2,12,11,7,0,10,6,0,8,5,4] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step405484 : Forces 13 101 15 [1,2,0,11,7,12,10,6,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405485 : Forces 13 101 15 [1,2,14,11,7,12,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405486 : Forces 13 101 15 [1,2,0,11,7,12,10,6,14,8,5,4] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step352380 : Forces 13 101 14 [1,2,0,11,7,12,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step405484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261046 : Forces 13 101 13 [1,2,0,11,7,12,10,6,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352380
  decide +kernel

theorem step261047 : Forces 13 101 13 [1,2,0,11,7,0,10,6,12,8,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step173026 : Forces 13 101 12 [1,2,0,11,7,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step261044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261045⟩, True.intro⟩, True.intro⟩, step261046⟩, True.intro⟩, True.intro⟩, step261047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261048 : Forces 13 101 13 [1,2,0,0,7,11,10,6,0,8,5,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step261049 : Forces 13 101 13 [1,2,12,0,7,11,10,6,0,8,5,4] [] Required := by
  refine priced 5 [(1,p 0x5494a02908),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step405487 : Forces 13 101 15 [1,2,0,12,7,11,10,6,0,8,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405488 : Forces 13 101 15 [1,2,14,12,7,11,10,6,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step405489 : Forces 13 101 15 [1,2,0,12,7,11,10,6,14,8,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step352381 : Forces 13 101 14 [1,2,0,12,7,11,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step405487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261050 : Forces 13 101 13 [1,2,0,12,7,11,10,6,0,8,5,4] [] Required := by
  refine advance 9 11 ?_ step352381
  decide +kernel

theorem step261051 : Forces 13 101 13 [1,2,0,0,7,11,10,6,12,8,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step173027 : Forces 13 101 12 [1,2,0,0,7,11,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step261048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261049⟩, step261050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173028 : Forces 13 101 12 [1,2,0,0,7,0,10,6,11,8,5,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step106765 : Forces 13 101 11 [1,2,0,0,7,0,10,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step173024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173025⟩, step173026⟩, True.intro⟩, step173027⟩, True.intro⟩, True.intro⟩, step173028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106766 : Forces 13 101 11 [1,2,0,0,7,0,0,6,10,8,5,4] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step55044 : Forces 13 101 10 [1,2,0,0,7,0,0,6,0,8,5,4] [] Required := by
  refine splitGap ?_ step106761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106762⟩, step106763⟩, True.intro⟩, step106764⟩, step106765⟩, True.intro⟩, step106766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24642 : Forces 13 101 9 [1,2,0,0,7,0,0,6,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step55044
  decide +kernel

theorem step11072 : Forces 13 101 8 [1,2,0,0,7,0,0,6,0,0,5,4] [] Required := by
  refine splitGap ?_ step24636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24637⟩, step24638⟩, True.intro⟩, step24639⟩, step24640⟩, True.intro⟩, step24641⟩, step24642⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
