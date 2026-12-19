import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42448 : Forces 13 101 9 [1,0,0,0,4,7,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step149984 : Forces 13 101 11 [1,8,0,0,4,7,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step322475 : Forces 13 101 13 [1,8,10,0,4,7,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step322476 : Forces 13 101 13 [1,8,10,12,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x1964b4a0990730839439c8)] ?_
  decide +kernel

theorem step322477 : Forces 13 101 13 [1,8,10,0,4,7,12,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step322478 : Forces 13 101 13 [1,8,10,0,4,7,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step389968 : Forces 13 101 14 [1,8,10,0,4,7,0,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step389969 : Forces 13 101 14 [1,8,10,13,4,7,0,6,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389970 : Forces 13 101 14 [1,8,10,0,4,7,13,6,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step389971 : Forces 13 101 14 [1,8,10,0,4,7,0,6,13,12,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step322479 : Forces 13 101 13 [1,8,10,0,4,7,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step389968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389969⟩, True.intro⟩, True.intro⟩, step389970⟩, True.intro⟩, step389971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228850 : Forces 13 101 12 [1,8,10,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322476⟩, True.intro⟩, True.intro⟩, step322477⟩, True.intro⟩, step322478⟩, step322479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149985 : Forces 13 101 11 [1,8,10,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228850
  decide +kernel

theorem step322480 : Forces 13 101 13 [1,8,0,10,4,7,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step322481 : Forces 13 101 13 [1,8,12,10,4,7,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step389972 : Forces 13 101 14 [1,8,0,10,4,7,12,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389973 : Forces 13 101 14 [1,8,13,10,4,7,12,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step389974 : Forces 13 101 14 [1,8,0,10,4,7,12,6,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step389975 : Forces 13 101 14 [1,8,0,10,4,7,12,6,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322482 : Forces 13 101 13 [1,8,0,10,4,7,12,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step389972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389974⟩, step389975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389976 : Forces 13 101 14 [1,8,0,10,4,7,0,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389977 : Forces 13 101 14 [1,8,13,10,4,7,0,6,12,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step389978 : Forces 13 101 14 [1,8,0,10,4,7,13,6,12,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x64c524629034518828c2),(477,p 0xc52818c6)] ?_
  decide +kernel

theorem step389979 : Forces 13 101 14 [1,8,0,10,4,7,0,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322483 : Forces 13 101 13 [1,8,0,10,4,7,0,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step389976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389978⟩, True.intro⟩, True.intro⟩, step389979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389980 : Forces 13 101 14 [1,8,0,10,4,7,0,6,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step389981 : Forces 13 101 14 [1,8,13,10,4,7,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step448588 : Forces 13 101 17 [1,8,0,10,4,7,13,6,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448589 : Forces 13 101 17 [1,8,16,10,4,7,13,6,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step448590 : Forces 13 101 17 [1,8,0,10,4,7,13,6,16,12,3,2] [] Required := by
  refine collision 3 7 7 10 34 ?_
  decide +kernel

theorem step442087 : Forces 13 101 16 [1,8,0,10,4,7,13,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step448588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425896 : Forces 13 101 15 [1,8,0,10,4,7,13,6,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442087
  decide +kernel

theorem step389982 : Forces 13 101 14 [1,8,0,10,4,7,13,6,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step425896
  decide +kernel

theorem step448591 : Forces 13 101 17 [1,8,0,10,4,7,0,6,13,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step448592 : Forces 13 101 17 [1,8,16,10,4,7,0,6,13,12,3,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step450837 : Forces 13 101 19 [1,8,0,10,4,7,16,6,13,12,3,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450838 : Forces 13 101 19 [1,8,18,10,4,7,16,6,13,12,3,2] [] Required := by
  refine collision 2 4 8 11 28 ?_
  decide +kernel

theorem step450355 : Forces 13 101 18 [1,8,0,10,4,7,16,6,13,12,3,2] [] Required := by
  refine splitGap ?_ step450837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448593 : Forces 13 101 17 [1,8,0,10,4,7,16,6,13,12,3,2] [] Required := by
  refine advance 9 12 ?_ step450355
  decide +kernel

theorem step442088 : Forces 13 101 16 [1,8,0,10,4,7,0,6,13,12,3,2] [] Required := by
  refine splitGap ?_ step448591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425897 : Forces 13 101 15 [1,8,0,10,4,7,0,6,13,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442088
  decide +kernel

theorem step389983 : Forces 13 101 14 [1,8,0,10,4,7,0,6,13,12,3,2] [] Required := by
  refine advance 3 5 ?_ step425897
  decide +kernel

theorem step322484 : Forces 13 101 13 [1,8,0,10,4,7,0,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step389980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389982⟩, True.intro⟩, step389983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228851 : Forces 13 101 12 [1,8,0,10,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322482⟩, True.intro⟩, step322483⟩, step322484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149986 : Forces 13 101 11 [1,8,0,10,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228851
  decide +kernel

theorem step322485 : Forces 13 101 13 [1,8,0,0,4,7,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step322486 : Forces 13 101 13 [1,8,12,0,4,7,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step322487 : Forces 13 101 13 [1,8,0,12,4,7,10,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step389984 : Forces 13 101 14 [1,8,0,0,4,7,10,6,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389985 : Forces 13 101 14 [1,8,13,0,4,7,10,6,12,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step389986 : Forces 13 101 14 [1,8,0,13,4,7,10,6,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step389987 : Forces 13 101 14 [1,8,0,0,4,7,10,6,12,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322488 : Forces 13 101 13 [1,8,0,0,4,7,10,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step389984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389985⟩, step389986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322489 : Forces 13 101 13 [1,8,0,0,4,7,10,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228852 : Forces 13 101 12 [1,8,0,0,4,7,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322486⟩, step322487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322488⟩, step322489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149987 : Forces 13 101 11 [1,8,0,0,4,7,10,6,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228852
  decide +kernel

theorem step322490 : Forces 13 101 13 [1,8,0,0,4,7,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step389988 : Forces 13 101 14 [1,8,12,0,4,7,0,6,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step425898 : Forces 13 101 15 [1,8,12,13,4,7,0,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step425899 : Forces 13 101 15 [1,8,12,13,4,7,14,6,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425900 : Forces 13 101 15 [1,8,12,13,4,7,0,6,10,14,3,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step389989 : Forces 13 101 14 [1,8,12,13,4,7,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step425898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425899⟩, True.intro⟩, True.intro⟩, step425900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389990 : Forces 13 101 14 [1,8,12,0,4,7,13,6,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step389991 : Forces 13 101 14 [1,8,12,0,4,7,0,6,10,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step322491 : Forces 13 101 13 [1,8,12,0,4,7,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step389988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389989⟩, True.intro⟩, True.intro⟩, step389990⟩, True.intro⟩, True.intro⟩, step389991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322492 : Forces 13 101 13 [1,8,0,12,4,7,0,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step389992 : Forces 13 101 14 [1,8,0,0,4,7,12,6,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step425901 : Forces 13 101 15 [1,8,13,0,4,7,12,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425902 : Forces 13 101 15 [1,8,13,14,4,7,12,6,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425903 : Forces 13 101 15 [1,8,13,0,4,7,12,6,10,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389993 : Forces 13 101 14 [1,8,13,0,4,7,12,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step425901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389994 : Forces 13 101 14 [1,8,0,13,4,7,12,6,10,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step389995 : Forces 13 101 14 [1,8,0,0,4,7,12,6,10,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322493 : Forces 13 101 13 [1,8,0,0,4,7,12,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step389992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389993⟩, step389994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389996 : Forces 13 101 14 [1,8,0,0,4,7,0,6,10,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step389997 : Forces 13 101 14 [1,8,13,0,4,7,0,6,10,12,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step389998 : Forces 13 101 14 [1,8,0,13,4,7,0,6,10,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389999 : Forces 13 101 14 [1,8,0,0,4,7,13,6,10,12,3,2] [] Required := by
  refine priced 5 [(1,p 0xd2c318818c2)] ?_
  decide +kernel

theorem step322494 : Forces 13 101 13 [1,8,0,0,4,7,0,6,10,12,3,2] [] Required := by
  refine splitGap ?_ step389996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389997⟩, step389998⟩, True.intro⟩, True.intro⟩, step389999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228853 : Forces 13 101 12 [1,8,0,0,4,7,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322491⟩, step322492⟩, True.intro⟩, True.intro⟩, step322493⟩, True.intro⟩, True.intro⟩, step322494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149988 : Forces 13 101 11 [1,8,0,0,4,7,0,6,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228853
  decide +kernel

theorem step322495 : Forces 13 101 13 [1,8,0,0,4,7,0,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step425904 : Forces 13 101 15 [1,8,12,0,4,7,0,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step448594 : Forces 13 101 17 [1,8,12,14,4,7,0,6,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step450356 : Forces 13 101 18 [1,8,12,14,4,7,16,6,0,10,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450357 : Forces 13 101 18 [1,8,12,14,4,7,16,6,17,10,3,2] [] Required := by
  refine collision 2 5 8 11 30 ?_
  decide +kernel

theorem step448595 : Forces 13 101 17 [1,8,12,14,4,7,16,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step450356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448596 : Forces 13 101 17 [1,8,12,14,4,7,0,6,16,10,3,2] [] Required := by
  refine collision 2 4 8 10 26 ?_
  decide +kernel

theorem step442089 : Forces 13 101 16 [1,8,12,14,4,7,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step448594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448595⟩, True.intro⟩, step448596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425905 : Forces 13 101 15 [1,8,12,14,4,7,0,6,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442089
  decide +kernel

theorem step425906 : Forces 13 101 15 [1,8,12,0,4,7,14,6,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425907 : Forces 13 101 15 [1,8,12,0,4,7,0,6,14,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step390000 : Forces 13 101 14 [1,8,12,0,4,7,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step425904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425905⟩, True.intro⟩, True.intro⟩, step425906⟩, True.intro⟩, step425907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322496 : Forces 13 101 13 [1,8,12,0,4,7,0,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step390000
  decide +kernel

theorem step322497 : Forces 13 101 13 [1,8,0,12,4,7,0,6,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step425908 : Forces 13 101 15 [1,8,0,0,4,7,12,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step425909 : Forces 13 101 15 [1,8,14,0,4,7,12,6,0,10,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step425910 : Forces 13 101 15 [1,8,0,14,4,7,12,6,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425911 : Forces 13 101 15 [1,8,0,0,4,7,12,6,14,10,3,2] [] Required := by
  refine collision 4 8 8 12 29 ?_
  decide +kernel

theorem step390001 : Forces 13 101 14 [1,8,0,0,4,7,12,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step425908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425909⟩, step425910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322498 : Forces 13 101 13 [1,8,0,0,4,7,12,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step390001
  decide +kernel

theorem step425912 : Forces 13 101 15 [1,8,0,0,4,7,0,6,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step425913 : Forces 13 101 15 [1,8,14,0,4,7,0,6,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step425914 : Forces 13 101 15 [1,8,0,14,4,7,0,6,12,10,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step425915 : Forces 13 101 15 [1,8,0,0,4,7,14,6,12,10,3,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step390002 : Forces 13 101 14 [1,8,0,0,4,7,0,6,12,10,3,2] [] Required := by
  refine splitGap ?_ step425912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425913⟩, step425914⟩, True.intro⟩, True.intro⟩, step425915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322499 : Forces 13 101 13 [1,8,0,0,4,7,0,6,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step390002
  decide +kernel

theorem step228854 : Forces 13 101 12 [1,8,0,0,4,7,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step322495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322496⟩, step322497⟩, True.intro⟩, True.intro⟩, step322498⟩, True.intro⟩, step322499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149989 : Forces 13 101 11 [1,8,0,0,4,7,0,6,0,10,3,2] [] Required := by
  refine advance 4 6 ?_ step228854
  decide +kernel

theorem step87871 : Forces 13 101 10 [1,8,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149985⟩, step149986⟩, True.intro⟩, True.intro⟩, step149987⟩, True.intro⟩, step149988⟩, step149989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42449 : Forces 13 101 9 [1,8,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87871
  decide +kernel

theorem step87872 : Forces 13 101 10 [1,0,8,0,4,7,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step322500 : Forces 13 101 13 [1,9,8,0,4,7,0,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step322501 : Forces 13 101 13 [1,9,8,12,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step322502 : Forces 13 101 13 [1,9,8,0,4,7,12,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step322503 : Forces 13 101 13 [1,9,8,0,4,7,0,6,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step322504 : Forces 13 101 13 [1,9,8,0,4,7,0,6,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228855 : Forces 13 101 12 [1,9,8,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322501⟩, True.intro⟩, True.intro⟩, step322502⟩, True.intro⟩, step322503⟩, step322504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149990 : Forces 13 101 11 [1,9,8,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228855
  decide +kernel

theorem step87873 : Forces 13 101 10 [1,9,8,0,4,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149990
  decide +kernel

theorem step87874 : Forces 13 101 10 [1,0,8,9,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step87875 : Forces 13 101 10 [1,0,8,0,4,7,9,6,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e25261292911c83162882),(1,p 0x653252812938b10830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149991 : Forces 13 101 11 [1,0,8,0,4,7,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step149992 : Forces 13 101 11 [1,10,8,0,4,7,0,6,9,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step149993 : Forces 13 101 11 [1,0,8,10,4,7,0,6,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step149994 : Forces 13 101 11 [1,0,8,0,4,7,10,6,9,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step149995 : Forces 13 101 11 [1,0,8,0,4,7,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87876 : Forces 13 101 10 [1,0,8,0,4,7,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149992⟩, True.intro⟩, step149993⟩, True.intro⟩, True.intro⟩, step149994⟩, True.intro⟩, True.intro⟩, step149995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149996 : Forces 13 101 11 [1,0,8,0,4,7,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step149997 : Forces 13 101 11 [1,10,8,0,4,7,0,6,0,9,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step149998 : Forces 13 101 11 [1,0,8,10,4,7,0,6,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step149999 : Forces 13 101 11 [1,0,8,0,4,7,10,6,0,9,3,2] [] Required := by
  refine priced 10001 [(1667,p 0xc92940d14830e1882),(833,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step150000 : Forces 13 101 11 [1,0,8,0,4,7,0,6,10,9,3,2] [] Required := by
  refine priced 10002 [(294,p 0x1320e610728d1883162882),(882,p 0x1320e610728d18830e1882),(295,p 0x1320e60e728d18830e1882)] ?_
  decide +kernel

theorem step87877 : Forces 13 101 10 [1,0,8,0,4,7,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step149996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149997⟩, True.intro⟩, step149998⟩, True.intro⟩, True.intro⟩, step149999⟩, True.intro⟩, step150000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42450 : Forces 13 101 9 [1,0,8,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87873⟩, True.intro⟩, step87874⟩, True.intro⟩, True.intro⟩, step87875⟩, True.intro⟩, step87876⟩, step87877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42451 : Forces 13 101 9 [1,0,0,8,4,7,0,6,0,0,3,2] [] Required := by
  refine priced 10005 [(108,p 0x32c9894192ce612728939069a3082),(860,p 0x32c98941320e61072883906962882),(107,p 0xcaa4a5044739838a1082),(108,p 0x324a521ce70a1082)] ?_
  decide +kernel

theorem step42452 : Forces 13 101 9 [1,0,0,0,4,7,8,6,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step87878 : Forces 13 101 10 [1,0,0,0,4,7,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step322505 : Forces 13 101 13 [1,9,0,0,4,7,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step390003 : Forces 13 101 14 [1,9,12,0,4,7,0,6,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390004 : Forces 13 101 14 [1,9,12,13,4,7,0,6,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step442090 : Forces 13 101 16 [1,9,12,0,4,7,13,6,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442091 : Forces 13 101 16 [1,9,12,15,4,7,13,6,8,0,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step442092 : Forces 13 101 16 [1,9,12,0,4,7,13,6,8,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step425916 : Forces 13 101 15 [1,9,12,0,4,7,13,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step442090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390005 : Forces 13 101 14 [1,9,12,0,4,7,13,6,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step425916
  decide +kernel

theorem step390006 : Forces 13 101 14 [1,9,12,0,4,7,0,6,8,13,3,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step322506 : Forces 13 101 13 [1,9,12,0,4,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step390003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390004⟩, True.intro⟩, True.intro⟩, step390005⟩, True.intro⟩, True.intro⟩, step390006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322507 : Forces 13 101 13 [1,9,0,12,4,7,0,6,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step322508 : Forces 13 101 13 [1,9,0,0,4,7,12,6,8,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x326292314814a38f34518828c2),(172,p 0x19314918a40d2c418820c2)] ?_
  decide +kernel

theorem step322509 : Forces 13 101 13 [1,9,0,0,4,7,0,6,8,12,3,2] [] Required := by
  refine priced 10000 [(417,p 0x1324e610728d2c318818c2),(1250,p 0x111ce60e728d2c318818c2),(416,p 0x111ce60e728d24318818c2)] ?_
  decide +kernel

theorem step228856 : Forces 13 101 12 [1,9,0,0,4,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step322505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322506⟩, step322507⟩, True.intro⟩, True.intro⟩, step322508⟩, True.intro⟩, True.intro⟩, step322509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150001 : Forces 13 101 11 [1,9,0,0,4,7,0,6,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228856
  decide +kernel

theorem step87879 : Forces 13 101 10 [1,9,0,0,4,7,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150001
  decide +kernel

theorem step87880 : Forces 13 101 10 [1,0,9,0,4,7,0,6,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step87881 : Forces 13 101 10 [1,0,0,9,4,7,0,6,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step87882 : Forces 13 101 10 [1,0,0,0,4,7,9,6,8,0,3,2] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c31452689e3882),(227,p 0x3262922d481e58e1882),(1591,p 0x38a1082)] ?_
  decide +kernel

theorem step87883 : Forces 13 101 10 [1,0,0,0,4,7,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42453 : Forces 13 101 9 [1,0,0,0,4,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step87878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87879⟩, step87880⟩, step87881⟩, True.intro⟩, True.intro⟩, step87882⟩, True.intro⟩, True.intro⟩, step87883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42454 : Forces 13 101 9 [1,0,0,0,4,7,0,6,0,8,3,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step19167 : Forces 13 101 8 [1,0,0,0,4,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42449⟩, step42450⟩, step42451⟩, True.intro⟩, True.intro⟩, step42452⟩, True.intro⟩, step42453⟩, step42454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42455 : Forces 13 101 9 [1,0,0,0,4,0,7,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step150002 : Forces 13 101 11 [1,8,0,0,4,0,7,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step228857 : Forces 13 101 12 [1,8,10,0,4,0,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step322510 : Forces 13 101 13 [1,8,10,11,4,0,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322511 : Forces 13 101 13 [1,8,10,11,4,12,7,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step322512 : Forces 13 101 13 [1,8,10,11,4,0,7,6,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step322513 : Forces 13 101 13 [1,8,10,11,4,0,7,6,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228858 : Forces 13 101 12 [1,8,10,11,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322511⟩, True.intro⟩, True.intro⟩, step322512⟩, step322513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228859 : Forces 13 101 12 [1,8,10,0,4,11,7,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step322514 : Forces 13 101 13 [1,8,10,0,4,0,7,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step425917 : Forces 13 101 15 [1,8,10,12,4,0,7,6,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step425918 : Forces 13 101 15 [1,8,10,12,4,14,7,6,11,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step425919 : Forces 13 101 15 [1,8,10,12,4,0,7,6,11,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step390007 : Forces 13 101 14 [1,8,10,12,4,0,7,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step425917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322515 : Forces 13 101 13 [1,8,10,12,4,0,7,6,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step390007
  decide +kernel

theorem step322516 : Forces 13 101 13 [1,8,10,0,4,12,7,6,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step322517 : Forces 13 101 13 [1,8,10,0,4,0,7,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228860 : Forces 13 101 12 [1,8,10,0,4,0,7,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322515⟩, True.intro⟩, step322516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322518 : Forces 13 101 13 [1,8,10,0,4,0,7,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step322519 : Forces 13 101 13 [1,8,10,12,4,0,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step322520 : Forces 13 101 13 [1,8,10,0,4,12,7,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step322521 : Forces 13 101 13 [1,8,10,0,4,0,7,6,12,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step228861 : Forces 13 101 12 [1,8,10,0,4,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step322518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322519⟩, True.intro⟩, step322520⟩, True.intro⟩, True.intro⟩, step322521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150003 : Forces 13 101 11 [1,8,10,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228858⟩, True.intro⟩, step228859⟩, True.intro⟩, True.intro⟩, step228860⟩, step228861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228862 : Forces 13 101 12 [1,8,0,10,4,0,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step322522 : Forces 13 101 13 [1,8,11,10,4,0,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322523 : Forces 13 101 13 [1,8,11,10,4,12,7,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step322524 : Forces 13 101 13 [1,8,11,10,4,0,7,6,12,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step448597 : Forces 13 101 17 [1,8,11,10,4,0,7,6,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448598 : Forces 13 101 17 [1,8,11,10,4,16,7,6,0,12,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step448599 : Forces 13 101 17 [1,8,11,10,4,0,7,6,16,12,3,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step442093 : Forces 13 101 16 [1,8,11,10,4,0,7,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step448597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448598⟩, True.intro⟩, True.intro⟩, step448599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425920 : Forces 13 101 15 [1,8,11,10,4,0,7,6,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442093
  decide +kernel

theorem step390008 : Forces 13 101 14 [1,8,11,10,4,0,7,6,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step425920
  decide +kernel

theorem step322525 : Forces 13 101 13 [1,8,11,10,4,0,7,6,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step390008
  decide +kernel

theorem step228863 : Forces 13 101 12 [1,8,11,10,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322523⟩, True.intro⟩, True.intro⟩, step322524⟩, step322525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322526 : Forces 13 101 13 [1,8,0,10,4,11,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322527 : Forces 13 101 13 [1,8,12,10,4,11,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step322528 : Forces 13 101 13 [1,8,0,10,4,11,7,6,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step322529 : Forces 13 101 13 [1,8,0,10,4,11,7,6,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228864 : Forces 13 101 12 [1,8,0,10,4,11,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322528⟩, step322529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322530 : Forces 13 101 13 [1,8,0,10,4,0,7,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step442094 : Forces 13 101 16 [1,8,12,10,4,0,7,6,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step442095 : Forces 13 101 16 [1,8,12,10,4,15,7,6,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step442096 : Forces 13 101 16 [1,8,12,10,4,0,7,6,11,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step425921 : Forces 13 101 15 [1,8,12,10,4,0,7,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step442094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390009 : Forces 13 101 14 [1,8,12,10,4,0,7,6,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step425921
  decide +kernel

theorem step322531 : Forces 13 101 13 [1,8,12,10,4,0,7,6,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step390009
  decide +kernel

theorem step322532 : Forces 13 101 13 [1,8,0,10,4,12,7,6,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629034518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step322533 : Forces 13 101 13 [1,8,0,10,4,0,7,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step228865 : Forces 13 101 12 [1,8,0,10,4,0,7,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step322530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322531⟩, True.intro⟩, True.intro⟩, step322532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228866 : Forces 13 101 12 [1,8,0,10,4,0,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step150004 : Forces 13 101 11 [1,8,0,10,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228863⟩, True.intro⟩, True.intro⟩, step228864⟩, True.intro⟩, True.intro⟩, step228865⟩, step228866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228867 : Forces 13 101 12 [1,8,0,0,4,10,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step322534 : Forces 13 101 13 [1,8,11,0,4,10,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step322535 : Forces 13 101 13 [1,8,11,12,4,10,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step442097 : Forces 13 101 16 [1,8,11,0,4,10,7,6,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442098 : Forces 13 101 16 [1,8,11,15,4,10,7,6,12,0,3,2] [] Required := by
  refine collision 0 4 5 9 35 ?_
  decide +kernel

theorem step442099 : Forces 13 101 16 [1,8,11,0,4,10,7,6,12,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step425922 : Forces 13 101 15 [1,8,11,0,4,10,7,6,12,0,3,2] [] Required := by
  refine splitGap ?_ step442097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390010 : Forces 13 101 14 [1,8,11,0,4,10,7,6,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425922
  decide +kernel

theorem step322536 : Forces 13 101 13 [1,8,11,0,4,10,7,6,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step390010
  decide +kernel

theorem step322537 : Forces 13 101 13 [1,8,11,0,4,10,7,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228868 : Forces 13 101 12 [1,8,11,0,4,10,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322536⟩, step322537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322538 : Forces 13 101 13 [1,8,0,11,4,10,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step322539 : Forces 13 101 13 [1,8,12,11,4,10,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step322540 : Forces 13 101 13 [1,8,0,11,4,10,7,6,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322541 : Forces 13 101 13 [1,8,0,11,4,10,7,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228869 : Forces 13 101 12 [1,8,0,11,4,10,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322540⟩, step322541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228870 : Forces 13 101 12 [1,8,0,0,4,10,7,6,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step228871 : Forces 13 101 12 [1,8,0,0,4,10,7,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150005 : Forces 13 101 11 [1,8,0,0,4,10,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228868⟩, step228869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228870⟩, step228871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228872 : Forces 13 101 12 [1,8,0,0,4,0,7,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step322542 : Forces 13 101 13 [1,8,11,0,4,0,7,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322543 : Forces 13 101 13 [1,8,11,12,4,0,7,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step322544 : Forces 13 101 13 [1,8,11,0,4,12,7,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322545 : Forces 13 101 13 [1,8,11,0,4,0,7,6,10,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c931468a41852082902)] ?_
  decide +kernel

theorem step228873 : Forces 13 101 12 [1,8,11,0,4,0,7,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step322542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322543⟩, True.intro⟩, step322544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228874 : Forces 13 101 12 [1,8,0,11,4,0,7,6,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step228875 : Forces 13 101 12 [1,8,0,0,4,11,7,6,10,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step228876 : Forces 13 101 12 [1,8,0,0,4,0,7,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150006 : Forces 13 101 11 [1,8,0,0,4,0,7,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step228872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228873⟩, step228874⟩, True.intro⟩, step228875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150007 : Forces 13 101 11 [1,8,0,0,4,0,7,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step87884 : Forces 13 101 10 [1,8,0,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150003⟩, step150004⟩, True.intro⟩, step150005⟩, True.intro⟩, True.intro⟩, step150006⟩, step150007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42456 : Forces 13 101 9 [1,8,0,0,4,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87884
  decide +kernel

theorem step87885 : Forces 13 101 10 [1,0,8,0,4,0,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step228877 : Forces 13 101 12 [1,9,8,0,4,0,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step322546 : Forces 13 101 13 [1,9,8,11,4,0,7,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step322547 : Forces 13 101 13 [1,9,8,11,4,12,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step322548 : Forces 13 101 13 [1,9,8,11,4,0,7,6,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step322549 : Forces 13 101 13 [1,9,8,11,4,0,7,6,0,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step228878 : Forces 13 101 12 [1,9,8,11,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step322546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322547⟩, True.intro⟩, True.intro⟩, step322548⟩, step322549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228879 : Forces 13 101 12 [1,9,8,0,4,11,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step228880 : Forces 13 101 12 [1,9,8,0,4,0,7,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step322550 : Forces 13 101 13 [1,9,8,0,4,0,7,6,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step322551 : Forces 13 101 13 [1,9,8,12,4,0,7,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step322552 : Forces 13 101 13 [1,9,8,0,4,12,7,6,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step322553 : Forces 13 101 13 [1,9,8,0,4,0,7,6,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step228881 : Forces 13 101 12 [1,9,8,0,4,0,7,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step322550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322551⟩, True.intro⟩, step322552⟩, True.intro⟩, True.intro⟩, step322553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150008 : Forces 13 101 11 [1,9,8,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228878⟩, True.intro⟩, step228879⟩, True.intro⟩, True.intro⟩, step228880⟩, step228881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87886 : Forces 13 101 10 [1,9,8,0,4,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150008
  decide +kernel

theorem step87887 : Forces 13 101 10 [1,0,8,9,4,0,7,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step87888 : Forces 13 101 10 [1,0,8,0,4,9,7,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step87889 : Forces 13 101 10 [1,0,8,0,4,0,7,6,9,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0x19314918a40c51c99262911c83162882),(285,p 0x19314918a40c51c992628f1883162882),(286,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step150009 : Forces 13 101 11 [1,0,8,0,4,0,7,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step442100 : Forces 13 101 16 [1,10,8,0,4,0,7,6,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step442101 : Forces 13 101 16 [1,10,8,15,4,0,7,6,0,9,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step442102 : Forces 13 101 16 [1,10,8,0,4,15,7,6,0,9,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step448600 : Forces 13 101 17 [1,10,8,0,4,0,7,6,15,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448601 : Forces 13 101 17 [1,10,8,16,4,0,7,6,15,9,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step448602 : Forces 13 101 17 [1,10,8,0,4,16,7,6,15,9,3,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step442103 : Forces 13 101 16 [1,10,8,0,4,0,7,6,15,9,3,2] [] Required := by
  refine splitGap ?_ step448600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448601⟩, True.intro⟩, step448602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425923 : Forces 13 101 15 [1,10,8,0,4,0,7,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step442100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442101⟩, True.intro⟩, step442102⟩, True.intro⟩, True.intro⟩, step442103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390011 : Forces 13 101 14 [1,10,8,0,4,0,7,6,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step425923
  decide +kernel

theorem step322554 : Forces 13 101 13 [1,10,8,0,4,0,7,6,0,9,3,2] [] Required := by
  refine advance 6 8 ?_ step390011
  decide +kernel

theorem step228882 : Forces 13 101 12 [1,10,8,0,4,0,7,6,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step322554
  decide +kernel

theorem step150010 : Forces 13 101 11 [1,10,8,0,4,0,7,6,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step228882
  decide +kernel

theorem step150011 : Forces 13 101 11 [1,0,8,10,4,0,7,6,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step150012 : Forces 13 101 11 [1,0,8,0,4,10,7,6,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150013 : Forces 13 101 11 [1,0,8,0,4,0,7,6,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step87890 : Forces 13 101 10 [1,0,8,0,4,0,7,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step150009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150010⟩, True.intro⟩, step150011⟩, True.intro⟩, step150012⟩, True.intro⟩, True.intro⟩, step150013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42457 : Forces 13 101 9 [1,0,8,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87886⟩, True.intro⟩, step87887⟩, True.intro⟩, step87888⟩, True.intro⟩, True.intro⟩, step87889⟩, step87890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87891 : Forces 13 101 10 [1,0,0,8,4,0,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step228883 : Forces 13 101 12 [1,9,0,8,4,0,7,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step425924 : Forces 13 101 15 [1,9,11,8,4,0,7,6,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step425925 : Forces 13 101 15 [1,9,11,8,4,14,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step425926 : Forces 13 101 15 [1,9,11,8,4,0,7,6,14,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425927 : Forces 13 101 15 [1,9,11,8,4,0,7,6,0,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step390012 : Forces 13 101 14 [1,9,11,8,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step425924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425925⟩, True.intro⟩, True.intro⟩, step425926⟩, step425927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322555 : Forces 13 101 13 [1,9,11,8,4,0,7,6,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step390012
  decide +kernel

theorem step228884 : Forces 13 101 12 [1,9,11,8,4,0,7,6,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step322555
  decide +kernel

theorem step228885 : Forces 13 101 12 [1,9,0,8,4,11,7,6,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c3c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step228886 : Forces 13 101 12 [1,9,0,8,4,0,7,6,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step228887 : Forces 13 101 12 [1,9,0,8,4,0,7,6,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step150014 : Forces 13 101 11 [1,9,0,8,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step228883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228884⟩, True.intro⟩, True.intro⟩, step228885⟩, True.intro⟩, True.intro⟩, step228886⟩, step228887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87892 : Forces 13 101 10 [1,9,0,8,4,0,7,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150014
  decide +kernel

theorem step87893 : Forces 13 101 10 [1,0,9,8,4,0,7,6,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0524e448314398818c3162882),(416,p 0x1964b4a04a4e448314398818c3162882),(417,p 0xcb24a50252722398a18c4162882)] ?_
  decide +kernel

theorem step87894 : Forces 13 101 10 [1,0,0,8,4,9,7,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step87895 : Forces 13 101 10 [1,0,0,8,4,0,7,6,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87896 : Forces 13 101 10 [1,0,0,8,4,0,7,6,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42458 : Forces 13 101 9 [1,0,0,8,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87892⟩, step87893⟩, True.intro⟩, True.intro⟩, step87894⟩, True.intro⟩, True.intro⟩, step87895⟩, step87896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42459 : Forces 13 101 9 [1,0,0,0,4,8,7,6,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42460 : Forces 13 101 9 [1,0,0,0,4,0,7,6,8,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39324c51e6962882)] ?_
  decide +kernel

theorem step42461 : Forces 13 101 9 [1,0,0,0,4,0,7,6,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step19168 : Forces 13 101 8 [1,0,0,0,4,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42456⟩, step42457⟩, step42458⟩, True.intro⟩, step42459⟩, True.intro⟩, True.intro⟩, step42460⟩, step42461⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
