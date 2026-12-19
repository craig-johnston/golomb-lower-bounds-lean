import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42376 : Forces 13 101 9 [1,0,0,0,4,6,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step228469 : Forces 13 101 12 [1,8,0,0,4,6,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step321999 : Forces 13 101 13 [1,8,11,0,4,6,0,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step322000 : Forces 13 101 13 [1,8,11,12,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x1964b4a0990730839439c8)] ?_
  decide +kernel

theorem step322001 : Forces 13 101 13 [1,8,11,0,4,6,12,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step322002 : Forces 13 101 13 [1,8,11,0,4,6,0,7,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step389704 : Forces 13 101 14 [1,8,11,0,4,6,0,7,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step389705 : Forces 13 101 14 [1,8,11,13,4,6,0,7,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389706 : Forces 13 101 14 [1,8,11,0,4,6,13,7,0,12,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389707 : Forces 13 101 14 [1,8,11,0,4,6,0,7,13,12,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step322003 : Forces 13 101 13 [1,8,11,0,4,6,0,7,0,12,3,2] [] Required := by
  refine splitGap ?_ step389704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389705⟩, True.intro⟩, True.intro⟩, step389706⟩, True.intro⟩, step389707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228470 : Forces 13 101 12 [1,8,11,0,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step321999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322000⟩, True.intro⟩, True.intro⟩, step322001⟩, True.intro⟩, step322002⟩, step322003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322004 : Forces 13 101 13 [1,8,0,11,4,6,0,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step322005 : Forces 13 101 13 [1,8,12,11,4,6,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step389708 : Forces 13 101 14 [1,8,0,11,4,6,12,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389709 : Forces 13 101 14 [1,8,13,11,4,6,12,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step389710 : Forces 13 101 14 [1,8,0,11,4,6,12,7,13,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x64c524629034518828c2),(477,p 0xc52818c6)] ?_
  decide +kernel

theorem step389711 : Forces 13 101 14 [1,8,0,11,4,6,12,7,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step322006 : Forces 13 101 13 [1,8,0,11,4,6,12,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step389708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389710⟩, step389711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389712 : Forces 13 101 14 [1,8,0,11,4,6,0,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389713 : Forces 13 101 14 [1,8,13,11,4,6,0,7,12,0,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step389714 : Forces 13 101 14 [1,8,0,11,4,6,13,7,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step425752 : Forces 13 101 15 [1,8,0,11,4,6,0,7,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step425753 : Forces 13 101 15 [1,8,14,11,4,6,0,7,12,13,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step425754 : Forces 13 101 15 [1,8,0,11,4,6,14,7,12,13,3,2] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step389715 : Forces 13 101 14 [1,8,0,11,4,6,0,7,12,13,3,2] [] Required := by
  refine splitGap ?_ step425752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322007 : Forces 13 101 13 [1,8,0,11,4,6,0,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step389712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389714⟩, True.intro⟩, True.intro⟩, step389715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322008 : Forces 13 101 13 [1,8,0,11,4,6,0,7,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228471 : Forces 13 101 12 [1,8,0,11,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step322004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322006⟩, True.intro⟩, step322007⟩, step322008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322009 : Forces 13 101 13 [1,8,0,0,4,6,11,7,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step322010 : Forces 13 101 13 [1,8,12,0,4,6,11,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step389716 : Forces 13 101 14 [1,8,0,12,4,6,11,7,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389717 : Forces 13 101 14 [1,8,13,12,4,6,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step389718 : Forces 13 101 14 [1,8,0,12,4,6,11,7,13,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x64c524629034518828c2),(477,p 0xc52818c6)] ?_
  decide +kernel

theorem step389719 : Forces 13 101 14 [1,8,0,12,4,6,11,7,0,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322011 : Forces 13 101 13 [1,8,0,12,4,6,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step389716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389718⟩, step389719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389720 : Forces 13 101 14 [1,8,0,0,4,6,11,7,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389721 : Forces 13 101 14 [1,8,13,0,4,6,11,7,12,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step389722 : Forces 13 101 14 [1,8,0,13,4,6,11,7,12,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step389723 : Forces 13 101 14 [1,8,0,0,4,6,11,7,12,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322012 : Forces 13 101 13 [1,8,0,0,4,6,11,7,12,0,3,2] [] Required := by
  refine splitGap ?_ step389720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389721⟩, step389722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322013 : Forces 13 101 13 [1,8,0,0,4,6,11,7,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228472 : Forces 13 101 12 [1,8,0,0,4,6,11,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step322009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322010⟩, step322011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322012⟩, step322013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322014 : Forces 13 101 13 [1,8,0,0,4,6,0,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step389724 : Forces 13 101 14 [1,8,12,0,4,6,0,7,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389725 : Forces 13 101 14 [1,8,12,13,4,6,0,7,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step389726 : Forces 13 101 14 [1,8,12,0,4,6,13,7,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step389727 : Forces 13 101 14 [1,8,12,0,4,6,0,7,11,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322015 : Forces 13 101 13 [1,8,12,0,4,6,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step389724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389725⟩, True.intro⟩, True.intro⟩, step389726⟩, True.intro⟩, True.intro⟩, step389727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389728 : Forces 13 101 14 [1,8,0,12,4,6,0,7,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389729 : Forces 13 101 14 [1,8,13,12,4,6,0,7,11,0,3,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step389730 : Forces 13 101 14 [1,8,0,12,4,6,13,7,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step389731 : Forces 13 101 14 [1,8,0,12,4,6,0,7,11,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step322016 : Forces 13 101 13 [1,8,0,12,4,6,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step389728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389730⟩, True.intro⟩, True.intro⟩, step389731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322017 : Forces 13 101 13 [1,8,0,0,4,6,12,7,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step389732 : Forces 13 101 14 [1,8,0,0,4,6,0,7,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step425755 : Forces 13 101 15 [1,8,13,0,4,6,0,7,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step425756 : Forces 13 101 15 [1,8,13,14,4,6,0,7,11,12,3,2] [] Required := by
  refine collision 1 4 7 12 35 ?_
  decide +kernel

theorem step425757 : Forces 13 101 15 [1,8,13,0,4,6,14,7,11,12,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step389733 : Forces 13 101 14 [1,8,13,0,4,6,0,7,11,12,3,2] [] Required := by
  refine splitGap ?_ step425755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425756⟩, True.intro⟩, True.intro⟩, step425757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389734 : Forces 13 101 14 [1,8,0,13,4,6,0,7,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389735 : Forces 13 101 14 [1,8,0,0,4,6,13,7,11,12,3,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step322018 : Forces 13 101 13 [1,8,0,0,4,6,0,7,11,12,3,2] [] Required := by
  refine splitGap ?_ step389732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389733⟩, step389734⟩, True.intro⟩, True.intro⟩, step389735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228473 : Forces 13 101 12 [1,8,0,0,4,6,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step322014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322015⟩, step322016⟩, True.intro⟩, True.intro⟩, step322017⟩, True.intro⟩, True.intro⟩, step322018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322019 : Forces 13 101 13 [1,8,0,0,4,6,0,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step389736 : Forces 13 101 14 [1,8,12,0,4,6,0,7,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442036 : Forces 13 101 16 [1,8,12,13,4,6,0,7,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442037 : Forces 13 101 16 [1,8,12,13,4,6,15,7,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step442038 : Forces 13 101 16 [1,8,12,13,4,6,0,7,15,11,3,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step425758 : Forces 13 101 15 [1,8,12,13,4,6,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step442036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442037⟩, True.intro⟩, step442038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389737 : Forces 13 101 14 [1,8,12,13,4,6,0,7,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425758
  decide +kernel

theorem step389738 : Forces 13 101 14 [1,8,12,0,4,6,13,7,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step389739 : Forces 13 101 14 [1,8,12,0,4,6,0,7,13,11,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step322020 : Forces 13 101 13 [1,8,12,0,4,6,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step389736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389737⟩, True.intro⟩, True.intro⟩, step389738⟩, True.intro⟩, step389739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322021 : Forces 13 101 13 [1,8,0,12,4,6,0,7,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step389740 : Forces 13 101 14 [1,8,0,0,4,6,12,7,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step389741 : Forces 13 101 14 [1,8,13,0,4,6,12,7,0,11,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step389742 : Forces 13 101 14 [1,8,0,13,4,6,12,7,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step389743 : Forces 13 101 14 [1,8,0,0,4,6,12,7,13,11,3,2] [] Required := by
  refine collision 4 8 8 12 29 ?_
  decide +kernel

theorem step322022 : Forces 13 101 13 [1,8,0,0,4,6,12,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step389740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389741⟩, step389742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389744 : Forces 13 101 14 [1,8,0,0,4,6,0,7,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step442039 : Forces 13 101 16 [1,8,13,0,4,6,0,7,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step442040 : Forces 13 101 16 [1,8,13,15,4,6,0,7,12,11,3,2] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step442041 : Forces 13 101 16 [1,8,13,0,4,6,15,7,12,11,3,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step425759 : Forces 13 101 15 [1,8,13,0,4,6,0,7,12,11,3,2] [] Required := by
  refine splitGap ?_ step442039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442040⟩, True.intro⟩, True.intro⟩, step442041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389745 : Forces 13 101 14 [1,8,13,0,4,6,0,7,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425759
  decide +kernel

theorem step389746 : Forces 13 101 14 [1,8,0,13,4,6,0,7,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step389747 : Forces 13 101 14 [1,8,0,0,4,6,13,7,12,11,3,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step322023 : Forces 13 101 13 [1,8,0,0,4,6,0,7,12,11,3,2] [] Required := by
  refine splitGap ?_ step389744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389745⟩, step389746⟩, True.intro⟩, True.intro⟩, step389747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228474 : Forces 13 101 12 [1,8,0,0,4,6,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step322019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322020⟩, step322021⟩, True.intro⟩, True.intro⟩, step322022⟩, True.intro⟩, step322023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149764 : Forces 13 101 11 [1,8,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step228469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228470⟩, step228471⟩, True.intro⟩, True.intro⟩, step228472⟩, True.intro⟩, step228473⟩, step228474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87697 : Forces 13 101 10 [1,8,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149764
  decide +kernel

theorem step42377 : Forces 13 101 9 [1,8,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87697
  decide +kernel

theorem step87698 : Forces 13 101 10 [1,0,8,0,4,6,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step87699 : Forces 13 101 10 [1,9,8,0,4,6,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step87700 : Forces 13 101 10 [1,0,8,9,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step87701 : Forces 13 101 10 [1,0,8,0,4,6,9,7,0,0,3,2] [] Required := by
  refine priced 10001 [(1591,p 0x657252812938d14830e1882),(227,p 0x653252812938d14830e1882),(455,p 0xca64a5014840e1882),(454,p 0x25290a1082)] ?_
  decide +kernel

theorem step228475 : Forces 13 101 12 [1,0,8,0,4,6,0,7,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step389748 : Forces 13 101 14 [1,11,8,0,4,6,0,7,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389749 : Forces 13 101 14 [1,11,8,13,4,6,0,7,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step389750 : Forces 13 101 14 [1,11,8,0,4,6,13,7,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389751 : Forces 13 101 14 [1,11,8,0,4,6,0,7,9,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step322024 : Forces 13 101 13 [1,11,8,0,4,6,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step389748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389749⟩, True.intro⟩, True.intro⟩, step389750⟩, True.intro⟩, True.intro⟩, step389751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228476 : Forces 13 101 12 [1,11,8,0,4,6,0,7,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step322024
  decide +kernel

theorem step228477 : Forces 13 101 12 [1,0,8,11,4,6,0,7,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step228478 : Forces 13 101 12 [1,0,8,0,4,6,11,7,9,0,3,2] [] Required := by
  refine priced 3333 [(174,p 0xc98a48c520628e314618a29320831a3082),(25,p 0x19314916a4111c831a3082)] ?_
  decide +kernel

theorem step228479 : Forces 13 101 12 [1,0,8,0,4,6,0,7,9,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149765 : Forces 13 101 11 [1,0,8,0,4,6,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step228475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228476⟩, True.intro⟩, step228477⟩, True.intro⟩, True.intro⟩, step228478⟩, True.intro⟩, True.intro⟩, step228479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87702 : Forces 13 101 10 [1,0,8,0,4,6,0,7,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149765
  decide +kernel

theorem step228480 : Forces 13 101 12 [1,0,8,0,4,6,0,7,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step228481 : Forces 13 101 12 [1,11,8,0,4,6,0,7,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step228482 : Forces 13 101 12 [1,0,8,11,4,6,0,7,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step228483 : Forces 13 101 12 [1,0,8,0,4,6,11,7,0,9,3,2] [] Required := by
  refine priced 40 [(4,p 0xc94940d14830e1882),(1,p 0xa92940d14830e1882),(4,p 0xa92940b10830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step228484 : Forces 13 101 12 [1,0,8,0,4,6,0,7,11,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step149766 : Forces 13 101 11 [1,0,8,0,4,6,0,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step228480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step228481⟩, True.intro⟩, step228482⟩, True.intro⟩, True.intro⟩, step228483⟩, True.intro⟩, step228484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87703 : Forces 13 101 10 [1,0,8,0,4,6,0,7,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step149766
  decide +kernel

theorem step42378 : Forces 13 101 9 [1,0,8,0,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87699⟩, True.intro⟩, step87700⟩, True.intro⟩, True.intro⟩, step87701⟩, True.intro⟩, step87702⟩, step87703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42379 : Forces 13 101 9 [1,0,0,8,4,6,0,7,0,0,3,2] [] Required := by
  refine priced 10005 [(108,p 0x32c9894192ce612728939069a3082),(860,p 0x32c98941320e61072883906962882),(107,p 0xcaa4a5044739838a1082),(108,p 0x324a521ce70a1082)] ?_
  decide +kernel

theorem step42380 : Forces 13 101 9 [1,0,0,0,4,6,8,7,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step87704 : Forces 13 101 10 [1,0,0,0,4,6,0,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step87705 : Forces 13 101 10 [1,9,0,0,4,6,0,7,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step87706 : Forces 13 101 10 [1,0,9,0,4,6,0,7,8,0,3,2] [] Required := by
  refine priced 10001 [(556,p 0x19314918a41324e612728f1883162882),(370,p 0x19314918a41324e610728d1883122082),(185,p 0x19314918a41324e610728d14830e1882),(1296,p 0xa1082)] ?_
  decide +kernel

theorem step87707 : Forces 13 101 10 [1,0,0,9,4,6,0,7,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step87708 : Forces 13 101 10 [1,0,0,0,4,6,9,7,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87709 : Forces 13 101 10 [1,0,0,0,4,6,0,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step42381 : Forces 13 101 9 [1,0,0,0,4,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step87704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87705⟩, step87706⟩, step87707⟩, True.intro⟩, True.intro⟩, step87708⟩, True.intro⟩, True.intro⟩, step87709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87710 : Forces 13 101 10 [1,0,0,0,4,6,0,7,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step87711 : Forces 13 101 10 [1,9,0,0,4,6,0,7,0,8,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step322025 : Forces 13 101 13 [1,0,9,0,4,6,0,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step322026 : Forces 13 101 13 [1,12,9,0,4,6,0,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step322027 : Forces 13 101 13 [1,0,9,12,4,6,0,7,0,8,3,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step322028 : Forces 13 101 13 [1,0,9,0,4,6,12,7,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94940d14830e1882),(1666,p 0x10840a1082)] ?_
  decide +kernel

theorem step322029 : Forces 13 101 13 [1,0,9,0,4,6,0,7,12,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1120e610728d14830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step228485 : Forces 13 101 12 [1,0,9,0,4,6,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step322025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step322026⟩, True.intro⟩, step322027⟩, True.intro⟩, True.intro⟩, step322028⟩, True.intro⟩, step322029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149767 : Forces 13 101 11 [1,0,9,0,4,6,0,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step228485
  decide +kernel

theorem step87712 : Forces 13 101 10 [1,0,9,0,4,6,0,7,0,8,3,2] [] Required := by
  refine advance 4 6 ?_ step149767
  decide +kernel

theorem step87713 : Forces 13 101 10 [1,0,0,9,4,6,0,7,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step87714 : Forces 13 101 10 [1,0,0,0,4,6,9,7,0,8,3,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e2d26226922082),(1,p 0x25291238a1082),(4,p 0x1238a1082)] ?_
  decide +kernel

theorem step87715 : Forces 13 101 10 [1,0,0,0,4,6,0,7,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc20e51e5962882),(1,p 0x2641cc1ce51a4922082),(1,p 0x111ce61638e1882)] ?_
  decide +kernel

theorem step42382 : Forces 13 101 9 [1,0,0,0,4,6,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step87710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87711⟩, step87712⟩, step87713⟩, True.intro⟩, True.intro⟩, step87714⟩, True.intro⟩, step87715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19152 : Forces 13 101 8 [1,0,0,0,4,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42377⟩, step42378⟩, step42379⟩, True.intro⟩, True.intro⟩, step42380⟩, True.intro⟩, step42381⟩, step42382⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
