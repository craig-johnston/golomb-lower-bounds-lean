import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5917 : Forces 13 101 7 [1,0,0,0,4,0,0,2,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step60398 : Forces 13 101 10 [1,6,0,0,4,0,0,2,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112971 : Forces 13 101 11 [1,6,9,0,4,0,0,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step112972 : Forces 13 101 11 [1,6,9,10,4,0,0,2,0,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x32b9694134483143188)] ?_
  decide +kernel

theorem step180621 : Forces 13 101 12 [1,6,9,0,4,10,0,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180622 : Forces 13 101 12 [1,6,9,11,4,10,0,2,0,0,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step268522 : Forces 13 101 13 [1,6,9,0,4,10,11,2,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step268523 : Forces 13 101 13 [1,6,9,12,4,10,11,2,0,0,5,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step268524 : Forces 13 101 13 [1,6,9,0,4,10,11,2,12,0,5,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step268525 : Forces 13 101 13 [1,6,9,0,4,10,11,2,0,12,5,3] [] Required := by
  refine priced 10000 [(476,p 0xa94940949c68a41852082902),(1905,p 0x4c94a02908),(1905,p 0x4c94a02108)] ?_
  decide +kernel

theorem step180623 : Forces 13 101 12 [1,6,9,0,4,10,11,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step268522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268524⟩, step268525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180624 : Forces 13 101 12 [1,6,9,0,4,10,0,2,11,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939468c41852082902),(527,p 0xc98a48c520992730939468a41852082902)] ?_
  decide +kernel

theorem step180625 : Forces 13 101 12 [1,6,9,0,4,10,0,2,0,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step112973 : Forces 13 101 11 [1,6,9,0,4,10,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180622⟩, True.intro⟩, True.intro⟩, step180623⟩, True.intro⟩, step180624⟩, step180625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180626 : Forces 13 101 12 [1,6,9,0,4,0,10,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step180627 : Forces 13 101 12 [1,6,9,11,4,0,10,2,0,0,5,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step180628 : Forces 13 101 12 [1,6,9,0,4,11,10,2,0,0,5,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step180629 : Forces 13 101 12 [1,6,9,0,4,0,10,2,11,0,5,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step180630 : Forces 13 101 12 [1,6,9,0,4,0,10,2,0,11,5,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step112974 : Forces 13 101 11 [1,6,9,0,4,0,10,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180627⟩, True.intro⟩, step180628⟩, True.intro⟩, True.intro⟩, step180629⟩, step180630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112975 : Forces 13 101 11 [1,6,9,0,4,0,0,2,10,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step112976 : Forces 13 101 11 [1,6,9,0,4,0,0,2,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step60399 : Forces 13 101 10 [1,6,9,0,4,0,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step112971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112972⟩, True.intro⟩, step112973⟩, step112974⟩, True.intro⟩, step112975⟩, step112976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60400 : Forces 13 101 10 [1,6,0,9,4,0,0,2,0,0,5,3] [] Required := by
  refine priced 9996 [(345,p 0x32c989417448314418834518828c2),(345,p 0x32c989413448314418834518828c2),(344,p 0x32c98941344831441882c518828c2)] ?_
  decide +kernel

theorem step112977 : Forces 13 101 11 [1,6,0,0,4,9,0,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180631 : Forces 13 101 12 [1,6,10,0,4,9,0,2,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step180632 : Forces 13 101 12 [1,6,10,11,4,9,0,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step180633 : Forces 13 101 12 [1,6,10,0,4,9,11,2,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step180634 : Forces 13 101 12 [1,6,10,0,4,9,0,2,11,0,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step180635 : Forces 13 101 12 [1,6,10,0,4,9,0,2,0,11,5,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step112978 : Forces 13 101 11 [1,6,10,0,4,9,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step180631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180632⟩, True.intro⟩, True.intro⟩, step180633⟩, True.intro⟩, step180634⟩, step180635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112979 : Forces 13 101 11 [1,6,0,10,4,9,0,2,0,0,5,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step112980 : Forces 13 101 11 [1,6,0,0,4,9,10,2,0,0,5,3] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112981 : Forces 13 101 11 [1,6,0,0,4,9,0,2,10,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step180636 : Forces 13 101 12 [1,6,0,0,4,9,0,2,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step180637 : Forces 13 101 12 [1,6,11,0,4,9,0,2,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step180638 : Forces 13 101 12 [1,6,0,11,4,9,0,2,0,10,5,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step180639 : Forces 13 101 12 [1,6,0,0,4,9,11,2,0,10,5,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step180640 : Forces 13 101 12 [1,6,0,0,4,9,0,2,11,10,5,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step112982 : Forces 13 101 11 [1,6,0,0,4,9,0,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step180636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180637⟩, step180638⟩, True.intro⟩, True.intro⟩, step180639⟩, True.intro⟩, step180640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60401 : Forces 13 101 10 [1,6,0,0,4,9,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step112977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112978⟩, step112979⟩, True.intro⟩, True.intro⟩, step112980⟩, True.intro⟩, step112981⟩, step112982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112983 : Forces 13 101 11 [1,6,0,0,4,0,9,2,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268526 : Forces 13 101 13 [1,6,10,0,4,0,9,2,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step268527 : Forces 13 101 13 [1,6,10,12,4,0,9,2,0,0,5,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step268528 : Forces 13 101 13 [1,6,10,0,4,12,9,2,0,0,5,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step268529 : Forces 13 101 13 [1,6,10,0,4,0,9,2,12,0,5,3] [] Required := by
  refine priced 10002 [(222,p 0xc98a48c520628e4c931488c41852082902),(445,p 0xc98a48c5205a8e4c931488c41852082902),(222,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step268530 : Forces 13 101 13 [1,6,10,0,4,0,9,2,0,12,5,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step180641 : Forces 13 101 12 [1,6,10,0,4,0,9,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step268526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268527⟩, True.intro⟩, step268528⟩, True.intro⟩, True.intro⟩, step268529⟩, step268530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112984 : Forces 13 101 11 [1,6,10,0,4,0,9,2,0,0,5,3] [] Required := by
  refine advance 6 8 ?_ step180641
  decide +kernel

theorem step112985 : Forces 13 101 11 [1,6,0,10,4,0,9,2,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step112986 : Forces 13 101 11 [1,6,0,0,4,10,9,2,0,0,5,3] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112987 : Forces 13 101 11 [1,6,0,0,4,0,9,2,10,0,5,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step268531 : Forces 13 101 13 [1,6,0,0,4,0,9,2,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268532 : Forces 13 101 13 [1,6,12,0,4,0,9,2,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step357984 : Forces 13 101 14 [1,6,0,12,4,0,9,2,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408384 : Forces 13 101 15 [1,6,13,12,4,0,9,2,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408385 : Forces 13 101 15 [1,6,13,12,4,14,9,2,0,10,5,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step408386 : Forces 13 101 15 [1,6,13,12,4,0,9,2,14,10,5,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step357985 : Forces 13 101 14 [1,6,13,12,4,0,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step408384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408385⟩, True.intro⟩, True.intro⟩, step408386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408387 : Forces 13 101 15 [1,6,0,12,4,13,9,2,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408388 : Forces 13 101 15 [1,6,14,12,4,13,9,2,0,10,5,3] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step408389 : Forces 13 101 15 [1,6,0,12,4,13,9,2,14,10,5,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step357986 : Forces 13 101 14 [1,6,0,12,4,13,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step408387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357987 : Forces 13 101 14 [1,6,0,12,4,0,9,2,13,10,5,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268533 : Forces 13 101 13 [1,6,0,12,4,0,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step357984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357985⟩, True.intro⟩, True.intro⟩, step357986⟩, True.intro⟩, True.intro⟩, step357987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357988 : Forces 13 101 14 [1,6,0,0,4,12,9,2,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357989 : Forces 13 101 14 [1,6,13,0,4,12,9,2,0,10,5,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step408390 : Forces 13 101 15 [1,6,0,13,4,12,9,2,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408391 : Forces 13 101 15 [1,6,14,13,4,12,9,2,0,10,5,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step408392 : Forces 13 101 15 [1,6,0,13,4,12,9,2,14,10,5,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step357990 : Forces 13 101 14 [1,6,0,13,4,12,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step408390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357991 : Forces 13 101 14 [1,6,0,0,4,12,9,2,13,10,5,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step268534 : Forces 13 101 13 [1,6,0,0,4,12,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step357988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357989⟩, step357990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268535 : Forces 13 101 13 [1,6,0,0,4,0,9,2,12,10,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step180642 : Forces 13 101 12 [1,6,0,0,4,0,9,2,0,10,5,3] [] Required := by
  refine splitGap ?_ step268531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268532⟩, step268533⟩, True.intro⟩, step268534⟩, True.intro⟩, True.intro⟩, step268535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112988 : Forces 13 101 11 [1,6,0,0,4,0,9,2,0,10,5,3] [] Required := by
  refine advance 6 8 ?_ step180642
  decide +kernel

theorem step60402 : Forces 13 101 10 [1,6,0,0,4,0,9,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step112983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112984⟩, step112985⟩, True.intro⟩, step112986⟩, True.intro⟩, True.intro⟩, step112987⟩, step112988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60403 : Forces 13 101 10 [1,6,0,0,4,0,0,2,9,0,5,3] [] Required := by
  refine priced 10000 [(333,p 0x32629231482e992628f34518828c2),(334,p 0x32629231482a992628d34518828c2),(333,p 0x326292314826990628d2c518828c2),(333,p 0x631818c6)] ?_
  decide +kernel

theorem step112989 : Forces 13 101 11 [1,6,0,0,4,0,0,2,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step112990 : Forces 13 101 11 [1,6,10,0,4,0,0,2,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step112991 : Forces 13 101 11 [1,6,0,10,4,0,0,2,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step112992 : Forces 13 101 11 [1,6,0,0,4,10,0,2,0,9,5,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step180643 : Forces 13 101 12 [1,6,0,0,4,0,10,2,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180644 : Forces 13 101 12 [1,6,11,0,4,0,10,2,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step357992 : Forces 13 101 14 [1,6,0,11,4,0,10,2,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step445111 : Forces 13 101 17 [1,6,13,11,4,0,10,2,0,9,5,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445112 : Forces 13 101 17 [1,6,13,11,4,16,10,2,0,9,5,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step445113 : Forces 13 101 17 [1,6,13,11,4,0,10,2,16,9,5,3] [] Required := by
  refine collision 1 4 8 11 30 ?_
  decide +kernel

theorem step433981 : Forces 13 101 16 [1,6,13,11,4,0,10,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step445111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445112⟩, True.intro⟩, True.intro⟩, step445113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408393 : Forces 13 101 15 [1,6,13,11,4,0,10,2,0,9,5,3] [] Required := by
  refine advance 3 5 ?_ step433981
  decide +kernel

theorem step357993 : Forces 13 101 14 [1,6,13,11,4,0,10,2,0,9,5,3] [] Required := by
  refine advance 9 11 ?_ step408393
  decide +kernel

theorem step357994 : Forces 13 101 14 [1,6,0,11,4,13,10,2,0,9,5,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step357995 : Forces 13 101 14 [1,6,0,11,4,0,10,2,13,9,5,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step268536 : Forces 13 101 13 [1,6,0,11,4,0,10,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step357992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357993⟩, True.intro⟩, True.intro⟩, step357994⟩, True.intro⟩, True.intro⟩, step357995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180645 : Forces 13 101 12 [1,6,0,11,4,0,10,2,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step268536
  decide +kernel

theorem step357996 : Forces 13 101 14 [1,6,0,0,4,11,10,2,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step357997 : Forces 13 101 14 [1,6,13,0,4,11,10,2,0,9,5,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step357998 : Forces 13 101 14 [1,6,0,13,4,11,10,2,0,9,5,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step357999 : Forces 13 101 14 [1,6,0,0,4,11,10,2,13,9,5,3] [] Required := by
  refine collision 4 8 8 11 27 ?_
  decide +kernel

theorem step268537 : Forces 13 101 13 [1,6,0,0,4,11,10,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step357996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357997⟩, step357998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180646 : Forces 13 101 12 [1,6,0,0,4,11,10,2,0,9,5,3] [] Required := by
  refine advance 6 8 ?_ step268537
  decide +kernel

theorem step180647 : Forces 13 101 12 [1,6,0,0,4,0,10,2,11,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step112993 : Forces 13 101 11 [1,6,0,0,4,0,10,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step180643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180644⟩, step180645⟩, True.intro⟩, step180646⟩, True.intro⟩, True.intro⟩, step180647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112994 : Forces 13 101 11 [1,6,0,0,4,0,0,2,10,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step60404 : Forces 13 101 10 [1,6,0,0,4,0,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step112989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112990⟩, step112991⟩, True.intro⟩, step112992⟩, step112993⟩, True.intro⟩, step112994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28186 : Forces 13 101 9 [1,6,0,0,4,0,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step60398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60399⟩, step60400⟩, True.intro⟩, step60401⟩, step60402⟩, True.intro⟩, step60403⟩, step60404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12874 : Forces 13 101 8 [1,6,0,0,4,0,0,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28186
  decide +kernel

theorem step5918 : Forces 13 101 7 [1,6,0,0,4,0,0,2,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step12874
  decide +kernel

theorem step12875 : Forces 13 101 8 [1,0,6,0,4,0,0,2,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step12876 : Forces 13 101 8 [1,7,6,0,4,0,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12877 : Forces 13 101 8 [1,0,6,7,4,0,0,2,0,0,5,3] [] Required := by
  refine priced 10000 [(411,p 0x32c9894154c8314318818c3162882),(222,p 0x32c9894134c8314318818c3162882),(126,p 0x1964b4a09a2418a18c4162882),(159,p 0xcae52504d120c5162882),(601,p 0xca64a5045118c50e1882),(32,p 0x32992941118c60e1882),(31,p 0xa92949118c60e1882)] ?_
  decide +kernel

theorem step60405 : Forces 13 101 10 [1,0,6,0,4,7,0,2,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step268538 : Forces 13 101 13 [1,9,6,0,4,7,0,2,0,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step268539 : Forces 13 101 13 [1,9,6,12,4,7,0,2,0,0,5,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step268540 : Forces 13 101 13 [1,9,6,0,4,7,12,2,0,0,5,3] [] Required := by
  refine priced 10001 [(526,p 0x32a92940949c68a41842082102),(1579,p 0xcaa4a502527162106),(527,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step268541 : Forces 13 101 13 [1,9,6,0,4,7,0,2,12,0,5,3] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520a92730939478c41862083102),(271,p 0xc98a48c520992730939468c41852082902),(270,p 0xc98a48c520992730939468a41842082102),(270,p 0xc98a48c520992730839468a41842082102)] ?_
  decide +kernel

theorem step358000 : Forces 13 101 14 [1,9,6,0,4,7,0,2,0,12,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step358001 : Forces 13 101 14 [1,9,6,13,4,7,0,2,0,12,5,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step358002 : Forces 13 101 14 [1,9,6,0,4,7,13,2,0,12,5,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step358003 : Forces 13 101 14 [1,9,6,0,4,7,0,2,13,12,5,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step268542 : Forces 13 101 13 [1,9,6,0,4,7,0,2,0,12,5,3] [] Required := by
  refine splitGap ?_ step358000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358001⟩, True.intro⟩, True.intro⟩, step358002⟩, True.intro⟩, step358003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180648 : Forces 13 101 12 [1,9,6,0,4,7,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step268538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268539⟩, True.intro⟩, True.intro⟩, step268540⟩, True.intro⟩, step268541⟩, step268542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112995 : Forces 13 101 11 [1,9,6,0,4,7,0,2,0,0,5,3] [] Required := by
  refine advance 4 6 ?_ step180648
  decide +kernel

theorem step60406 : Forces 13 101 10 [1,9,6,0,4,7,0,2,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step112995
  decide +kernel

theorem step60407 : Forces 13 101 10 [1,0,6,9,4,7,0,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step60408 : Forces 13 101 10 [1,0,6,0,4,7,9,2,0,0,5,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60409 : Forces 13 101 10 [1,0,6,0,4,7,0,2,9,0,5,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step112996 : Forces 13 101 11 [1,0,6,0,4,7,0,2,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step112997 : Forces 13 101 11 [1,10,6,0,4,7,0,2,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step112998 : Forces 13 101 11 [1,0,6,10,4,7,0,2,0,9,5,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step112999 : Forces 13 101 11 [1,0,6,0,4,7,10,2,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step113000 : Forces 13 101 11 [1,0,6,0,4,7,0,2,10,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step60410 : Forces 13 101 10 [1,0,6,0,4,7,0,2,0,9,5,3] [] Required := by
  refine splitGap ?_ step112996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step112997⟩, True.intro⟩, step112998⟩, True.intro⟩, True.intro⟩, step112999⟩, True.intro⟩, step113000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28187 : Forces 13 101 9 [1,0,6,0,4,7,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step60405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60406⟩, True.intro⟩, step60407⟩, True.intro⟩, True.intro⟩, step60408⟩, True.intro⟩, step60409⟩, step60410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12878 : Forces 13 101 8 [1,0,6,0,4,7,0,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28187
  decide +kernel

theorem step12879 : Forces 13 101 8 [1,0,6,0,4,0,7,2,0,0,5,3] [] Required := by
  refine priced 9998 [(357,p 0x32c98940c49c992629120831a3082),(357,p 0x32c98940c49c99262911883162882),(1429,p 0x294a0a1082),(357,p 0xa1082)] ?_
  decide +kernel

theorem step12880 : Forces 13 101 8 [1,0,6,0,4,0,0,2,7,0,5,3] [] Required := by
  refine priced 9999 [(89,p 0x326292314832a9262911883162882),(179,p 0x326292314832a92628d1883162882),(89,p 0x32629231482a992628d1883162882),(625,p 0x326292314826990628d1883162882),(89,p 0x4d118c50e1882)] ?_
  decide +kernel

theorem step60411 : Forces 13 101 10 [1,0,6,0,4,0,0,2,0,7,5,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step60412 : Forces 13 101 10 [1,9,6,0,4,0,0,2,0,7,5,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step60413 : Forces 13 101 10 [1,0,6,9,4,0,0,2,0,7,5,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step113001 : Forces 13 101 11 [1,0,6,0,4,9,0,2,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step113002 : Forces 13 101 11 [1,10,6,0,4,9,0,2,0,7,5,3] [] Required := by
  refine priced 9999 [(769,p 0x64c4a0990730839468c41852082902),(769,p 0x992940839c2108),(1539,p 0x12948839c2108)] ?_
  decide +kernel

theorem step113003 : Forces 13 101 11 [1,0,6,10,4,9,0,2,0,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step113004 : Forces 13 101 11 [1,0,6,0,4,9,10,2,0,7,5,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113005 : Forces 13 101 11 [1,0,6,0,4,9,0,2,10,7,5,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60414 : Forces 13 101 10 [1,0,6,0,4,9,0,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step113001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113002⟩, True.intro⟩, step113003⟩, True.intro⟩, True.intro⟩, step113004⟩, True.intro⟩, step113005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113006 : Forces 13 101 11 [1,0,6,0,4,0,9,2,0,7,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step113007 : Forces 13 101 11 [1,10,6,0,4,0,9,2,0,7,5,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step113008 : Forces 13 101 11 [1,0,6,10,4,0,9,2,0,7,5,3] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step113009 : Forces 13 101 11 [1,0,6,0,4,10,9,2,0,7,5,3] [] Required := by
  refine priced 10002 [(139,p 0x64c4a0624e2d2614929320831a3082),(139,p 0x64c4a0624e292612929120831a3082),(1805,p 0x13252812938b10830e1882)] ?_
  decide +kernel

theorem step113010 : Forces 13 101 11 [1,0,6,0,4,0,9,2,10,7,5,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60415 : Forces 13 101 10 [1,0,6,0,4,0,9,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step113006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113007⟩, True.intro⟩, step113008⟩, True.intro⟩, step113009⟩, True.intro⟩, True.intro⟩, step113010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60416 : Forces 13 101 10 [1,0,6,0,4,0,0,2,9,7,5,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step28188 : Forces 13 101 9 [1,0,6,0,4,0,0,2,0,7,5,3] [] Required := by
  refine splitGap ?_ step60411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60412⟩, True.intro⟩, step60413⟩, True.intro⟩, step60414⟩, step60415⟩, True.intro⟩, step60416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12881 : Forces 13 101 8 [1,0,6,0,4,0,0,2,0,7,5,3] [] Required := by
  refine advance 10 12 ?_ step28188
  decide +kernel

theorem step5919 : Forces 13 101 7 [1,0,6,0,4,0,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step12875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12876⟩, True.intro⟩, step12877⟩, True.intro⟩, step12878⟩, step12879⟩, True.intro⟩, step12880⟩, step12881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5920 : Forces 13 101 7 [1,0,0,6,4,0,0,2,0,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x65931282699062883106962882),(527,p 0x65931282689062873105962882)] ?_
  decide +kernel

theorem step12882 : Forces 13 101 8 [1,0,0,0,4,6,0,2,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step12883 : Forces 13 101 8 [1,7,0,0,4,6,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step60417 : Forces 13 101 10 [1,0,7,0,4,6,0,2,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step60418 : Forces 13 101 10 [1,9,7,0,4,6,0,2,0,0,5,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step60419 : Forces 13 101 10 [1,0,7,9,4,6,0,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step60420 : Forces 13 101 10 [1,0,7,0,4,6,9,2,0,0,5,3] [] Required := by
  refine priced 10000 [(313,p 0x1964c4a0624e312612929120831e3882),(138,p 0xcb2625031271693111c83162882),(487,p 0x653252812938910830e1882),(312,p 0xc92948910830e1882),(486,p 0xb92948910830e1882)] ?_
  decide +kernel

theorem step60421 : Forces 13 101 10 [1,0,7,0,4,6,0,2,9,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step60422 : Forces 13 101 10 [1,0,7,0,4,6,0,2,0,9,5,3] [] Required := by
  refine priced 10000 [(244,p 0xc98941324e610728d1883162882),(244,p 0xc98941324e610728d1883122082),(244,p 0xc98941320e610728d1883122082),(731,p 0xa94941120e610728d14830e1882),(1098,p 0xa1082)] ?_
  decide +kernel

theorem step28189 : Forces 13 101 9 [1,0,7,0,4,6,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step60417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60418⟩, True.intro⟩, step60419⟩, True.intro⟩, True.intro⟩, step60420⟩, True.intro⟩, step60421⟩, step60422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12884 : Forces 13 101 8 [1,0,7,0,4,6,0,2,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step28189
  decide +kernel

theorem step12885 : Forces 13 101 8 [1,0,0,7,4,6,0,2,0,0,5,3] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c98941120e61072883906962882)] ?_
  decide +kernel

theorem step12886 : Forces 13 101 8 [1,0,0,0,4,6,7,2,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25261e5962882),(1,p 0xcb24a5025271a4922082),(1,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step12887 : Forces 13 101 8 [1,0,0,0,4,6,0,2,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a49cc24e51a6962882)] ?_
  decide +kernel

theorem step12888 : Forces 13 101 8 [1,0,0,0,4,6,0,2,0,7,5,3] [] Required := by
  refine priced 10002 [(667,p 0x1931282a49cc20e5226962882),(222,p 0x1931282241cc20e51a58e1882),(222,p 0x1529282241cc20e51a48e1882),(1333,p 0x38a1082),(112,p 0xa1082)] ?_
  decide +kernel

theorem step5921 : Forces 13 101 7 [1,0,0,0,4,6,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step12882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12883⟩, step12884⟩, step12885⟩, True.intro⟩, True.intro⟩, step12886⟩, True.intro⟩, step12887⟩, step12888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5922 : Forces 13 101 7 [1,0,0,0,4,0,6,2,0,0,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step5923 : Forces 13 101 7 [1,0,0,0,4,0,0,2,6,0,5,3] [] Required := by
  refine collision 7 9 10 12 8 ?_
  decide +kernel

theorem step12889 : Forces 13 101 8 [1,0,0,0,4,0,0,2,0,6,5,3] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step12890 : Forces 13 101 8 [1,7,0,0,4,0,0,2,0,6,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step12891 : Forces 13 101 8 [1,0,7,0,4,0,0,2,0,6,5,3] [] Required := by
  refine priced 10 [(1,p 0x1931282a890628d1883162882),(1,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step12892 : Forces 13 101 8 [1,0,0,7,4,0,0,2,0,6,5,3] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step12893 : Forces 13 101 8 [1,0,0,0,4,7,0,2,0,6,5,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step12894 : Forces 13 101 8 [1,0,0,0,4,0,7,2,0,6,5,3] [] Required := by
  refine priced 9998 [(561,p 0x19312818939324c5226962882),(102,p 0x19312816939120c51a5962882),(510,p 0x99294111cc51638e1882),(1327,p 0x1238a1082)] ?_
  decide +kernel

theorem step12895 : Forces 13 101 8 [1,0,0,0,4,0,0,2,7,6,5,3] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step5924 : Forces 13 101 7 [1,0,0,0,4,0,0,2,0,6,5,3] [] Required := by
  refine splitGap ?_ step12889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12890⟩, step12891⟩, step12892⟩, True.intro⟩, step12893⟩, step12894⟩, True.intro⟩, step12895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2263 : Forces 13 101 6 [1,0,0,0,4,0,0,2,0,0,5,3] [] Required := by
  refine splitGap ?_ step5917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5918⟩, step5919⟩, step5920⟩, True.intro⟩, step5921⟩, step5922⟩, True.intro⟩, step5923⟩, step5924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2264 : Forces 13 101 6 [1,0,0,0,0,4,0,2,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504c939889e5962882),(1,p 0x32cb24a504c839879a4922082),(1,p 0x32ca64a5044739869638e1882)] ?_
  decide +kernel

theorem step12896 : Forces 13 101 8 [1,5,0,0,0,4,0,2,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28190 : Forces 13 101 9 [1,5,7,0,0,4,0,2,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step28191 : Forces 13 101 9 [1,5,7,8,0,4,0,2,0,0,0,3] [] Required := by
  refine priced 10003 [(67,p 0x65964c4a0a92731120a40c51862883142),(269,p 0x65964c4a0992730d18a40c51852882942),(738,p 0x1965529282649cc3462902946),(1074,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step28192 : Forces 13 101 9 [1,5,7,0,8,4,0,2,0,0,0,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step28193 : Forces 13 101 9 [1,5,7,0,0,4,8,2,0,0,0,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step28194 : Forces 13 101 9 [1,5,7,0,0,4,0,2,8,0,0,3] [] Required := by
  refine priced 9997 [(511,p 0x659314918a41524e62668c41862083102),(341,p 0x659314918a41524e62268a41842082102),(284,p 0x659294914a41324e61a58841842082102),(57,p 0x32529420e71a2108)] ?_
  decide +kernel

theorem step60423 : Forces 13 101 10 [1,5,7,0,0,4,0,2,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step60424 : Forces 13 101 10 [1,5,7,9,0,4,0,2,0,8,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step60425 : Forces 13 101 10 [1,5,7,0,9,4,0,2,0,8,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step60426 : Forces 13 101 10 [1,5,7,0,0,4,9,2,0,8,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step60427 : Forces 13 101 10 [1,5,7,0,0,4,0,2,9,8,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e62689041862083102),(104,p 0x3262d4316918b41728e62678e41862083102),(48,p 0x3262d4316918b41728e62278e41862083102),(19,p 0x3262d4316918b41720e62278e41852082902),(200,p 0x3262d4316918b41720e62268c41852082902),(200,p 0x3262d4316918b41520e62268c41852082902),(19,p 0x3262d4316916b41520e62268c41852082902),(19,p 0x3262d4316916b41120e61e68a41852082902),(57,p 0x3262d4316916b41120e61e58a41842082102),(38,p 0x19316a18b49120e61e58a41842082102),(19,p 0xc98b51120e61a58a41842082102),(915,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step60428 : Forces 13 101 10 [1,5,7,0,0,4,0,2,0,8,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step28195 : Forces 13 101 9 [1,5,7,0,0,4,0,2,0,8,0,3] [] Required := by
  refine splitGap ?_ step60423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60424⟩, step60425⟩, True.intro⟩, step60426⟩, True.intro⟩, step60427⟩, True.intro⟩, step60428⟩, True.intro⟩
  decide +kernel

theorem step60429 : Forces 13 101 10 [1,5,7,0,0,4,0,2,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step60430 : Forces 13 101 10 [1,5,7,9,0,4,0,2,0,0,8,3] [] Required := by
  refine priced 10002 [(323,p 0x1964c4a0992731118a40c51862883142),(967,p 0x32a94941320e61a3148),(645,p 0x3299294111ce61a2948),(323,p 0x2a992940839c294a)] ?_
  decide +kernel

theorem step60431 : Forces 13 101 10 [1,5,7,0,9,4,0,2,0,0,8,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step60432 : Forces 13 101 10 [1,5,7,0,0,4,9,2,0,0,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step60433 : Forces 13 101 10 [1,5,7,0,0,4,0,2,9,0,8,3] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step113011 : Forces 13 101 11 [1,5,7,0,0,4,0,2,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step113012 : Forces 13 101 11 [1,5,7,10,0,4,0,2,0,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step433982 : Forces 13 101 16 [1,5,7,0,10,4,0,2,0,9,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step433983 : Forces 13 101 16 [1,5,7,15,10,4,0,2,0,9,8,3] [] Required := by
  refine priced 10000 [(833,p 0x3262504c939841ca),(834,p 0x1325282241cc)] ?_
  decide +kernel

theorem step433984 : Forces 13 101 16 [1,5,7,0,10,4,15,2,0,9,8,3] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step433985 : Forces 13 101 16 [1,5,7,0,10,4,0,2,15,9,8,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step408394 : Forces 13 101 15 [1,5,7,0,10,4,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step433982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433983⟩, True.intro⟩, True.intro⟩, step433984⟩, True.intro⟩, step433985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358004 : Forces 13 101 14 [1,5,7,0,10,4,0,2,0,9,8,3] [] Required := by
  refine advance 4 6 ?_ step408394
  decide +kernel

theorem step268543 : Forces 13 101 13 [1,5,7,0,10,4,0,2,0,9,8,3] [] Required := by
  refine advance 0 3 ?_ step358004
  decide +kernel

theorem step180649 : Forces 13 101 12 [1,5,7,0,10,4,0,2,0,9,8,3] [] Required := by
  refine advance 1 3 ?_ step268543
  decide +kernel

theorem step113013 : Forces 13 101 11 [1,5,7,0,10,4,0,2,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step180649
  decide +kernel

theorem step113014 : Forces 13 101 11 [1,5,7,0,0,4,10,2,0,9,8,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step113015 : Forces 13 101 11 [1,5,7,0,0,4,0,2,10,9,8,3] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step60434 : Forces 13 101 10 [1,5,7,0,0,4,0,2,0,9,8,3] [] Required := by
  refine splitGap ?_ step113011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113012⟩, step113013⟩, True.intro⟩, step113014⟩, True.intro⟩, step113015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28196 : Forces 13 101 9 [1,5,7,0,0,4,0,2,0,0,8,3] [] Required := by
  refine splitGap ?_ step60429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60430⟩, step60431⟩, True.intro⟩, step60432⟩, True.intro⟩, step60433⟩, step60434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12897 : Forces 13 101 8 [1,5,7,0,0,4,0,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step28190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28191⟩, step28192⟩, True.intro⟩, step28193⟩, True.intro⟩, step28194⟩, step28195⟩, step28196⟩, True.intro⟩
  decide +kernel

end Pure13L101
