import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42686 : Forces 13 101 9 [1,0,7,0,0,4,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step150789 : Forces 13 101 11 [1,8,7,0,0,4,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step230360 : Forces 13 101 12 [1,8,7,10,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step230361 : Forces 13 101 12 [1,8,7,10,11,4,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step230362 : Forces 13 101 12 [1,8,7,10,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step230363 : Forces 13 101 12 [1,8,7,10,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step230364 : Forces 13 101 12 [1,8,7,10,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150790 : Forces 13 101 11 [1,8,7,10,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230361⟩, True.intro⟩, step230362⟩, True.intro⟩, step230363⟩, step230364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230365 : Forces 13 101 12 [1,8,7,0,10,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step230366 : Forces 13 101 12 [1,8,7,11,10,4,0,6,0,0,3,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0992730839439c8),(476,p 0x1964c4a0990730839439c8),(477,p 0x65325282241cc)] ?_
  decide +kernel

theorem step230367 : Forces 13 101 12 [1,8,7,0,10,4,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step324410 : Forces 13 101 13 [1,8,7,0,10,4,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step324411 : Forces 13 101 13 [1,8,7,12,10,4,0,6,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324412 : Forces 13 101 13 [1,8,7,0,10,4,12,6,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step324413 : Forces 13 101 13 [1,8,7,0,10,4,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step230368 : Forces 13 101 12 [1,8,7,0,10,4,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step324410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324411⟩, True.intro⟩, True.intro⟩, step324412⟩, True.intro⟩, True.intro⟩, step324413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230369 : Forces 13 101 12 [1,8,7,0,10,4,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150791 : Forces 13 101 11 [1,8,7,0,10,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230366⟩, True.intro⟩, True.intro⟩, step230367⟩, True.intro⟩, step230368⟩, step230369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150792 : Forces 13 101 11 [1,8,7,0,0,4,10,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step150793 : Forces 13 101 11 [1,8,7,0,0,4,0,6,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step150794 : Forces 13 101 11 [1,8,7,0,0,4,0,6,0,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step88478 : Forces 13 101 10 [1,8,7,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150790⟩, step150791⟩, True.intro⟩, step150792⟩, True.intro⟩, step150793⟩, step150794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42687 : Forces 13 101 9 [1,8,7,0,0,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88478
  decide +kernel

theorem step88479 : Forces 13 101 10 [1,0,7,8,0,4,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step230370 : Forces 13 101 12 [1,9,7,8,0,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step230371 : Forces 13 101 12 [1,9,7,8,11,4,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step230372 : Forces 13 101 12 [1,9,7,8,0,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step230373 : Forces 13 101 12 [1,9,7,8,0,4,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230374 : Forces 13 101 12 [1,9,7,8,0,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150795 : Forces 13 101 11 [1,9,7,8,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230371⟩, True.intro⟩, step230372⟩, True.intro⟩, step230373⟩, step230374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88480 : Forces 13 101 10 [1,9,7,8,0,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150795
  decide +kernel

theorem step88481 : Forces 13 101 10 [1,0,7,8,9,4,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88482 : Forces 13 101 10 [1,0,7,8,0,4,9,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step88483 : Forces 13 101 10 [1,0,7,8,0,4,0,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step150796 : Forces 13 101 11 [1,0,7,8,0,4,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step150797 : Forces 13 101 11 [1,10,7,8,0,4,0,6,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0xc94941120e61a3148),(1667,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step150798 : Forces 13 101 11 [1,0,7,8,10,4,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step150799 : Forces 13 101 11 [1,0,7,8,0,4,10,6,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step150800 : Forces 13 101 11 [1,0,7,8,0,4,0,6,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88484 : Forces 13 101 10 [1,0,7,8,0,4,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step150796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150797⟩, True.intro⟩, True.intro⟩, step150798⟩, True.intro⟩, step150799⟩, True.intro⟩, step150800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42688 : Forces 13 101 9 [1,0,7,8,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step88479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88480⟩, True.intro⟩, True.intro⟩, step88481⟩, True.intro⟩, step88482⟩, True.intro⟩, step88483⟩, step88484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88485 : Forces 13 101 10 [1,0,7,0,8,4,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step230375 : Forces 13 101 12 [1,9,7,0,8,4,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step230376 : Forces 13 101 12 [1,9,7,11,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step230377 : Forces 13 101 12 [1,9,7,0,8,4,11,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step230378 : Forces 13 101 12 [1,9,7,0,8,4,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step230379 : Forces 13 101 12 [1,9,7,0,8,4,0,6,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150801 : Forces 13 101 11 [1,9,7,0,8,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step230375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230376⟩, True.intro⟩, True.intro⟩, step230377⟩, True.intro⟩, step230378⟩, step230379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88486 : Forces 13 101 10 [1,9,7,0,8,4,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150801
  decide +kernel

theorem step88487 : Forces 13 101 10 [1,0,7,9,8,4,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88488 : Forces 13 101 10 [1,0,7,0,8,4,9,6,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step150802 : Forces 13 101 11 [1,0,7,0,8,4,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step391377 : Forces 13 101 14 [1,10,7,0,8,4,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step391378 : Forces 13 101 14 [1,10,7,13,8,4,0,6,9,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step391379 : Forces 13 101 14 [1,10,7,0,8,4,13,6,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step391380 : Forces 13 101 14 [1,10,7,0,8,4,0,6,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step324414 : Forces 13 101 13 [1,10,7,0,8,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step391377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step391378⟩, True.intro⟩, True.intro⟩, step391379⟩, True.intro⟩, True.intro⟩, step391380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230380 : Forces 13 101 12 [1,10,7,0,8,4,0,6,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step324414
  decide +kernel

theorem step150803 : Forces 13 101 11 [1,10,7,0,8,4,0,6,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230380
  decide +kernel

theorem step150804 : Forces 13 101 11 [1,0,7,10,8,4,0,6,9,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step150805 : Forces 13 101 11 [1,0,7,0,8,4,10,6,9,0,3,2] [] Required := by
  refine priced 10005 [(667,p 0x64c5246290314718a3111c831a3082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step150806 : Forces 13 101 11 [1,0,7,0,8,4,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step88489 : Forces 13 101 10 [1,0,7,0,8,4,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step150802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150803⟩, True.intro⟩, step150804⟩, True.intro⟩, True.intro⟩, step150805⟩, True.intro⟩, True.intro⟩, step150806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88490 : Forces 13 101 10 [1,0,7,0,8,4,0,6,0,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42689 : Forces 13 101 9 [1,0,7,0,8,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step88485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88486⟩, True.intro⟩, step88487⟩, True.intro⟩, True.intro⟩, step88488⟩, True.intro⟩, step88489⟩, step88490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88491 : Forces 13 101 10 [1,0,7,0,0,4,8,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step88492 : Forces 13 101 10 [1,9,7,0,0,4,8,6,0,0,3,2] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step150807 : Forces 13 101 11 [1,0,7,9,0,4,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step150808 : Forces 13 101 11 [1,10,7,9,0,4,8,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step150809 : Forces 13 101 11 [1,0,7,9,10,4,8,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step150810 : Forces 13 101 11 [1,0,7,9,0,4,8,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step150811 : Forces 13 101 11 [1,0,7,9,0,4,8,6,0,10,3,2] [] Required := by
  refine priced 10007 [(455,p 0x64c4a0624e312622414820a31a3082),(2727,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step88493 : Forces 13 101 10 [1,0,7,9,0,4,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step150807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150808⟩, True.intro⟩, True.intro⟩, step150809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150810⟩, step150811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88494 : Forces 13 101 10 [1,0,7,0,9,4,8,6,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step88495 : Forces 13 101 10 [1,0,7,0,0,4,8,6,9,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0x19314918a40c51c628c4d320831a3082),(1250,p 0x629434910830e1882),(416,p 0x10840a1082)] ?_
  decide +kernel

theorem step88496 : Forces 13 101 10 [1,0,7,0,0,4,8,6,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42690 : Forces 13 101 9 [1,0,7,0,0,4,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step88491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88492⟩, True.intro⟩, step88493⟩, step88494⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88495⟩, step88496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88497 : Forces 13 101 10 [1,0,7,0,0,4,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step230381 : Forces 13 101 12 [1,9,7,0,0,4,0,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step324415 : Forces 13 101 13 [1,9,7,11,0,4,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324416 : Forces 13 101 13 [1,9,7,11,12,4,0,6,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step324417 : Forces 13 101 13 [1,9,7,11,0,4,12,6,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step324418 : Forces 13 101 13 [1,9,7,11,0,4,0,6,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230382 : Forces 13 101 12 [1,9,7,11,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step324415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324416⟩, True.intro⟩, step324417⟩, True.intro⟩, True.intro⟩, step324418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324419 : Forces 13 101 13 [1,9,7,0,11,4,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step324420 : Forces 13 101 13 [1,9,7,12,11,4,0,6,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324421 : Forces 13 101 13 [1,9,7,0,11,4,12,6,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324422 : Forces 13 101 13 [1,9,7,0,11,4,0,6,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step230383 : Forces 13 101 12 [1,9,7,0,11,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step324419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324420⟩, True.intro⟩, True.intro⟩, step324421⟩, True.intro⟩, True.intro⟩, step324422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230384 : Forces 13 101 12 [1,9,7,0,0,4,11,6,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step230385 : Forces 13 101 12 [1,9,7,0,0,4,0,6,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step150812 : Forces 13 101 11 [1,9,7,0,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step230381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230382⟩, step230383⟩, True.intro⟩, step230384⟩, True.intro⟩, True.intro⟩, step230385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88498 : Forces 13 101 10 [1,9,7,0,0,4,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150812
  decide +kernel

theorem step150813 : Forces 13 101 11 [1,0,7,9,0,4,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step324423 : Forces 13 101 13 [1,10,7,9,0,4,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step324424 : Forces 13 101 13 [1,10,7,9,12,4,0,6,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step324425 : Forces 13 101 13 [1,10,7,9,0,4,12,6,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step324426 : Forces 13 101 13 [1,10,7,9,0,4,0,6,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230386 : Forces 13 101 12 [1,10,7,9,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step324423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324424⟩, True.intro⟩, step324425⟩, True.intro⟩, True.intro⟩, step324426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150814 : Forces 13 101 11 [1,10,7,9,0,4,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230386
  decide +kernel

theorem step150815 : Forces 13 101 11 [1,0,7,9,10,4,0,6,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step150816 : Forces 13 101 11 [1,0,7,9,0,4,10,6,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step150817 : Forces 13 101 11 [1,0,7,9,0,4,0,6,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step88499 : Forces 13 101 10 [1,0,7,9,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step150813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150814⟩, True.intro⟩, True.intro⟩, step150815⟩, True.intro⟩, step150816⟩, True.intro⟩, True.intro⟩, step150817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150818 : Forces 13 101 11 [1,0,7,0,9,4,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step324427 : Forces 13 101 13 [1,10,7,0,9,4,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step324428 : Forces 13 101 13 [1,10,7,12,9,4,0,6,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step324429 : Forces 13 101 13 [1,10,7,0,9,4,12,6,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step324430 : Forces 13 101 13 [1,10,7,0,9,4,0,6,8,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step230387 : Forces 13 101 12 [1,10,7,0,9,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step324427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324428⟩, True.intro⟩, True.intro⟩, step324429⟩, True.intro⟩, True.intro⟩, step324430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150819 : Forces 13 101 11 [1,10,7,0,9,4,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step230387
  decide +kernel

theorem step150820 : Forces 13 101 11 [1,0,7,10,9,4,0,6,8,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step150821 : Forces 13 101 11 [1,0,7,0,9,4,10,6,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step150822 : Forces 13 101 11 [1,0,7,0,9,4,0,6,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step88500 : Forces 13 101 10 [1,0,7,0,9,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step150818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150819⟩, True.intro⟩, step150820⟩, True.intro⟩, True.intro⟩, step150821⟩, True.intro⟩, True.intro⟩, step150822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150823 : Forces 13 101 11 [1,0,7,0,0,4,9,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step150824 : Forces 13 101 11 [1,10,7,0,0,4,9,6,8,0,3,2] [] Required := by
  refine priced 4 [(1,p 0xc5286922106),(1,p 0xa5286922106)] ?_
  decide +kernel

theorem step230388 : Forces 13 101 12 [1,0,7,10,0,4,9,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step230389 : Forces 13 101 12 [1,11,7,10,0,4,9,6,8,0,3,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step230390 : Forces 13 101 12 [1,0,7,10,11,4,9,6,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step230391 : Forces 13 101 12 [1,0,7,10,0,4,9,6,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step150825 : Forces 13 101 11 [1,0,7,10,0,4,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step230388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230389⟩, True.intro⟩, True.intro⟩, step230390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150826 : Forces 13 101 11 [1,0,7,0,10,4,9,6,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step150827 : Forces 13 101 11 [1,0,7,0,0,4,9,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step88501 : Forces 13 101 10 [1,0,7,0,0,4,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step150823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150824⟩, True.intro⟩, step150825⟩, step150826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88502 : Forces 13 101 10 [1,0,7,0,0,4,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42691 : Forces 13 101 9 [1,0,7,0,0,4,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step88497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88498⟩, True.intro⟩, step88499⟩, step88500⟩, True.intro⟩, step88501⟩, True.intro⟩, True.intro⟩, step88502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88503 : Forces 13 101 10 [1,0,7,0,0,4,0,6,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step324431 : Forces 13 101 13 [1,9,7,0,0,4,0,6,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step426634 : Forces 13 101 15 [1,9,7,12,0,4,0,6,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step426635 : Forces 13 101 15 [1,9,7,12,14,4,0,6,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step426636 : Forces 13 101 15 [1,9,7,12,0,4,14,6,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x94a4314a),(1,p 0x4a52)] ?_
  decide +kernel

theorem step426637 : Forces 13 101 15 [1,9,7,12,0,4,0,6,14,8,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step391381 : Forces 13 101 14 [1,9,7,12,0,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step426634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426635⟩, True.intro⟩, step426636⟩, True.intro⟩, step426637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324432 : Forces 13 101 13 [1,9,7,12,0,4,0,6,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step391381
  decide +kernel

theorem step324433 : Forces 13 101 13 [1,9,7,0,12,4,0,6,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step324434 : Forces 13 101 13 [1,9,7,0,0,4,12,6,0,8,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step324435 : Forces 13 101 13 [1,9,7,0,0,4,0,6,12,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step230392 : Forces 13 101 12 [1,9,7,0,0,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step324431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324432⟩, step324433⟩, True.intro⟩, step324434⟩, True.intro⟩, step324435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150828 : Forces 13 101 11 [1,9,7,0,0,4,0,6,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step230392
  decide +kernel

theorem step88504 : Forces 13 101 10 [1,9,7,0,0,4,0,6,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step150828
  decide +kernel

theorem step150829 : Forces 13 101 11 [1,0,7,9,0,4,0,6,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step150830 : Forces 13 101 11 [1,10,7,9,0,4,0,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step150831 : Forces 13 101 11 [1,0,7,9,10,4,0,6,0,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step150832 : Forces 13 101 11 [1,0,7,9,0,4,10,6,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step150833 : Forces 13 101 11 [1,0,7,9,0,4,0,6,10,8,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step88505 : Forces 13 101 10 [1,0,7,9,0,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step150829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150830⟩, True.intro⟩, True.intro⟩, step150831⟩, True.intro⟩, step150832⟩, True.intro⟩, step150833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88506 : Forces 13 101 10 [1,0,7,0,9,4,0,6,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step88507 : Forces 13 101 10 [1,0,7,0,0,4,9,6,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step88508 : Forces 13 101 10 [1,0,7,0,0,4,0,6,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42692 : Forces 13 101 9 [1,0,7,0,0,4,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step88503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88504⟩, True.intro⟩, step88505⟩, step88506⟩, True.intro⟩, step88507⟩, True.intro⟩, step88508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19222 : Forces 13 101 8 [1,0,7,0,0,4,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42687⟩, True.intro⟩, step42688⟩, step42689⟩, True.intro⟩, step42690⟩, True.intro⟩, step42691⟩, step42692⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
