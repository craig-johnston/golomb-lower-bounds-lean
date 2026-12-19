import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39856 : Forces 13 101 9 [1,0,0,0,7,5,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step143880 : Forces 13 101 11 [1,8,0,0,7,5,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step221932 : Forces 13 101 12 [1,8,10,0,7,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221933 : Forces 13 101 12 [1,8,10,11,7,5,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step221934 : Forces 13 101 12 [1,8,10,0,7,5,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step385380 : Forces 13 101 14 [1,8,10,0,7,5,0,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385381 : Forces 13 101 14 [1,8,10,13,7,5,0,3,11,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step385382 : Forces 13 101 14 [1,8,10,0,7,5,13,3,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step385383 : Forces 13 101 14 [1,8,10,0,7,5,0,3,11,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step315102 : Forces 13 101 13 [1,8,10,0,7,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385381⟩, True.intro⟩, True.intro⟩, step385382⟩, True.intro⟩, True.intro⟩, step385383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221935 : Forces 13 101 12 [1,8,10,0,7,5,0,3,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step315102
  decide +kernel

theorem step385384 : Forces 13 101 14 [1,8,10,0,7,5,0,3,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step422789 : Forces 13 101 15 [1,8,10,13,7,5,0,3,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step422790 : Forces 13 101 15 [1,8,10,13,7,5,14,3,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step422791 : Forces 13 101 15 [1,8,10,13,7,5,0,3,14,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step385385 : Forces 13 101 14 [1,8,10,13,7,5,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step422789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422790⟩, True.intro⟩, step422791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385386 : Forces 13 101 14 [1,8,10,0,7,5,13,3,0,11,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step422792 : Forces 13 101 15 [1,8,10,0,7,5,0,3,13,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step422793 : Forces 13 101 15 [1,8,10,14,7,5,0,3,13,11,4,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step422794 : Forces 13 101 15 [1,8,10,0,7,5,14,3,13,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step385387 : Forces 13 101 14 [1,8,10,0,7,5,0,3,13,11,4,2] [] Required := by
  refine splitGap ?_ step422792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422793⟩, True.intro⟩, True.intro⟩, step422794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315103 : Forces 13 101 13 [1,8,10,0,7,5,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step385384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385385⟩, True.intro⟩, True.intro⟩, step385386⟩, True.intro⟩, step385387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221936 : Forces 13 101 12 [1,8,10,0,7,5,0,3,0,11,4,2] [] Required := by
  refine advance 4 6 ?_ step315103
  decide +kernel

theorem step143881 : Forces 13 101 11 [1,8,10,0,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221933⟩, True.intro⟩, True.intro⟩, step221934⟩, True.intro⟩, step221935⟩, step221936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221937 : Forces 13 101 12 [1,8,0,10,7,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221938 : Forces 13 101 12 [1,8,11,10,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0a92730939441c8),(454,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step221939 : Forces 13 101 12 [1,8,0,10,7,5,11,3,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x32c98940949c4a4c34518828c2),(278,p 0xca64a5024318818c2),(556,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step385388 : Forces 13 101 14 [1,8,0,10,7,5,0,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385389 : Forces 13 101 14 [1,8,13,10,7,5,0,3,11,0,4,2] [] Required := by
  refine collision 0 3 3 6 22 ?_
  decide +kernel

theorem step385390 : Forces 13 101 14 [1,8,0,10,7,5,13,3,11,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step385391 : Forces 13 101 14 [1,8,0,10,7,5,0,3,11,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step315104 : Forces 13 101 13 [1,8,0,10,7,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385390⟩, True.intro⟩, True.intro⟩, step385391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221940 : Forces 13 101 12 [1,8,0,10,7,5,0,3,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step315104
  decide +kernel

theorem step221941 : Forces 13 101 12 [1,8,0,10,7,5,0,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step143882 : Forces 13 101 11 [1,8,0,10,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221939⟩, True.intro⟩, step221940⟩, step221941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143883 : Forces 13 101 11 [1,8,0,0,7,5,10,3,0,0,4,2] [] Required := by
  refine priced 9997 [(370,p 0x1964c4a0624e312612929344618830c2),(371,p 0x653252812938d24318818c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step221942 : Forces 13 101 12 [1,8,0,0,7,5,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step422795 : Forces 13 101 15 [1,8,11,0,7,5,0,3,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step440493 : Forces 13 101 16 [1,8,11,14,7,5,0,3,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step440494 : Forces 13 101 16 [1,8,11,14,7,5,15,3,10,0,4,2] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step440495 : Forces 13 101 16 [1,8,11,14,7,5,0,3,10,15,4,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step422796 : Forces 13 101 15 [1,8,11,14,7,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step440493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440494⟩, True.intro⟩, True.intro⟩, step440495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422797 : Forces 13 101 15 [1,8,11,0,7,5,14,3,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step422798 : Forces 13 101 15 [1,8,11,0,7,5,0,3,10,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step385392 : Forces 13 101 14 [1,8,11,0,7,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step422795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422796⟩, True.intro⟩, True.intro⟩, step422797⟩, True.intro⟩, True.intro⟩, step422798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315105 : Forces 13 101 13 [1,8,11,0,7,5,0,3,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step385392
  decide +kernel

theorem step221943 : Forces 13 101 12 [1,8,11,0,7,5,0,3,10,0,4,2] [] Required := by
  refine advance 4 6 ?_ step315105
  decide +kernel

theorem step221944 : Forces 13 101 12 [1,8,0,11,7,5,0,3,10,0,4,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834618830c2),(2,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step221945 : Forces 13 101 12 [1,8,0,0,7,5,11,3,10,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x326292314814a39134518828c2),(715,p 0xc94a48b1c318818c2),(714,p 0x18c6)] ?_
  decide +kernel

theorem step221946 : Forces 13 101 12 [1,8,0,0,7,5,0,3,10,11,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e610728d2c318818c2),(1428,p 0x1618c6),(1429,p 0x18c6)] ?_
  decide +kernel

theorem step143884 : Forces 13 101 11 [1,8,0,0,7,5,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221943⟩, step221944⟩, True.intro⟩, True.intro⟩, step221945⟩, True.intro⟩, True.intro⟩, step221946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221947 : Forces 13 101 12 [1,8,0,0,7,5,0,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step385393 : Forces 13 101 14 [1,8,11,0,7,5,0,3,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step385394 : Forces 13 101 14 [1,8,11,13,7,5,0,3,0,10,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step385395 : Forces 13 101 14 [1,8,11,0,7,5,13,3,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step385396 : Forces 13 101 14 [1,8,11,0,7,5,0,3,13,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step315106 : Forces 13 101 13 [1,8,11,0,7,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step385393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385394⟩, True.intro⟩, True.intro⟩, step385395⟩, True.intro⟩, step385396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221948 : Forces 13 101 12 [1,8,11,0,7,5,0,3,0,10,4,2] [] Required := by
  refine advance 4 6 ?_ step315106
  decide +kernel

theorem step385397 : Forces 13 101 14 [1,8,0,11,7,5,0,3,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step440496 : Forces 13 101 16 [1,8,13,11,7,5,0,3,0,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440497 : Forces 13 101 16 [1,8,13,11,7,5,15,3,0,10,4,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step440498 : Forces 13 101 16 [1,8,13,11,7,5,0,3,15,10,4,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step422799 : Forces 13 101 15 [1,8,13,11,7,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step440496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440497⟩, True.intro⟩, step440498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385398 : Forces 13 101 14 [1,8,13,11,7,5,0,3,0,10,4,2] [] Required := by
  refine advance 9 11 ?_ step422799
  decide +kernel

theorem step385399 : Forces 13 101 14 [1,8,0,11,7,5,13,3,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step385400 : Forces 13 101 14 [1,8,0,11,7,5,0,3,13,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step315107 : Forces 13 101 13 [1,8,0,11,7,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step385397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385399⟩, True.intro⟩, step385400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221949 : Forces 13 101 12 [1,8,0,11,7,5,0,3,0,10,4,2] [] Required := by
  refine advance 4 6 ?_ step315107
  decide +kernel

theorem step221950 : Forces 13 101 12 [1,8,0,0,7,5,11,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step221951 : Forces 13 101 12 [1,8,0,0,7,5,0,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143885 : Forces 13 101 11 [1,8,0,0,7,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221948⟩, step221949⟩, True.intro⟩, True.intro⟩, step221950⟩, True.intro⟩, step221951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83047 : Forces 13 101 10 [1,8,0,0,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143881⟩, step143882⟩, True.intro⟩, True.intro⟩, step143883⟩, True.intro⟩, step143884⟩, step143885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39857 : Forces 13 101 9 [1,8,0,0,7,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step83047
  decide +kernel

theorem step83048 : Forces 13 101 10 [1,0,8,0,7,5,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step221952 : Forces 13 101 12 [1,9,8,0,7,5,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221953 : Forces 13 101 12 [1,9,8,11,7,5,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step221954 : Forces 13 101 12 [1,9,8,0,7,5,11,3,0,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xca64a5025271a2106),(2,p 0x194c94a02908),(1,p 0x4c94a02108)] ?_
  decide +kernel

theorem step385401 : Forces 13 101 14 [1,9,8,0,7,5,0,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step385402 : Forces 13 101 14 [1,9,8,13,7,5,0,3,11,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step385403 : Forces 13 101 14 [1,9,8,0,7,5,13,3,11,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step385404 : Forces 13 101 14 [1,9,8,0,7,5,0,3,11,13,4,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step315108 : Forces 13 101 13 [1,9,8,0,7,5,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385402⟩, True.intro⟩, True.intro⟩, step385403⟩, True.intro⟩, True.intro⟩, step385404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221955 : Forces 13 101 12 [1,9,8,0,7,5,0,3,11,0,4,2] [] Required := by
  refine advance 4 6 ?_ step315108
  decide +kernel

theorem step221956 : Forces 13 101 12 [1,9,8,0,7,5,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143886 : Forces 13 101 11 [1,9,8,0,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221953⟩, True.intro⟩, True.intro⟩, step221954⟩, True.intro⟩, step221955⟩, step221956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83049 : Forces 13 101 10 [1,9,8,0,7,5,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143886
  decide +kernel

theorem step83050 : Forces 13 101 10 [1,0,8,9,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step83051 : Forces 13 101 10 [1,0,8,0,7,5,9,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step83052 : Forces 13 101 10 [1,0,8,0,7,5,0,3,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step143887 : Forces 13 101 11 [1,0,8,0,7,5,0,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step422800 : Forces 13 101 15 [1,10,8,0,7,5,0,3,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447848 : Forces 13 101 17 [1,10,8,14,7,5,0,3,0,9,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447849 : Forces 13 101 17 [1,10,8,14,7,5,16,3,0,9,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step447850 : Forces 13 101 17 [1,10,8,14,7,5,0,3,16,9,4,2] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step440499 : Forces 13 101 16 [1,10,8,14,7,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step447848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447849⟩, True.intro⟩, step447850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422801 : Forces 13 101 15 [1,10,8,14,7,5,0,3,0,9,4,2] [] Required := by
  refine advance 9 12 ?_ step440499
  decide +kernel

theorem step422802 : Forces 13 101 15 [1,10,8,0,7,5,14,3,0,9,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step422803 : Forces 13 101 15 [1,10,8,0,7,5,0,3,14,9,4,2] [] Required := by
  refine priced 10003 [(1071,p 0x990730839468c41842082102),(358,p 0x2641cc20e51a2106)] ?_
  decide +kernel

theorem step385405 : Forces 13 101 14 [1,10,8,0,7,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step422800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422801⟩, True.intro⟩, True.intro⟩, step422802⟩, True.intro⟩, step422803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315109 : Forces 13 101 13 [1,10,8,0,7,5,0,3,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step385405
  decide +kernel

theorem step221957 : Forces 13 101 12 [1,10,8,0,7,5,0,3,0,9,4,2] [] Required := by
  refine advance 4 6 ?_ step315109
  decide +kernel

theorem step143888 : Forces 13 101 11 [1,10,8,0,7,5,0,3,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step221957
  decide +kernel

theorem step143889 : Forces 13 101 11 [1,0,8,10,7,5,0,3,0,9,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143890 : Forces 13 101 11 [1,0,8,0,7,5,10,3,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step143891 : Forces 13 101 11 [1,0,8,0,7,5,0,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step83053 : Forces 13 101 10 [1,0,8,0,7,5,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143888⟩, True.intro⟩, step143889⟩, True.intro⟩, True.intro⟩, step143890⟩, True.intro⟩, step143891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39858 : Forces 13 101 9 [1,0,8,0,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step83048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83049⟩, True.intro⟩, step83050⟩, True.intro⟩, True.intro⟩, step83051⟩, True.intro⟩, step83052⟩, step83053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39859 : Forces 13 101 9 [1,0,0,8,7,5,0,3,0,0,4,2] [] Required := by
  refine priced 42 [(1,p 0x32c98941524e610728839069a3082),(2,p 0x32c98941524e61072883906962882),(1,p 0x32c98941320e61072883906962882)] ?_
  decide +kernel

theorem step39860 : Forces 13 101 9 [1,0,0,0,7,5,8,3,0,0,4,2] [] Required := by
  refine priced 10002 [(139,p 0x32c98940c49c624c3125269a24082),(87,p 0x32c98940c49c624c31252689a3082),(139,p 0x32c98940b49c4a4c25252689a3082),(102,p 0xca64a5025271a38e1882),(1263,p 0x65325281638e1882),(102,p 0x65325281638a1082),(66,p 0x264a5010840a1082)] ?_
  decide +kernel

theorem step39861 : Forces 13 101 9 [1,0,0,0,7,5,0,3,8,0,4,2] [] Required := by
  refine priced 9999 [(622,p 0x32629231482649cc24e51e6962882),(400,p 0x32629231482649cc24e51a5922082),(89,p 0x64c524629020e71a48e1882),(622,p 0x38a1082)] ?_
  decide +kernel

theorem step39862 : Forces 13 101 9 [1,0,0,0,7,5,0,3,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step17976 : Forces 13 101 8 [1,0,0,0,7,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39857⟩, step39858⟩, step39859⟩, True.intro⟩, True.intro⟩, step39860⟩, True.intro⟩, step39861⟩, step39862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17977 : Forces 13 101 8 [1,0,0,0,0,5,7,3,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x659312818938c4989a289a3082),(757,p 0x194c94a069248e1882),(152,p 0x194c94a069238a1082),(454,p 0x5494a459238a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

theorem step17978 : Forces 13 101 8 [1,0,0,0,0,5,0,3,7,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0x64c52462904c939889a6922082),(555,p 0x64c52462904c939889a5922082),(1111,p 0x739c59238a1082),(556,p 0x59238a1082)] ?_
  decide +kernel

theorem step39863 : Forces 13 101 9 [1,0,0,0,0,5,0,3,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step143892 : Forces 13 101 11 [1,8,0,0,0,5,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step315110 : Forces 13 101 13 [1,8,10,0,0,5,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step422804 : Forces 13 101 15 [1,8,10,12,0,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422805 : Forces 13 101 15 [1,8,10,12,14,5,0,3,0,7,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step422806 : Forces 13 101 15 [1,8,10,12,0,5,14,3,0,7,4,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step422807 : Forces 13 101 15 [1,8,10,12,0,5,0,3,14,7,4,2] [] Required := by
  refine collision 1 4 7 12 30 ?_
  decide +kernel

theorem step385406 : Forces 13 101 14 [1,8,10,12,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422805⟩, True.intro⟩, step422806⟩, True.intro⟩, step422807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315111 : Forces 13 101 13 [1,8,10,12,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385406
  decide +kernel

theorem step422808 : Forces 13 101 15 [1,8,10,0,12,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step440500 : Forces 13 101 16 [1,8,10,14,12,5,0,3,0,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440501 : Forces 13 101 16 [1,8,10,14,12,5,15,3,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step440502 : Forces 13 101 16 [1,8,10,14,12,5,0,3,15,7,4,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step422809 : Forces 13 101 15 [1,8,10,14,12,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step440500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440501⟩, True.intro⟩, step440502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422810 : Forces 13 101 15 [1,8,10,0,12,5,14,3,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step422811 : Forces 13 101 15 [1,8,10,0,12,5,0,3,14,7,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step385407 : Forces 13 101 14 [1,8,10,0,12,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422809⟩, True.intro⟩, True.intro⟩, step422810⟩, True.intro⟩, step422811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315112 : Forces 13 101 13 [1,8,10,0,12,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385407
  decide +kernel

theorem step315113 : Forces 13 101 13 [1,8,10,0,0,5,12,3,0,7,4,2] [] Required := by
  refine priced 5 [(1,p 0x5494a06962106),(1,p 0x1325281a2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step315114 : Forces 13 101 13 [1,8,10,0,0,5,0,3,12,7,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step221958 : Forces 13 101 12 [1,8,10,0,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step315110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315111⟩, step315112⟩, True.intro⟩, step315113⟩, True.intro⟩, step315114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143893 : Forces 13 101 11 [1,8,10,0,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221958
  decide +kernel

theorem step315115 : Forces 13 101 13 [1,8,0,10,0,5,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422812 : Forces 13 101 15 [1,8,12,10,0,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step440503 : Forces 13 101 16 [1,8,12,10,14,5,0,3,0,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440504 : Forces 13 101 16 [1,8,12,10,14,5,15,3,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step440505 : Forces 13 101 16 [1,8,12,10,14,5,0,3,15,7,4,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step422813 : Forces 13 101 15 [1,8,12,10,14,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step440503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440504⟩, True.intro⟩, step440505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422814 : Forces 13 101 15 [1,8,12,10,0,5,14,3,0,7,4,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step422815 : Forces 13 101 15 [1,8,12,10,0,5,0,3,14,7,4,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step385408 : Forces 13 101 14 [1,8,12,10,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422813⟩, True.intro⟩, step422814⟩, True.intro⟩, step422815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315116 : Forces 13 101 13 [1,8,12,10,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385408
  decide +kernel

theorem step422816 : Forces 13 101 15 [1,8,0,10,12,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422817 : Forces 13 101 15 [1,8,14,10,12,5,0,3,0,7,4,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step422818 : Forces 13 101 15 [1,8,0,10,12,5,14,3,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step422819 : Forces 13 101 15 [1,8,0,10,12,5,0,3,14,7,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step385409 : Forces 13 101 14 [1,8,0,10,12,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422818⟩, True.intro⟩, step422819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315117 : Forces 13 101 13 [1,8,0,10,12,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385409
  decide +kernel

theorem step422820 : Forces 13 101 15 [1,8,0,10,0,5,12,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step447851 : Forces 13 101 17 [1,8,14,10,0,5,12,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step447852 : Forces 13 101 17 [1,8,14,10,16,5,12,3,0,7,4,2] [] Required := by
  refine collision 0 4 4 7 33 ?_
  decide +kernel

theorem step447853 : Forces 13 101 17 [1,8,14,10,0,5,12,3,16,7,4,2] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step440506 : Forces 13 101 16 [1,8,14,10,0,5,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422821 : Forces 13 101 15 [1,8,14,10,0,5,12,3,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step440506
  decide +kernel

theorem step447854 : Forces 13 101 17 [1,8,0,10,14,5,12,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447855 : Forces 13 101 17 [1,8,16,10,14,5,12,3,0,7,4,2] [] Required := by
  refine collision 1 4 4 8 34 ?_
  decide +kernel

theorem step447856 : Forces 13 101 17 [1,8,0,10,14,5,12,3,16,7,4,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440507 : Forces 13 101 16 [1,8,0,10,14,5,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422822 : Forces 13 101 15 [1,8,0,10,14,5,12,3,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step440507
  decide +kernel

theorem step422823 : Forces 13 101 15 [1,8,0,10,0,5,12,3,14,7,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step385410 : Forces 13 101 14 [1,8,0,10,0,5,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422821⟩, True.intro⟩, step422822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315118 : Forces 13 101 13 [1,8,0,10,0,5,12,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385410
  decide +kernel

theorem step315119 : Forces 13 101 13 [1,8,0,10,0,5,0,3,12,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221959 : Forces 13 101 12 [1,8,0,10,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step315115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315116⟩, True.intro⟩, step315117⟩, True.intro⟩, step315118⟩, True.intro⟩, step315119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143894 : Forces 13 101 11 [1,8,0,10,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221959
  decide +kernel

theorem step315120 : Forces 13 101 13 [1,8,0,0,10,5,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step422824 : Forces 13 101 15 [1,8,12,0,10,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447857 : Forces 13 101 17 [1,8,12,14,10,5,0,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447858 : Forces 13 101 17 [1,8,12,14,10,5,16,3,0,7,4,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step447859 : Forces 13 101 17 [1,8,12,14,10,5,0,3,16,7,4,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440508 : Forces 13 101 16 [1,8,12,14,10,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447858⟩, True.intro⟩, step447859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422825 : Forces 13 101 15 [1,8,12,14,10,5,0,3,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step440508
  decide +kernel

theorem step422826 : Forces 13 101 15 [1,8,12,0,10,5,14,3,0,7,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step422827 : Forces 13 101 15 [1,8,12,0,10,5,0,3,14,7,4,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step385411 : Forces 13 101 14 [1,8,12,0,10,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422825⟩, True.intro⟩, True.intro⟩, step422826⟩, True.intro⟩, step422827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315121 : Forces 13 101 13 [1,8,12,0,10,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385411
  decide +kernel

theorem step422828 : Forces 13 101 15 [1,8,0,12,10,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422829 : Forces 13 101 15 [1,8,14,12,10,5,0,3,0,7,4,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step422830 : Forces 13 101 15 [1,8,0,12,10,5,14,3,0,7,4,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step422831 : Forces 13 101 15 [1,8,0,12,10,5,0,3,14,7,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step385412 : Forces 13 101 14 [1,8,0,12,10,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422830⟩, True.intro⟩, step422831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315122 : Forces 13 101 13 [1,8,0,12,10,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385412
  decide +kernel

theorem step315123 : Forces 13 101 13 [1,8,0,0,10,5,12,3,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step315124 : Forces 13 101 13 [1,8,0,0,10,5,0,3,12,7,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step221960 : Forces 13 101 12 [1,8,0,0,10,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step315120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315121⟩, step315122⟩, True.intro⟩, True.intro⟩, step315123⟩, True.intro⟩, step315124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143895 : Forces 13 101 11 [1,8,0,0,10,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221960
  decide +kernel

theorem step143896 : Forces 13 101 11 [1,8,0,0,0,5,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143897 : Forces 13 101 11 [1,8,0,0,0,5,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step83054 : Forces 13 101 10 [1,8,0,0,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143893⟩, step143894⟩, step143895⟩, True.intro⟩, step143896⟩, True.intro⟩, step143897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39864 : Forces 13 101 9 [1,8,0,0,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step83054
  decide +kernel

theorem step83055 : Forces 13 101 10 [1,0,8,0,0,5,0,3,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step315125 : Forces 13 101 13 [1,9,8,0,0,5,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step422832 : Forces 13 101 15 [1,9,8,12,0,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step440509 : Forces 13 101 16 [1,9,8,12,14,5,0,3,0,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440510 : Forces 13 101 16 [1,9,8,12,14,5,15,3,0,7,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step440511 : Forces 13 101 16 [1,9,8,12,14,5,0,3,15,7,4,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step422833 : Forces 13 101 15 [1,9,8,12,14,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step440509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440510⟩, True.intro⟩, step440511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422834 : Forces 13 101 15 [1,9,8,12,0,5,14,3,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step422835 : Forces 13 101 15 [1,9,8,12,0,5,0,3,14,7,4,2] [] Required := by
  refine collision 0 4 7 12 30 ?_
  decide +kernel

theorem step385413 : Forces 13 101 14 [1,9,8,12,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422833⟩, True.intro⟩, step422834⟩, True.intro⟩, step422835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315126 : Forces 13 101 13 [1,9,8,12,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385413
  decide +kernel

theorem step315127 : Forces 13 101 13 [1,9,8,0,12,5,0,3,0,7,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step315128 : Forces 13 101 13 [1,9,8,0,0,5,12,3,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step315129 : Forces 13 101 13 [1,9,8,0,0,5,0,3,12,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step221961 : Forces 13 101 12 [1,9,8,0,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step315125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315126⟩, step315127⟩, True.intro⟩, step315128⟩, True.intro⟩, step315129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143898 : Forces 13 101 11 [1,9,8,0,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221961
  decide +kernel

theorem step83056 : Forces 13 101 10 [1,9,8,0,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step143898
  decide +kernel

theorem step143899 : Forces 13 101 11 [1,0,8,9,0,5,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143900 : Forces 13 101 11 [1,10,8,9,0,5,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143901 : Forces 13 101 11 [1,0,8,9,10,5,0,3,0,7,4,2] [] Required := by
  refine priced 16 [(2,p 0x192d282241cc20e5122082),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step143902 : Forces 13 101 11 [1,0,8,9,0,5,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143903 : Forces 13 101 11 [1,0,8,9,0,5,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step83057 : Forces 13 101 10 [1,0,8,9,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143900⟩, True.intro⟩, True.intro⟩, step143901⟩, True.intro⟩, step143902⟩, True.intro⟩, step143903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143904 : Forces 13 101 11 [1,0,8,0,9,5,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143905 : Forces 13 101 11 [1,10,8,0,9,5,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143906 : Forces 13 101 11 [1,0,8,10,9,5,0,3,0,7,4,2] [] Required := by
  refine priced 16 [(2,p 0x192d282241cc20e5122082),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step143907 : Forces 13 101 11 [1,0,8,0,9,5,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143908 : Forces 13 101 11 [1,0,8,0,9,5,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step83058 : Forces 13 101 10 [1,0,8,0,9,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143905⟩, True.intro⟩, step143906⟩, True.intro⟩, True.intro⟩, step143907⟩, True.intro⟩, step143908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83059 : Forces 13 101 10 [1,0,8,0,0,5,9,3,0,7,4,2] [] Required := by
  refine priced 10000 [(172,p 0xc98940c49c524c45120831a3082),(345,p 0xc98940c49c524c4511c83162882),(1380,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step83060 : Forces 13 101 10 [1,0,8,0,0,5,0,3,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39865 : Forces 13 101 9 [1,0,8,0,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step83055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83056⟩, True.intro⟩, step83057⟩, step83058⟩, True.intro⟩, step83059⟩, True.intro⟩, step83060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83061 : Forces 13 101 10 [1,0,0,8,0,5,0,3,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step315130 : Forces 13 101 13 [1,9,0,8,0,5,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422836 : Forces 13 101 15 [1,9,12,8,0,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422837 : Forces 13 101 15 [1,9,12,8,14,5,0,3,0,7,4,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step422838 : Forces 13 101 15 [1,9,12,8,0,5,14,3,0,7,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step422839 : Forces 13 101 15 [1,9,12,8,0,5,0,3,14,7,4,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step385414 : Forces 13 101 14 [1,9,12,8,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422837⟩, True.intro⟩, step422838⟩, True.intro⟩, step422839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315131 : Forces 13 101 13 [1,9,12,8,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385414
  decide +kernel

theorem step422840 : Forces 13 101 15 [1,9,0,8,12,5,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step440512 : Forces 13 101 16 [1,9,14,8,12,5,0,3,0,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440513 : Forces 13 101 16 [1,9,14,8,12,5,15,3,0,7,4,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step440514 : Forces 13 101 16 [1,9,14,8,12,5,0,3,15,7,4,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step422841 : Forces 13 101 15 [1,9,14,8,12,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step440512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440513⟩, True.intro⟩, step440514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422842 : Forces 13 101 15 [1,9,0,8,12,5,14,3,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step422843 : Forces 13 101 15 [1,9,0,8,12,5,0,3,14,7,4,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step385415 : Forces 13 101 14 [1,9,0,8,12,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422842⟩, True.intro⟩, step422843⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315132 : Forces 13 101 13 [1,9,0,8,12,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385415
  decide +kernel

theorem step422844 : Forces 13 101 15 [1,9,0,8,0,5,12,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step447860 : Forces 13 101 17 [1,9,14,8,0,5,12,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step447861 : Forces 13 101 17 [1,9,14,8,16,5,12,3,0,7,4,2] [] Required := by
  refine collision 0 3 3 5 24 ?_
  decide +kernel

theorem step447862 : Forces 13 101 17 [1,9,14,8,0,5,12,3,16,7,4,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step440515 : Forces 13 101 16 [1,9,14,8,0,5,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422845 : Forces 13 101 15 [1,9,14,8,0,5,12,3,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step440515
  decide +kernel

theorem step447863 : Forces 13 101 17 [1,9,0,8,14,5,12,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447864 : Forces 13 101 17 [1,9,16,8,14,5,12,3,0,7,4,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step447865 : Forces 13 101 17 [1,9,0,8,14,5,12,3,16,7,4,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step440516 : Forces 13 101 16 [1,9,0,8,14,5,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422846 : Forces 13 101 15 [1,9,0,8,14,5,12,3,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step440516
  decide +kernel

theorem step422847 : Forces 13 101 15 [1,9,0,8,0,5,12,3,14,7,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step385416 : Forces 13 101 14 [1,9,0,8,0,5,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422845⟩, True.intro⟩, step422846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315133 : Forces 13 101 13 [1,9,0,8,0,5,12,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385416
  decide +kernel

theorem step315134 : Forces 13 101 13 [1,9,0,8,0,5,0,3,12,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221962 : Forces 13 101 12 [1,9,0,8,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step315130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315131⟩, True.intro⟩, step315132⟩, True.intro⟩, step315133⟩, True.intro⟩, step315134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143909 : Forces 13 101 11 [1,9,0,8,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221962
  decide +kernel

theorem step83062 : Forces 13 101 10 [1,9,0,8,0,5,0,3,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step143909
  decide +kernel

theorem step143910 : Forces 13 101 11 [1,0,9,8,0,5,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143911 : Forces 13 101 11 [1,10,9,8,0,5,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143912 : Forces 13 101 11 [1,0,9,8,10,5,0,3,0,7,4,2] [] Required := by
  refine priced 16 [(2,p 0x192d282241cc20e5122082),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step143913 : Forces 13 101 11 [1,0,9,8,0,5,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143914 : Forces 13 101 11 [1,0,9,8,0,5,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step83063 : Forces 13 101 10 [1,0,9,8,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143911⟩, True.intro⟩, True.intro⟩, step143912⟩, True.intro⟩, step143913⟩, True.intro⟩, step143914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143915 : Forces 13 101 11 [1,0,0,8,9,5,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e61072873905962882),(1,p 0x6494a099073073944922082),(1,p 0x264a5044739838e1882)] ?_
  decide +kernel

theorem step143916 : Forces 13 101 11 [1,10,0,8,9,5,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143917 : Forces 13 101 11 [1,0,10,8,9,5,0,3,0,7,4,2] [] Required := by
  refine priced 16 [(2,p 0x192d282241cc20e5122082),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step143918 : Forces 13 101 11 [1,0,0,8,9,5,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143919 : Forces 13 101 11 [1,0,0,8,9,5,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step83064 : Forces 13 101 10 [1,0,0,8,9,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143916⟩, step143917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143918⟩, True.intro⟩, step143919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83065 : Forces 13 101 10 [1,0,0,8,0,5,9,3,0,7,4,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c4a4c4482906962882),(1333,p 0x12948529448a1082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step83066 : Forces 13 101 10 [1,0,0,8,0,5,0,3,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39866 : Forces 13 101 9 [1,0,0,8,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step83061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83062⟩, step83063⟩, True.intro⟩, step83064⟩, True.intro⟩, step83065⟩, True.intro⟩, step83066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39867 : Forces 13 101 9 [1,0,0,0,8,5,0,3,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step39868 : Forces 13 101 9 [1,0,0,0,0,5,8,3,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step39869 : Forces 13 101 9 [1,0,0,0,0,5,0,3,8,7,4,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17979 : Forces 13 101 8 [1,0,0,0,0,5,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step39863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39864⟩, step39865⟩, step39866⟩, step39867⟩, True.intro⟩, step39868⟩, True.intro⟩, step39869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17980 : Forces 13 101 8 [1,0,0,0,0,0,5,3,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2625025272689e5962882),(1,p 0xcb24a5025272279a4922082),(1,p 0x65325281e69638e1882)] ?_
  decide +kernel

theorem step17981 : Forces 13 101 8 [1,7,0,0,0,0,5,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

end Pure13L101
