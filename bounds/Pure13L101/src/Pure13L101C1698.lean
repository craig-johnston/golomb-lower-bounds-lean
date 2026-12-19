import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43189 : Forces 13 101 9 [1,0,0,0,7,6,0,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step152774 : Forces 13 101 11 [1,8,0,0,7,6,0,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step233537 : Forces 13 101 12 [1,8,10,0,7,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step233538 : Forces 13 101 12 [1,8,10,11,7,6,0,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step328536 : Forces 13 101 13 [1,8,10,0,7,6,11,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step328537 : Forces 13 101 13 [1,8,10,12,7,6,11,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step428235 : Forces 13 101 15 [1,8,10,0,7,6,11,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428236 : Forces 13 101 15 [1,8,10,14,7,6,11,4,12,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step428237 : Forces 13 101 15 [1,8,10,0,7,6,11,4,12,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step394118 : Forces 13 101 14 [1,8,10,0,7,6,11,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328538 : Forces 13 101 13 [1,8,10,0,7,6,11,4,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step394118
  decide +kernel

theorem step328539 : Forces 13 101 13 [1,8,10,0,7,6,11,4,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233539 : Forces 13 101 12 [1,8,10,0,7,6,11,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328538⟩, step328539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328540 : Forces 13 101 13 [1,8,10,0,7,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328541 : Forces 13 101 13 [1,8,10,12,7,6,0,4,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step328542 : Forces 13 101 13 [1,8,10,0,7,6,12,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step328543 : Forces 13 101 13 [1,8,10,0,7,6,0,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233540 : Forces 13 101 12 [1,8,10,0,7,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328541⟩, True.intro⟩, True.intro⟩, step328542⟩, True.intro⟩, True.intro⟩, step328543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328544 : Forces 13 101 13 [1,8,10,0,7,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step328545 : Forces 13 101 13 [1,8,10,12,7,6,0,4,0,11,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step328546 : Forces 13 101 13 [1,8,10,0,7,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328547 : Forces 13 101 13 [1,8,10,0,7,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233541 : Forces 13 101 12 [1,8,10,0,7,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328545⟩, True.intro⟩, True.intro⟩, step328546⟩, True.intro⟩, step328547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152775 : Forces 13 101 11 [1,8,10,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233538⟩, True.intro⟩, True.intro⟩, step233539⟩, True.intro⟩, step233540⟩, step233541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233542 : Forces 13 101 12 [1,8,0,10,7,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233543 : Forces 13 101 12 [1,8,11,10,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c8)] ?_
  decide +kernel

theorem step233544 : Forces 13 101 12 [1,8,0,10,7,6,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step328548 : Forces 13 101 13 [1,8,0,10,7,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328549 : Forces 13 101 13 [1,8,12,10,7,6,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328550 : Forces 13 101 13 [1,8,0,10,7,6,12,4,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520528e34518828c2),(625,p 0x64c524629034518828c2),(313,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step328551 : Forces 13 101 13 [1,8,0,10,7,6,0,4,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233545 : Forces 13 101 12 [1,8,0,10,7,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328550⟩, True.intro⟩, True.intro⟩, step328551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328552 : Forces 13 101 13 [1,8,0,10,7,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step442972 : Forces 13 101 16 [1,8,12,10,7,6,0,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442973 : Forces 13 101 16 [1,8,12,10,7,6,15,4,0,11,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step442974 : Forces 13 101 16 [1,8,12,10,7,6,0,4,15,11,3,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step428238 : Forces 13 101 15 [1,8,12,10,7,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442973⟩, True.intro⟩, step442974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394119 : Forces 13 101 14 [1,8,12,10,7,6,0,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428238
  decide +kernel

theorem step328553 : Forces 13 101 13 [1,8,12,10,7,6,0,4,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step394119
  decide +kernel

theorem step328554 : Forces 13 101 13 [1,8,0,10,7,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328555 : Forces 13 101 13 [1,8,0,10,7,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233546 : Forces 13 101 12 [1,8,0,10,7,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328554⟩, True.intro⟩, step328555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152776 : Forces 13 101 11 [1,8,0,10,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233544⟩, True.intro⟩, step233545⟩, step233546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233547 : Forces 13 101 12 [1,8,0,0,7,6,10,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step233548 : Forces 13 101 12 [1,8,11,0,7,6,10,4,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step328556 : Forces 13 101 13 [1,8,0,11,7,6,10,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step328557 : Forces 13 101 13 [1,8,12,11,7,6,10,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step328558 : Forces 13 101 13 [1,8,0,11,7,6,10,4,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step328559 : Forces 13 101 13 [1,8,0,11,7,6,10,4,0,12,3,2] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step233549 : Forces 13 101 12 [1,8,0,11,7,6,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328558⟩, step328559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328560 : Forces 13 101 13 [1,8,0,0,7,6,10,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step328561 : Forces 13 101 13 [1,8,12,0,7,6,10,4,11,0,3,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step328562 : Forces 13 101 13 [1,8,0,12,7,6,10,4,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step328563 : Forces 13 101 13 [1,8,0,0,7,6,10,4,11,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233550 : Forces 13 101 12 [1,8,0,0,7,6,10,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328561⟩, step328562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233551 : Forces 13 101 12 [1,8,0,0,7,6,10,4,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step152777 : Forces 13 101 11 [1,8,0,0,7,6,10,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233548⟩, step233549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233550⟩, step233551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233552 : Forces 13 101 12 [1,8,0,0,7,6,0,4,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step328564 : Forces 13 101 13 [1,8,11,0,7,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328565 : Forces 13 101 13 [1,8,11,12,7,6,0,4,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step442975 : Forces 13 101 16 [1,8,11,0,7,6,12,4,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step442976 : Forces 13 101 16 [1,8,11,15,7,6,12,4,10,0,3,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step442977 : Forces 13 101 16 [1,8,11,0,7,6,12,4,10,15,3,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step428239 : Forces 13 101 15 [1,8,11,0,7,6,12,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step442975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394120 : Forces 13 101 14 [1,8,11,0,7,6,12,4,10,0,3,2] [] Required := by
  refine advance 7 9 ?_ step428239
  decide +kernel

theorem step328566 : Forces 13 101 13 [1,8,11,0,7,6,12,4,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step394120
  decide +kernel

theorem step328567 : Forces 13 101 13 [1,8,11,0,7,6,0,4,10,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x990730839468a41842082102)] ?_
  decide +kernel

theorem step233553 : Forces 13 101 12 [1,8,11,0,7,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328565⟩, True.intro⟩, True.intro⟩, step328566⟩, True.intro⟩, True.intro⟩, step328567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328568 : Forces 13 101 13 [1,8,0,11,7,6,0,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step328569 : Forces 13 101 13 [1,8,12,11,7,6,0,4,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328570 : Forces 13 101 13 [1,8,0,11,7,6,12,4,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step328571 : Forces 13 101 13 [1,8,0,11,7,6,0,4,10,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x4c839841ca2c418820c2)] ?_
  decide +kernel

theorem step233554 : Forces 13 101 12 [1,8,0,11,7,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328570⟩, True.intro⟩, True.intro⟩, step328571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328572 : Forces 13 101 13 [1,8,0,0,7,6,11,4,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step328573 : Forces 13 101 13 [1,8,12,0,7,6,11,4,10,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step328574 : Forces 13 101 13 [1,8,0,12,7,6,11,4,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step328575 : Forces 13 101 13 [1,8,0,0,7,6,11,4,10,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step233555 : Forces 13 101 12 [1,8,0,0,7,6,11,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step328572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328573⟩, step328574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233556 : Forces 13 101 12 [1,8,0,0,7,6,0,4,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152778 : Forces 13 101 11 [1,8,0,0,7,6,0,4,10,0,3,2] [] Required := by
  refine splitGap ?_ step233552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233553⟩, step233554⟩, True.intro⟩, True.intro⟩, step233555⟩, True.intro⟩, True.intro⟩, step233556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152779 : Forces 13 101 11 [1,8,0,0,7,6,0,4,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step89821 : Forces 13 101 10 [1,8,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152775⟩, step152776⟩, True.intro⟩, True.intro⟩, step152777⟩, True.intro⟩, step152778⟩, step152779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43190 : Forces 13 101 9 [1,8,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89821
  decide +kernel

theorem step89822 : Forces 13 101 10 [1,0,8,0,7,6,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step233557 : Forces 13 101 12 [1,9,8,0,7,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step233558 : Forces 13 101 12 [1,9,8,11,7,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step233559 : Forces 13 101 12 [1,9,8,0,7,6,11,4,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step328576 : Forces 13 101 13 [1,9,8,0,7,6,0,4,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step328577 : Forces 13 101 13 [1,9,8,12,7,6,0,4,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0xc98a48c520a92730939441c8),(625,p 0xc98a48c520992730839439c8),(313,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step328578 : Forces 13 101 13 [1,9,8,0,7,6,12,4,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step328579 : Forces 13 101 13 [1,9,8,0,7,6,0,4,11,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233560 : Forces 13 101 12 [1,9,8,0,7,6,0,4,11,0,3,2] [] Required := by
  refine splitGap ?_ step328576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328577⟩, True.intro⟩, True.intro⟩, step328578⟩, True.intro⟩, True.intro⟩, step328579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328580 : Forces 13 101 13 [1,9,8,0,7,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step442978 : Forces 13 101 16 [1,9,8,12,7,6,0,4,0,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step442979 : Forces 13 101 16 [1,9,8,12,7,6,15,4,0,11,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step442980 : Forces 13 101 16 [1,9,8,12,7,6,0,4,15,11,3,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step428240 : Forces 13 101 15 [1,9,8,12,7,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step442978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442979⟩, True.intro⟩, step442980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394121 : Forces 13 101 14 [1,9,8,12,7,6,0,4,0,11,3,2] [] Required := by
  refine advance 9 11 ?_ step428240
  decide +kernel

theorem step328581 : Forces 13 101 13 [1,9,8,12,7,6,0,4,0,11,3,2] [] Required := by
  refine advance 4 6 ?_ step394121
  decide +kernel

theorem step328582 : Forces 13 101 13 [1,9,8,0,7,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328583 : Forces 13 101 13 [1,9,8,0,7,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233561 : Forces 13 101 12 [1,9,8,0,7,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step328581⟩, True.intro⟩, True.intro⟩, step328582⟩, True.intro⟩, step328583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152780 : Forces 13 101 11 [1,9,8,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233558⟩, True.intro⟩, True.intro⟩, step233559⟩, True.intro⟩, step233560⟩, step233561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89823 : Forces 13 101 10 [1,9,8,0,7,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152780
  decide +kernel

theorem step89824 : Forces 13 101 10 [1,0,8,9,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939841ca1ce4162882),(834,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step89825 : Forces 13 101 10 [1,0,8,0,7,6,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step89826 : Forces 13 101 10 [1,0,8,0,7,6,0,4,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step152781 : Forces 13 101 11 [1,0,8,0,7,6,0,4,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step442981 : Forces 13 101 16 [1,10,8,0,7,6,0,4,0,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step448853 : Forces 13 101 17 [1,10,8,15,7,6,0,4,0,9,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448854 : Forces 13 101 17 [1,10,8,15,7,6,16,4,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step448855 : Forces 13 101 17 [1,10,8,15,7,6,0,4,16,9,3,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step442982 : Forces 13 101 16 [1,10,8,15,7,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step448853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448854⟩, True.intro⟩, step448855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step442983 : Forces 13 101 16 [1,10,8,0,7,6,15,4,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step442984 : Forces 13 101 16 [1,10,8,0,7,6,0,4,15,9,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step428241 : Forces 13 101 15 [1,10,8,0,7,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step442981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442982⟩, True.intro⟩, True.intro⟩, step442983⟩, True.intro⟩, step442984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394122 : Forces 13 101 14 [1,10,8,0,7,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 12 ?_ step428241
  decide +kernel

theorem step328584 : Forces 13 101 13 [1,10,8,0,7,6,0,4,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step394122
  decide +kernel

theorem step233562 : Forces 13 101 12 [1,10,8,0,7,6,0,4,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step328584
  decide +kernel

theorem step152782 : Forces 13 101 11 [1,10,8,0,7,6,0,4,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step233562
  decide +kernel

theorem step152783 : Forces 13 101 11 [1,0,8,10,7,6,0,4,0,9,3,2] [] Required := by
  refine priced 20 [(2,p 0x3262504c839841ca1ce4162882),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step152784 : Forces 13 101 11 [1,0,8,0,7,6,10,4,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step152785 : Forces 13 101 11 [1,0,8,0,7,6,0,4,10,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step89827 : Forces 13 101 10 [1,0,8,0,7,6,0,4,0,9,3,2] [] Required := by
  refine splitGap ?_ step152781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step152782⟩, True.intro⟩, step152783⟩, True.intro⟩, True.intro⟩, step152784⟩, True.intro⟩, step152785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43191 : Forces 13 101 9 [1,0,8,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89823⟩, True.intro⟩, step89824⟩, True.intro⟩, True.intro⟩, step89825⟩, True.intro⟩, step89826⟩, step89827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89828 : Forces 13 101 10 [1,0,0,8,7,6,0,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e61072873905962882),(1,p 0x196494a099073073944922082),(1,p 0xca64a5044739838e1882)] ?_
  decide +kernel

theorem step233563 : Forces 13 101 12 [1,9,0,8,7,6,0,4,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step233564 : Forces 13 101 12 [1,9,11,8,7,6,0,4,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step233565 : Forces 13 101 12 [1,9,0,8,7,6,11,4,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step233566 : Forces 13 101 12 [1,9,0,8,7,6,0,4,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step328585 : Forces 13 101 13 [1,9,0,8,7,6,0,4,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step328586 : Forces 13 101 13 [1,9,12,8,7,6,0,4,0,11,3,2] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step328587 : Forces 13 101 13 [1,9,0,8,7,6,12,4,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step328588 : Forces 13 101 13 [1,9,0,8,7,6,0,4,12,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step233567 : Forces 13 101 12 [1,9,0,8,7,6,0,4,0,11,3,2] [] Required := by
  refine splitGap ?_ step328585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328587⟩, True.intro⟩, step328588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152786 : Forces 13 101 11 [1,9,0,8,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step233563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233565⟩, True.intro⟩, step233566⟩, step233567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89829 : Forces 13 101 10 [1,9,0,8,7,6,0,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152786
  decide +kernel

theorem step89830 : Forces 13 101 10 [1,0,9,8,7,6,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0xcb262504c939841ca1ce4162882),(834,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step89831 : Forces 13 101 10 [1,0,0,8,7,6,9,4,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step89832 : Forces 13 101 10 [1,0,0,8,7,6,0,4,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step89833 : Forces 13 101 10 [1,0,0,8,7,6,0,4,0,9,3,2] [] Required := by
  refine priced 9998 [(833,p 0xc98941324e61072883906962882),(1667,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step43192 : Forces 13 101 9 [1,0,0,8,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89829⟩, step89830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89831⟩, True.intro⟩, step89832⟩, step89833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43193 : Forces 13 101 9 [1,0,0,0,7,6,8,4,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step89834 : Forces 13 101 10 [1,0,0,0,7,6,0,4,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc20e51e5962882),(1,p 0x1931492641cc1ce51a4922082),(1,p 0x18a5111ce61638e1882)] ?_
  decide +kernel

theorem step233568 : Forces 13 101 12 [1,9,0,0,7,6,0,4,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step428242 : Forces 13 101 15 [1,9,11,0,7,6,0,4,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428243 : Forces 13 101 15 [1,9,11,14,7,6,0,4,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step428244 : Forces 13 101 15 [1,9,11,0,7,6,14,4,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step428245 : Forces 13 101 15 [1,9,11,0,7,6,0,4,8,14,3,2] [] Required := by
  refine priced 10003 [(1071,p 0x990730839468c41842082102),(358,p 0x2641cc20e51a2106)] ?_
  decide +kernel

theorem step394123 : Forces 13 101 14 [1,9,11,0,7,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step428242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428243⟩, True.intro⟩, True.intro⟩, step428244⟩, True.intro⟩, True.intro⟩, step428245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328589 : Forces 13 101 13 [1,9,11,0,7,6,0,4,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step394123
  decide +kernel

theorem step233569 : Forces 13 101 12 [1,9,11,0,7,6,0,4,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step328589
  decide +kernel

theorem step233570 : Forces 13 101 12 [1,9,0,11,7,6,0,4,8,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839439c834518828c2),(555,p 0xc98a48c520992730839439c834418820c2)] ?_
  decide +kernel

theorem step233571 : Forces 13 101 12 [1,9,0,0,7,6,11,4,8,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d24318818c2),(4,p 0x1218c6)] ?_
  decide +kernel

theorem step233572 : Forces 13 101 12 [1,9,0,0,7,6,0,4,8,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step152787 : Forces 13 101 11 [1,9,0,0,7,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step233568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233569⟩, step233570⟩, True.intro⟩, True.intro⟩, step233571⟩, True.intro⟩, True.intro⟩, step233572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89835 : Forces 13 101 10 [1,9,0,0,7,6,0,4,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152787
  decide +kernel

theorem step89836 : Forces 13 101 10 [1,0,9,0,7,6,0,4,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f1883162882),(527,p 0x19314918a41324e610728d1883122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step89837 : Forces 13 101 10 [1,0,0,9,7,6,0,4,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step89838 : Forces 13 101 10 [1,0,0,0,7,6,9,4,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step89839 : Forces 13 101 10 [1,0,0,0,7,6,0,4,8,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43194 : Forces 13 101 9 [1,0,0,0,7,6,0,4,8,0,3,2] [] Required := by
  refine splitGap ?_ step89834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89835⟩, step89836⟩, step89837⟩, True.intro⟩, True.intro⟩, step89838⟩, True.intro⟩, True.intro⟩, step89839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43195 : Forces 13 101 9 [1,0,0,0,7,6,0,4,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19330 : Forces 13 101 8 [1,0,0,0,7,6,0,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43190⟩, step43191⟩, step43192⟩, True.intro⟩, True.intro⟩, step43193⟩, True.intro⟩, step43194⟩, step43195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43196 : Forces 13 101 9 [1,0,0,0,0,6,7,4,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step152788 : Forces 13 101 11 [1,8,0,0,0,6,7,4,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step152789 : Forces 13 101 11 [1,8,10,0,0,6,7,4,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x32992940949c6922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step328590 : Forces 13 101 13 [1,8,0,10,0,6,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step428246 : Forces 13 101 15 [1,8,12,10,0,6,7,4,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step428247 : Forces 13 101 15 [1,8,12,10,14,6,7,4,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step428248 : Forces 13 101 15 [1,8,12,10,0,6,7,4,14,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step428249 : Forces 13 101 15 [1,8,12,10,0,6,7,4,0,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step394124 : Forces 13 101 14 [1,8,12,10,0,6,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step428246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428248⟩, step428249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328591 : Forces 13 101 13 [1,8,12,10,0,6,7,4,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step394124
  decide +kernel

theorem step428250 : Forces 13 101 15 [1,8,0,10,12,6,7,4,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step428251 : Forces 13 101 15 [1,8,14,10,12,6,7,4,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step428252 : Forces 13 101 15 [1,8,0,10,12,6,7,4,14,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step428253 : Forces 13 101 15 [1,8,0,10,12,6,7,4,0,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step394125 : Forces 13 101 14 [1,8,0,10,12,6,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step428250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428252⟩, step428253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328592 : Forces 13 101 13 [1,8,0,10,12,6,7,4,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step394125
  decide +kernel

theorem step428254 : Forces 13 101 15 [1,8,0,10,0,6,7,4,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step428255 : Forces 13 101 15 [1,8,14,10,0,6,7,4,12,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step428256 : Forces 13 101 15 [1,8,0,10,14,6,7,4,12,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c618830c2)] ?_
  decide +kernel

theorem step428257 : Forces 13 101 15 [1,8,0,10,0,6,7,4,12,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step394126 : Forces 13 101 14 [1,8,0,10,0,6,7,4,12,0,3,2] [] Required := by
  refine splitGap ?_ step428254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428255⟩, True.intro⟩, step428256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328593 : Forces 13 101 13 [1,8,0,10,0,6,7,4,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step394126
  decide +kernel

theorem step328594 : Forces 13 101 13 [1,8,0,10,0,6,7,4,0,12,3,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step233573 : Forces 13 101 12 [1,8,0,10,0,6,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328591⟩, True.intro⟩, step328592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328593⟩, step328594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152790 : Forces 13 101 11 [1,8,0,10,0,6,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233573
  decide +kernel

theorem step152791 : Forces 13 101 11 [1,8,0,0,10,6,7,4,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a0624e25261292913c518828c2),(476,p 0x653252812938d24318818c2),(953,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step152792 : Forces 13 101 11 [1,8,0,0,0,6,7,4,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e44d2c418820c2),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step152793 : Forces 13 101 11 [1,8,0,0,0,6,7,4,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step89840 : Forces 13 101 10 [1,8,0,0,0,6,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step152788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152789⟩, step152790⟩, step152791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152792⟩, step152793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43197 : Forces 13 101 9 [1,8,0,0,0,6,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89840
  decide +kernel

theorem step43198 : Forces 13 101 9 [1,0,8,0,0,6,7,4,0,0,3,2] [] Required := by
  refine priced 9998 [(333,p 0x32c98940c49c624c4d120831a3082),(1000,p 0x194c94a04a4e34b10830e1882),(667,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step89841 : Forces 13 101 10 [1,0,0,8,0,6,7,4,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step328595 : Forces 13 101 13 [1,9,0,8,0,6,7,4,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step428258 : Forces 13 101 15 [1,9,12,8,0,6,7,4,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step428259 : Forces 13 101 15 [1,9,12,8,14,6,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step442985 : Forces 13 101 16 [1,9,12,8,0,6,7,4,14,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step442986 : Forces 13 101 16 [1,9,12,8,15,6,7,4,14,0,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step442987 : Forces 13 101 16 [1,9,12,8,0,6,7,4,14,15,3,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step428260 : Forces 13 101 15 [1,9,12,8,0,6,7,4,14,0,3,2] [] Required := by
  refine splitGap ?_ step442985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428261 : Forces 13 101 15 [1,9,12,8,0,6,7,4,0,14,3,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step394127 : Forces 13 101 14 [1,9,12,8,0,6,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step428258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428260⟩, step428261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step328596 : Forces 13 101 13 [1,9,12,8,0,6,7,4,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step394127
  decide +kernel

theorem step328597 : Forces 13 101 13 [1,9,0,8,12,6,7,4,0,0,3,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a4844618830c2),(972,p 0xca64a5024318818c2),(278,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step328598 : Forces 13 101 13 [1,9,0,8,0,6,7,4,12,0,3,2] [] Required := by
  refine priced 10005 [(333,p 0xc98a48c520628e31462649483c618830c2),(334,p 0xc98a48c520628e314626414834518828c2),(2333,p 0x18c6)] ?_
  decide +kernel

theorem step328599 : Forces 13 101 13 [1,9,0,8,0,6,7,4,0,12,3,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step233574 : Forces 13 101 12 [1,9,0,8,0,6,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step328595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step328596⟩, True.intro⟩, step328597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step328598⟩, step328599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152794 : Forces 13 101 11 [1,9,0,8,0,6,7,4,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step233574
  decide +kernel

theorem step89842 : Forces 13 101 10 [1,9,0,8,0,6,7,4,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step152794
  decide +kernel

theorem step89843 : Forces 13 101 10 [1,0,9,8,0,6,7,4,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step89844 : Forces 13 101 10 [1,0,0,8,9,6,7,4,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step89845 : Forces 13 101 10 [1,0,0,8,0,6,7,4,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step89846 : Forces 13 101 10 [1,0,0,8,0,6,7,4,0,9,3,2] [] Required := by
  refine priced 10006 [(455,p 0xc98940c49c524c4482906922082),(909,p 0x4a5234529048a1082),(1818,p 0x12948529448a1082),(909,p 0x12948529438a1082)] ?_
  decide +kernel

theorem step43199 : Forces 13 101 9 [1,0,0,8,0,6,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step89841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89842⟩, step89843⟩, True.intro⟩, step89844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89845⟩, step89846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43200 : Forces 13 101 9 [1,0,0,0,8,6,7,4,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step43201 : Forces 13 101 9 [1,0,0,0,0,6,7,4,8,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step43202 : Forces 13 101 9 [1,0,0,0,0,6,7,4,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19331 : Forces 13 101 8 [1,0,0,0,0,6,7,4,0,0,3,2] [] Required := by
  refine splitGap ?_ step43196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43197⟩, step43198⟩, step43199⟩, step43200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step43201⟩, step43202⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
