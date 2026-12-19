import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step132076 : Forces 13 101 11 [1,3,9,0,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step208128 : Forces 13 101 12 [1,3,9,10,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step208129 : Forces 13 101 12 [1,3,9,10,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step208130 : Forces 13 101 12 [1,3,9,10,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step417138 : Forces 13 101 15 [1,3,9,10,0,8,0,6,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step417139 : Forces 13 101 15 [1,3,9,10,14,8,0,6,11,0,5,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step417140 : Forces 13 101 15 [1,3,9,10,0,8,14,6,11,0,5,2] [] Required := by
  refine collision 1 4 5 7 22 ?_
  decide +kernel

theorem step417141 : Forces 13 101 15 [1,3,9,10,0,8,0,6,11,14,5,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step375494 : Forces 13 101 14 [1,3,9,10,0,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step417138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417139⟩, True.intro⟩, step417140⟩, True.intro⟩, True.intro⟩, step417141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300275 : Forces 13 101 13 [1,3,9,10,0,8,0,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375494
  decide +kernel

theorem step208131 : Forces 13 101 12 [1,3,9,10,0,8,0,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300275
  decide +kernel

theorem step208132 : Forces 13 101 12 [1,3,9,10,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step132077 : Forces 13 101 11 [1,3,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208129⟩, True.intro⟩, step208130⟩, True.intro⟩, step208131⟩, step208132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208133 : Forces 13 101 12 [1,3,9,0,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step208134 : Forces 13 101 12 [1,3,9,11,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x65325282239cc),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step417142 : Forces 13 101 15 [1,3,9,0,10,8,11,6,0,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step437793 : Forces 13 101 16 [1,3,9,14,10,8,11,6,0,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step437794 : Forces 13 101 16 [1,3,9,14,10,8,11,6,15,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step446284 : Forces 13 101 17 [1,3,9,14,10,8,11,6,0,15,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step446285 : Forces 13 101 17 [1,3,9,14,10,8,11,6,16,15,5,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step437795 : Forces 13 101 16 [1,3,9,14,10,8,11,6,0,15,5,2] [] Required := by
  refine splitGap ?_ step446284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417143 : Forces 13 101 15 [1,3,9,14,10,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step437793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437794⟩, step437795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437796 : Forces 13 101 16 [1,3,9,0,10,8,11,6,14,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437797 : Forces 13 101 16 [1,3,9,15,10,8,11,6,14,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step437798 : Forces 13 101 16 [1,3,9,0,10,8,11,6,14,15,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step417144 : Forces 13 101 15 [1,3,9,0,10,8,11,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step437796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417145 : Forces 13 101 15 [1,3,9,0,10,8,11,6,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step375495 : Forces 13 101 14 [1,3,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step417142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417144⟩, step417145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300276 : Forces 13 101 13 [1,3,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375495
  decide +kernel

theorem step208135 : Forces 13 101 12 [1,3,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300276
  decide +kernel

theorem step417146 : Forces 13 101 15 [1,3,9,0,10,8,0,6,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step437799 : Forces 13 101 16 [1,3,9,14,10,8,0,6,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437800 : Forces 13 101 16 [1,3,9,14,10,8,15,6,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step437801 : Forces 13 101 16 [1,3,9,14,10,8,0,6,11,15,5,2] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step417147 : Forces 13 101 15 [1,3,9,14,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step437799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437800⟩, True.intro⟩, True.intro⟩, step437801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437802 : Forces 13 101 16 [1,3,9,0,10,8,14,6,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437803 : Forces 13 101 16 [1,3,9,15,10,8,14,6,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step437804 : Forces 13 101 16 [1,3,9,0,10,8,14,6,11,15,5,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step417148 : Forces 13 101 15 [1,3,9,0,10,8,14,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step437802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437805 : Forces 13 101 16 [1,3,9,0,10,8,0,6,11,14,5,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step437806 : Forces 13 101 16 [1,3,9,15,10,8,0,6,11,14,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step437807 : Forces 13 101 16 [1,3,9,0,10,8,15,6,11,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step417149 : Forces 13 101 15 [1,3,9,0,10,8,0,6,11,14,5,2] [] Required := by
  refine splitGap ?_ step437805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437806⟩, True.intro⟩, True.intro⟩, step437807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375496 : Forces 13 101 14 [1,3,9,0,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step417146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417147⟩, True.intro⟩, True.intro⟩, step417148⟩, True.intro⟩, True.intro⟩, step417149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300277 : Forces 13 101 13 [1,3,9,0,10,8,0,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step375496
  decide +kernel

theorem step208136 : Forces 13 101 12 [1,3,9,0,10,8,0,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step300277
  decide +kernel

theorem step208137 : Forces 13 101 12 [1,3,9,0,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132078 : Forces 13 101 11 [1,3,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208134⟩, True.intro⟩, True.intro⟩, step208135⟩, True.intro⟩, step208136⟩, step208137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132079 : Forces 13 101 11 [1,3,9,0,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step132080 : Forces 13 101 11 [1,3,9,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step132081 : Forces 13 101 11 [1,3,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x4a521ce7162108)] ?_
  decide +kernel

theorem step72643 : Forces 13 101 10 [1,3,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132077⟩, step132078⟩, True.intro⟩, step132079⟩, True.intro⟩, step132080⟩, step132081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132082 : Forces 13 101 11 [1,3,0,9,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208138 : Forces 13 101 12 [1,3,10,9,0,8,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step208139 : Forces 13 101 12 [1,3,10,9,11,8,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step208140 : Forces 13 101 12 [1,3,10,9,0,8,11,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step300278 : Forces 13 101 13 [1,3,10,9,0,8,0,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step437808 : Forces 13 101 16 [1,3,10,9,12,8,0,6,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437809 : Forces 13 101 16 [1,3,10,9,12,8,15,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step437810 : Forces 13 101 16 [1,3,10,9,12,8,0,6,11,15,5,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step417150 : Forces 13 101 15 [1,3,10,9,12,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step437808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437809⟩, True.intro⟩, True.intro⟩, step437810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375497 : Forces 13 101 14 [1,3,10,9,12,8,0,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417150
  decide +kernel

theorem step300279 : Forces 13 101 13 [1,3,10,9,12,8,0,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375497
  decide +kernel

theorem step437811 : Forces 13 101 16 [1,3,10,9,0,8,12,6,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step437812 : Forces 13 101 16 [1,3,10,9,15,8,12,6,11,0,5,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step437813 : Forces 13 101 16 [1,3,10,9,0,8,12,6,11,15,5,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step417151 : Forces 13 101 15 [1,3,10,9,0,8,12,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step437811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375498 : Forces 13 101 14 [1,3,10,9,0,8,12,6,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417151
  decide +kernel

theorem step300280 : Forces 13 101 13 [1,3,10,9,0,8,12,6,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375498
  decide +kernel

theorem step300281 : Forces 13 101 13 [1,3,10,9,0,8,0,6,11,12,5,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step208141 : Forces 13 101 12 [1,3,10,9,0,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300279⟩, True.intro⟩, step300280⟩, True.intro⟩, True.intro⟩, step300281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208142 : Forces 13 101 12 [1,3,10,9,0,8,0,6,0,11,5,2] [] Required := by
  refine priced 3 [(1,p 0xa9294111ce61a2948)] ?_
  decide +kernel

theorem step132083 : Forces 13 101 11 [1,3,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208139⟩, True.intro⟩, step208140⟩, True.intro⟩, step208141⟩, step208142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208143 : Forces 13 101 12 [1,3,0,9,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300282 : Forces 13 101 13 [1,3,11,9,10,8,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step300283 : Forces 13 101 13 [1,3,11,9,10,8,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step300284 : Forces 13 101 13 [1,3,11,9,10,8,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step300285 : Forces 13 101 13 [1,3,11,9,10,8,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208144 : Forces 13 101 12 [1,3,11,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300283⟩, True.intro⟩, step300284⟩, step300285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208145 : Forces 13 101 12 [1,3,0,9,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step300286 : Forces 13 101 13 [1,3,0,9,10,8,0,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step375499 : Forces 13 101 14 [1,3,12,9,10,8,0,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375500 : Forces 13 101 14 [1,3,12,9,10,8,13,6,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step375501 : Forces 13 101 14 [1,3,12,9,10,8,0,6,11,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step300287 : Forces 13 101 13 [1,3,12,9,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375500⟩, True.intro⟩, True.intro⟩, step375501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300288 : Forces 13 101 13 [1,3,0,9,10,8,12,6,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step300289 : Forces 13 101 13 [1,3,0,9,10,8,0,6,11,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208146 : Forces 13 101 12 [1,3,0,9,10,8,0,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300288⟩, True.intro⟩, True.intro⟩, step300289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208147 : Forces 13 101 12 [1,3,0,9,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132084 : Forces 13 101 11 [1,3,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208145⟩, True.intro⟩, step208146⟩, step208147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208148 : Forces 13 101 12 [1,3,0,9,0,8,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step208149 : Forces 13 101 12 [1,3,11,9,0,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step300290 : Forces 13 101 13 [1,3,0,9,11,8,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300291 : Forces 13 101 13 [1,3,12,9,11,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step300292 : Forces 13 101 13 [1,3,0,9,11,8,10,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step300293 : Forces 13 101 13 [1,3,0,9,11,8,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208150 : Forces 13 101 12 [1,3,0,9,11,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300292⟩, step300293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300294 : Forces 13 101 13 [1,3,0,9,0,8,10,6,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300295 : Forces 13 101 13 [1,3,12,9,0,8,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step375502 : Forces 13 101 14 [1,3,0,9,12,8,10,6,11,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375503 : Forces 13 101 14 [1,3,13,9,12,8,10,6,11,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step375504 : Forces 13 101 14 [1,3,0,9,12,8,10,6,11,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300296 : Forces 13 101 13 [1,3,0,9,12,8,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step375502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300297 : Forces 13 101 13 [1,3,0,9,0,8,10,6,11,12,5,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step208151 : Forces 13 101 12 [1,3,0,9,0,8,10,6,11,0,5,2] [] Required := by
  refine splitGap ?_ step300294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300295⟩, True.intro⟩, step300296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208152 : Forces 13 101 12 [1,3,0,9,0,8,10,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132085 : Forces 13 101 11 [1,3,0,9,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208149⟩, True.intro⟩, step208150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208151⟩, step208152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208153 : Forces 13 101 12 [1,3,0,9,0,8,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step300298 : Forces 13 101 13 [1,3,11,9,0,8,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step300299 : Forces 13 101 13 [1,3,11,9,12,8,0,6,10,0,5,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step300300 : Forces 13 101 13 [1,3,11,9,0,8,12,6,10,0,5,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step300301 : Forces 13 101 13 [1,3,11,9,0,8,0,6,10,12,5,2] [] Required := by
  refine priced 3 [(1,p 0x111ce61a2948)] ?_
  decide +kernel

theorem step208154 : Forces 13 101 12 [1,3,11,9,0,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300299⟩, True.intro⟩, step300300⟩, True.intro⟩, True.intro⟩, step300301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300302 : Forces 13 101 13 [1,3,0,9,11,8,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300303 : Forces 13 101 13 [1,3,12,9,11,8,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300304 : Forces 13 101 13 [1,3,0,9,11,8,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300305 : Forces 13 101 13 [1,3,0,9,11,8,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208155 : Forces 13 101 12 [1,3,0,9,11,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300304⟩, True.intro⟩, True.intro⟩, step300305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300306 : Forces 13 101 13 [1,3,0,9,0,8,11,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300307 : Forces 13 101 13 [1,3,12,9,0,8,11,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step375505 : Forces 13 101 14 [1,3,0,9,12,8,11,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375506 : Forces 13 101 14 [1,3,13,9,12,8,11,6,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step375507 : Forces 13 101 14 [1,3,0,9,12,8,11,6,10,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300308 : Forces 13 101 13 [1,3,0,9,12,8,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300309 : Forces 13 101 13 [1,3,0,9,0,8,11,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208156 : Forces 13 101 12 [1,3,0,9,0,8,11,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300307⟩, True.intro⟩, step300308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208157 : Forces 13 101 12 [1,3,0,9,0,8,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132086 : Forces 13 101 11 [1,3,0,9,0,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208154⟩, True.intro⟩, step208155⟩, True.intro⟩, step208156⟩, True.intro⟩, True.intro⟩, step208157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208158 : Forces 13 101 12 [1,3,0,9,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208159 : Forces 13 101 12 [1,3,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step300310 : Forces 13 101 13 [1,3,0,9,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300311 : Forces 13 101 13 [1,3,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step300312 : Forces 13 101 13 [1,3,0,9,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step300313 : Forces 13 101 13 [1,3,0,9,11,8,0,6,12,10,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step208160 : Forces 13 101 12 [1,3,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step300310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300312⟩, True.intro⟩, step300313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208161 : Forces 13 101 12 [1,3,0,9,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step208162 : Forces 13 101 12 [1,3,0,9,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132087 : Forces 13 101 11 [1,3,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step208158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208159⟩, True.intro⟩, step208160⟩, True.intro⟩, step208161⟩, True.intro⟩, step208162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72644 : Forces 13 101 10 [1,3,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132083⟩, True.intro⟩, step132084⟩, True.intro⟩, step132085⟩, True.intro⟩, step132086⟩, step132087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132088 : Forces 13 101 11 [1,3,0,0,9,8,0,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step208163 : Forces 13 101 12 [1,3,10,0,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step300314 : Forces 13 101 13 [1,3,10,11,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step300315 : Forces 13 101 13 [1,3,10,11,9,8,12,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step437814 : Forces 13 101 16 [1,3,10,11,9,8,0,6,12,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step437815 : Forces 13 101 16 [1,3,10,11,9,8,15,6,12,0,5,2] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step437816 : Forces 13 101 16 [1,3,10,11,9,8,0,6,12,15,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step417152 : Forces 13 101 15 [1,3,10,11,9,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step437814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437815⟩, True.intro⟩, True.intro⟩, step437816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375508 : Forces 13 101 14 [1,3,10,11,9,8,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417152
  decide +kernel

theorem step300316 : Forces 13 101 13 [1,3,10,11,9,8,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375508
  decide +kernel

theorem step300317 : Forces 13 101 13 [1,3,10,11,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208164 : Forces 13 101 12 [1,3,10,11,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300315⟩, True.intro⟩, step300316⟩, step300317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208165 : Forces 13 101 12 [1,3,10,0,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step208166 : Forces 13 101 12 [1,3,10,0,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208167 : Forces 13 101 12 [1,3,10,0,9,8,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step132089 : Forces 13 101 11 [1,3,10,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208164⟩, True.intro⟩, True.intro⟩, step208165⟩, True.intro⟩, step208166⟩, step208167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208168 : Forces 13 101 12 [1,3,0,10,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300318 : Forces 13 101 13 [1,3,11,10,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step375509 : Forces 13 101 14 [1,3,11,10,9,8,12,6,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step375510 : Forces 13 101 14 [1,3,11,10,9,8,12,6,13,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step375511 : Forces 13 101 14 [1,3,11,10,9,8,12,6,0,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300319 : Forces 13 101 13 [1,3,11,10,9,8,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step375509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375510⟩, step375511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375512 : Forces 13 101 14 [1,3,11,10,9,8,0,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375513 : Forces 13 101 14 [1,3,11,10,9,8,13,6,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step375514 : Forces 13 101 14 [1,3,11,10,9,8,0,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step300320 : Forces 13 101 13 [1,3,11,10,9,8,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step375512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375513⟩, True.intro⟩, True.intro⟩, step375514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300321 : Forces 13 101 13 [1,3,11,10,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step208169 : Forces 13 101 12 [1,3,11,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300319⟩, True.intro⟩, step300320⟩, step300321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208170 : Forces 13 101 12 [1,3,0,10,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step208171 : Forces 13 101 12 [1,3,0,10,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step300322 : Forces 13 101 13 [1,3,0,10,9,8,0,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step300323 : Forces 13 101 13 [1,3,12,10,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step300324 : Forces 13 101 13 [1,3,0,10,9,8,12,6,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step300325 : Forces 13 101 13 [1,3,0,10,9,8,0,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208172 : Forces 13 101 12 [1,3,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step300322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300324⟩, True.intro⟩, step300325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132090 : Forces 13 101 11 [1,3,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208170⟩, True.intro⟩, step208171⟩, step208172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208173 : Forces 13 101 12 [1,3,0,0,9,8,10,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step300326 : Forces 13 101 13 [1,3,11,0,9,8,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step300327 : Forces 13 101 13 [1,3,11,12,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step300328 : Forces 13 101 13 [1,3,11,0,9,8,10,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step300329 : Forces 13 101 13 [1,3,11,0,9,8,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208174 : Forces 13 101 12 [1,3,11,0,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300328⟩, step300329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300330 : Forces 13 101 13 [1,3,0,11,9,8,10,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300331 : Forces 13 101 13 [1,3,12,11,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step300332 : Forces 13 101 13 [1,3,0,11,9,8,10,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step300333 : Forces 13 101 13 [1,3,0,11,9,8,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208175 : Forces 13 101 12 [1,3,0,11,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300332⟩, step300333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208176 : Forces 13 101 12 [1,3,0,0,9,8,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step208177 : Forces 13 101 12 [1,3,0,0,9,8,10,6,0,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132091 : Forces 13 101 11 [1,3,0,0,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208174⟩, step208175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208176⟩, step208177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208178 : Forces 13 101 12 [1,3,0,0,9,8,0,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step300334 : Forces 13 101 13 [1,3,11,0,9,8,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step375515 : Forces 13 101 14 [1,3,11,12,9,8,0,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step375516 : Forces 13 101 14 [1,3,11,12,9,8,13,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step375517 : Forces 13 101 14 [1,3,11,12,9,8,0,6,10,13,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step300335 : Forces 13 101 13 [1,3,11,12,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375516⟩, True.intro⟩, True.intro⟩, step375517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step375518 : Forces 13 101 14 [1,3,11,0,9,8,12,6,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step375519 : Forces 13 101 14 [1,3,11,13,9,8,12,6,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step375520 : Forces 13 101 14 [1,3,11,0,9,8,12,6,10,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300336 : Forces 13 101 13 [1,3,11,0,9,8,12,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step375518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300337 : Forces 13 101 13 [1,3,11,0,9,8,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208179 : Forces 13 101 12 [1,3,11,0,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300335⟩, True.intro⟩, True.intro⟩, step300336⟩, True.intro⟩, True.intro⟩, step300337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300338 : Forces 13 101 13 [1,3,0,11,9,8,0,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300339 : Forces 13 101 13 [1,3,12,11,9,8,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300340 : Forces 13 101 13 [1,3,0,11,9,8,12,6,10,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step300341 : Forces 13 101 13 [1,3,0,11,9,8,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step208180 : Forces 13 101 12 [1,3,0,11,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300340⟩, True.intro⟩, True.intro⟩, step300341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208181 : Forces 13 101 12 [1,3,0,0,9,8,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step208182 : Forces 13 101 12 [1,3,0,0,9,8,0,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132092 : Forces 13 101 11 [1,3,0,0,9,8,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208179⟩, step208180⟩, True.intro⟩, True.intro⟩, step208181⟩, True.intro⟩, True.intro⟩, step208182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132093 : Forces 13 101 11 [1,3,0,0,9,8,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72645 : Forces 13 101 10 [1,3,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132089⟩, step132090⟩, True.intro⟩, True.intro⟩, step132091⟩, True.intro⟩, step132092⟩, step132093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132094 : Forces 13 101 11 [1,3,0,0,0,8,9,6,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step132095 : Forces 13 101 11 [1,3,10,0,0,8,9,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x152529162108)] ?_
  decide +kernel

theorem step208183 : Forces 13 101 12 [1,3,0,10,0,8,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step208184 : Forces 13 101 12 [1,3,11,10,0,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step300342 : Forces 13 101 13 [1,3,0,10,11,8,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300343 : Forces 13 101 13 [1,3,12,10,11,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step375521 : Forces 13 101 14 [1,3,0,10,11,8,9,6,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375522 : Forces 13 101 14 [1,3,13,10,11,8,9,6,12,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375523 : Forces 13 101 14 [1,3,0,10,11,8,9,6,12,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step300344 : Forces 13 101 13 [1,3,0,10,11,8,9,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step375521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300345 : Forces 13 101 13 [1,3,0,10,11,8,9,6,0,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208185 : Forces 13 101 12 [1,3,0,10,11,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300344⟩, step300345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208186 : Forces 13 101 12 [1,3,0,10,0,8,9,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step300346 : Forces 13 101 13 [1,3,0,10,0,8,9,6,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step300347 : Forces 13 101 13 [1,3,12,10,0,8,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step375524 : Forces 13 101 14 [1,3,0,10,12,8,9,6,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step375525 : Forces 13 101 14 [1,3,13,10,12,8,9,6,0,11,5,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step375526 : Forces 13 101 14 [1,3,0,10,12,8,9,6,13,11,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step300348 : Forces 13 101 13 [1,3,0,10,12,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step375524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300349 : Forces 13 101 13 [1,3,0,10,0,8,9,6,12,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step208187 : Forces 13 101 12 [1,3,0,10,0,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step300346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300347⟩, True.intro⟩, step300348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132096 : Forces 13 101 11 [1,3,0,10,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208184⟩, True.intro⟩, step208185⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208186⟩, step208187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208188 : Forces 13 101 12 [1,3,0,0,10,8,9,6,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step208189 : Forces 13 101 12 [1,3,11,0,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step300350 : Forces 13 101 13 [1,3,0,11,10,8,9,6,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step300351 : Forces 13 101 13 [1,3,12,11,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step300352 : Forces 13 101 13 [1,3,0,11,10,8,9,6,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step300353 : Forces 13 101 13 [1,3,0,11,10,8,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208190 : Forces 13 101 12 [1,3,0,11,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step300350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300352⟩, step300353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208191 : Forces 13 101 12 [1,3,0,0,10,8,9,6,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step208192 : Forces 13 101 12 [1,3,0,0,10,8,9,6,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132097 : Forces 13 101 11 [1,3,0,0,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step208188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208189⟩, step208190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208191⟩, step208192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208193 : Forces 13 101 12 [1,3,0,0,0,8,9,6,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208194 : Forces 13 101 12 [1,3,11,0,0,8,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step300354 : Forces 13 101 13 [1,3,0,11,0,8,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300355 : Forces 13 101 13 [1,3,12,11,0,8,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300356 : Forces 13 101 13 [1,3,0,11,12,8,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step300357 : Forces 13 101 13 [1,3,0,11,0,8,9,6,10,12,5,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step208195 : Forces 13 101 12 [1,3,0,11,0,8,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300355⟩, True.intro⟩, step300356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300358 : Forces 13 101 13 [1,3,0,0,11,8,9,6,10,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300359 : Forces 13 101 13 [1,3,12,0,11,8,9,6,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step300360 : Forces 13 101 13 [1,3,0,12,11,8,9,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step300361 : Forces 13 101 13 [1,3,0,0,11,8,9,6,10,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208196 : Forces 13 101 12 [1,3,0,0,11,8,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step300358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300359⟩, step300360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208197 : Forces 13 101 12 [1,3,0,0,0,8,9,6,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step132098 : Forces 13 101 11 [1,3,0,0,0,8,9,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step208193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208194⟩, step208195⟩, step208196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132099 : Forces 13 101 11 [1,3,0,0,0,8,9,6,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72646 : Forces 13 101 10 [1,3,0,0,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step132094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132095⟩, step132096⟩, step132097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132098⟩, step132099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132100 : Forces 13 101 11 [1,3,0,0,0,8,0,6,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step208198 : Forces 13 101 12 [1,3,10,0,0,8,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step300362 : Forces 13 101 13 [1,3,10,11,0,8,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446286 : Forces 13 101 17 [1,3,10,11,12,8,0,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446287 : Forces 13 101 17 [1,3,10,11,12,8,16,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446288 : Forces 13 101 17 [1,3,10,11,12,8,0,6,9,16,5,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step437817 : Forces 13 101 16 [1,3,10,11,12,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446287⟩, True.intro⟩, True.intro⟩, step446288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417153 : Forces 13 101 15 [1,3,10,11,12,8,0,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437817
  decide +kernel

theorem step375527 : Forces 13 101 14 [1,3,10,11,12,8,0,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417153
  decide +kernel

theorem step300363 : Forces 13 101 13 [1,3,10,11,12,8,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375527
  decide +kernel

theorem step446289 : Forces 13 101 17 [1,3,10,11,0,8,12,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step446290 : Forces 13 101 17 [1,3,10,11,16,8,12,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step446291 : Forces 13 101 17 [1,3,10,11,0,8,12,6,9,16,5,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step437818 : Forces 13 101 16 [1,3,10,11,0,8,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417154 : Forces 13 101 15 [1,3,10,11,0,8,12,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437818
  decide +kernel

theorem step375528 : Forces 13 101 14 [1,3,10,11,0,8,12,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417154
  decide +kernel

theorem step300364 : Forces 13 101 13 [1,3,10,11,0,8,12,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375528
  decide +kernel

theorem step300365 : Forces 13 101 13 [1,3,10,11,0,8,0,6,9,12,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step208199 : Forces 13 101 12 [1,3,10,11,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300363⟩, True.intro⟩, step300364⟩, True.intro⟩, True.intro⟩, step300365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300366 : Forces 13 101 13 [1,3,10,0,11,8,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step446292 : Forces 13 101 17 [1,3,10,12,11,8,0,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446293 : Forces 13 101 17 [1,3,10,12,11,8,16,6,9,0,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step446294 : Forces 13 101 17 [1,3,10,12,11,8,0,6,9,16,5,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step437819 : Forces 13 101 16 [1,3,10,12,11,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446293⟩, True.intro⟩, True.intro⟩, step446294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417155 : Forces 13 101 15 [1,3,10,12,11,8,0,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437819
  decide +kernel

theorem step375529 : Forces 13 101 14 [1,3,10,12,11,8,0,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417155
  decide +kernel

theorem step300367 : Forces 13 101 13 [1,3,10,12,11,8,0,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375529
  decide +kernel

theorem step446295 : Forces 13 101 17 [1,3,10,0,11,8,12,6,9,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446296 : Forces 13 101 17 [1,3,10,16,11,8,12,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step446297 : Forces 13 101 17 [1,3,10,0,11,8,12,6,9,16,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step437820 : Forces 13 101 16 [1,3,10,0,11,8,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step446295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417156 : Forces 13 101 15 [1,3,10,0,11,8,12,6,9,0,5,2] [] Required := by
  refine advance 7 9 ?_ step437820
  decide +kernel

theorem step375530 : Forces 13 101 14 [1,3,10,0,11,8,12,6,9,0,5,2] [] Required := by
  refine advance 0 3 ?_ step417156
  decide +kernel

theorem step300368 : Forces 13 101 13 [1,3,10,0,11,8,12,6,9,0,5,2] [] Required := by
  refine advance 1 3 ?_ step375530
  decide +kernel

theorem step300369 : Forces 13 101 13 [1,3,10,0,11,8,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208200 : Forces 13 101 12 [1,3,10,0,11,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step300367⟩, True.intro⟩, True.intro⟩, step300368⟩, True.intro⟩, True.intro⟩, step300369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208201 : Forces 13 101 12 [1,3,10,0,0,8,11,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step208202 : Forces 13 101 12 [1,3,10,0,0,8,0,6,9,11,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step132101 : Forces 13 101 11 [1,3,10,0,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step208199⟩, step208200⟩, True.intro⟩, step208201⟩, True.intro⟩, True.intro⟩, step208202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208203 : Forces 13 101 12 [1,3,0,10,0,8,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step208204 : Forces 13 101 12 [1,3,11,10,0,8,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300370 : Forces 13 101 13 [1,3,0,10,11,8,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300371 : Forces 13 101 13 [1,3,12,10,11,8,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375531 : Forces 13 101 14 [1,3,0,10,11,8,12,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375532 : Forces 13 101 14 [1,3,13,10,11,8,12,6,9,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step375533 : Forces 13 101 14 [1,3,0,10,11,8,12,6,9,13,5,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step300372 : Forces 13 101 13 [1,3,0,10,11,8,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300373 : Forces 13 101 13 [1,3,0,10,11,8,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208205 : Forces 13 101 12 [1,3,0,10,11,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300372⟩, True.intro⟩, True.intro⟩, step300373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300374 : Forces 13 101 13 [1,3,0,10,0,8,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300375 : Forces 13 101 13 [1,3,12,10,0,8,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375534 : Forces 13 101 14 [1,3,0,10,12,8,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375535 : Forces 13 101 14 [1,3,13,10,12,8,11,6,9,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step375536 : Forces 13 101 14 [1,3,0,10,12,8,11,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300376 : Forces 13 101 13 [1,3,0,10,12,8,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300377 : Forces 13 101 13 [1,3,0,10,0,8,11,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208206 : Forces 13 101 12 [1,3,0,10,0,8,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300375⟩, True.intro⟩, step300376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300378 : Forces 13 101 13 [1,3,0,10,0,8,0,6,9,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step300379 : Forces 13 101 13 [1,3,12,10,0,8,0,6,9,11,5,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step300380 : Forces 13 101 13 [1,3,0,10,12,8,0,6,9,11,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step300381 : Forces 13 101 13 [1,3,0,10,0,8,12,6,9,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step208207 : Forces 13 101 12 [1,3,0,10,0,8,0,6,9,11,5,2] [] Required := by
  refine splitGap ?_ step300378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300379⟩, True.intro⟩, step300380⟩, True.intro⟩, step300381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132102 : Forces 13 101 11 [1,3,0,10,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208204⟩, True.intro⟩, step208205⟩, True.intro⟩, step208206⟩, True.intro⟩, True.intro⟩, step208207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208208 : Forces 13 101 12 [1,3,0,0,10,8,0,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step208209 : Forces 13 101 12 [1,3,11,0,10,8,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300382 : Forces 13 101 13 [1,3,0,11,10,8,0,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step300383 : Forces 13 101 13 [1,3,12,11,10,8,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step300384 : Forces 13 101 13 [1,3,0,11,10,8,12,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step300385 : Forces 13 101 13 [1,3,0,11,10,8,0,6,9,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step208210 : Forces 13 101 12 [1,3,0,11,10,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300383⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300384⟩, True.intro⟩, True.intro⟩, step300385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300386 : Forces 13 101 13 [1,3,0,0,10,8,11,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300387 : Forces 13 101 13 [1,3,12,0,10,8,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375537 : Forces 13 101 14 [1,3,0,12,10,8,11,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375538 : Forces 13 101 14 [1,3,13,12,10,8,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step375539 : Forces 13 101 14 [1,3,0,12,10,8,11,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step300388 : Forces 13 101 13 [1,3,0,12,10,8,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300389 : Forces 13 101 13 [1,3,0,0,10,8,11,6,9,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step208211 : Forces 13 101 12 [1,3,0,0,10,8,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300387⟩, step300388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208212 : Forces 13 101 12 [1,3,0,0,10,8,0,6,9,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step132103 : Forces 13 101 11 [1,3,0,0,10,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208209⟩, step208210⟩, True.intro⟩, True.intro⟩, step208211⟩, True.intro⟩, True.intro⟩, step208212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208213 : Forces 13 101 12 [1,3,0,0,0,8,10,6,9,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step208214 : Forces 13 101 12 [1,3,11,0,0,8,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step300390 : Forces 13 101 13 [1,3,0,11,0,8,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step300391 : Forces 13 101 13 [1,3,12,11,0,8,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375540 : Forces 13 101 14 [1,3,0,11,12,8,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375541 : Forces 13 101 14 [1,3,13,11,12,8,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step375542 : Forces 13 101 14 [1,3,0,11,12,8,10,6,9,13,5,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step300392 : Forces 13 101 13 [1,3,0,11,12,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300393 : Forces 13 101 13 [1,3,0,11,0,8,10,6,9,12,5,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step208215 : Forces 13 101 12 [1,3,0,11,0,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300391⟩, True.intro⟩, step300392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300394 : Forces 13 101 13 [1,3,0,0,11,8,10,6,9,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step300395 : Forces 13 101 13 [1,3,12,0,11,8,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step375543 : Forces 13 101 14 [1,3,0,12,11,8,10,6,9,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step375544 : Forces 13 101 14 [1,3,13,12,11,8,10,6,9,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step375545 : Forces 13 101 14 [1,3,0,12,11,8,10,6,9,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step300396 : Forces 13 101 13 [1,3,0,12,11,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step375543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step375544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step375545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step300397 : Forces 13 101 13 [1,3,0,0,11,8,10,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step208216 : Forces 13 101 12 [1,3,0,0,11,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step300394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step300395⟩, step300396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step300397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208217 : Forces 13 101 12 [1,3,0,0,0,8,10,6,9,11,5,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step132104 : Forces 13 101 11 [1,3,0,0,0,8,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step208213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step208214⟩, step208215⟩, step208216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132105 : Forces 13 101 11 [1,3,0,0,0,8,0,6,9,10,5,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step72647 : Forces 13 101 10 [1,3,0,0,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step132100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132101⟩, step132102⟩, step132103⟩, True.intro⟩, step132104⟩, True.intro⟩, True.intro⟩, step132105⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
