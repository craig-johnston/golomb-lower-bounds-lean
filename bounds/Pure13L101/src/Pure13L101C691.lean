import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step120328 : Forces 13 101 11 [1,6,0,0,0,4,0,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step120329 : Forces 13 101 11 [1,6,10,0,0,4,0,9,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step191694 : Forces 13 101 12 [1,6,0,10,0,4,0,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step191695 : Forces 13 101 12 [1,6,11,10,0,4,0,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step279670 : Forces 13 101 13 [1,6,0,10,11,4,0,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363474 : Forces 13 101 14 [1,6,12,10,11,4,0,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step363475 : Forces 13 101 14 [1,6,12,10,11,4,13,9,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step363476 : Forces 13 101 14 [1,6,12,10,11,4,0,9,8,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279671 : Forces 13 101 13 [1,6,12,10,11,4,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step363474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363475⟩, True.intro⟩, True.intro⟩, step363476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279672 : Forces 13 101 13 [1,6,0,10,11,4,12,9,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step279673 : Forces 13 101 13 [1,6,0,10,11,4,0,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191696 : Forces 13 101 12 [1,6,0,10,11,4,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step279670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279672⟩, True.intro⟩, True.intro⟩, step279673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279674 : Forces 13 101 13 [1,6,0,10,0,4,11,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279675 : Forces 13 101 13 [1,6,12,10,0,4,11,9,8,0,2,3] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step363477 : Forces 13 101 14 [1,6,0,10,12,4,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363478 : Forces 13 101 14 [1,6,13,10,12,4,11,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step363479 : Forces 13 101 14 [1,6,0,10,12,4,11,9,8,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279676 : Forces 13 101 13 [1,6,0,10,12,4,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step363477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279677 : Forces 13 101 13 [1,6,0,10,0,4,11,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191697 : Forces 13 101 12 [1,6,0,10,0,4,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step279674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279675⟩, True.intro⟩, step279676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191698 : Forces 13 101 12 [1,6,0,10,0,4,0,9,8,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120330 : Forces 13 101 11 [1,6,0,10,0,4,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step191694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191695⟩, True.intro⟩, step191696⟩, True.intro⟩, step191697⟩, True.intro⟩, True.intro⟩, step191698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191699 : Forces 13 101 12 [1,6,0,0,10,4,0,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step191700 : Forces 13 101 12 [1,6,11,0,10,4,0,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step279678 : Forces 13 101 13 [1,6,0,11,10,4,0,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363480 : Forces 13 101 14 [1,6,12,11,10,4,0,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step363481 : Forces 13 101 14 [1,6,12,11,10,4,13,9,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step363482 : Forces 13 101 14 [1,6,12,11,10,4,0,9,8,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279679 : Forces 13 101 13 [1,6,12,11,10,4,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step363480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363481⟩, True.intro⟩, True.intro⟩, step363482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279680 : Forces 13 101 13 [1,6,0,11,10,4,12,9,8,0,2,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step279681 : Forces 13 101 13 [1,6,0,11,10,4,0,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191701 : Forces 13 101 12 [1,6,0,11,10,4,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step279678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279680⟩, True.intro⟩, True.intro⟩, step279681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279682 : Forces 13 101 13 [1,6,0,0,10,4,11,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363483 : Forces 13 101 14 [1,6,12,0,10,4,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363484 : Forces 13 101 14 [1,6,12,13,10,4,11,9,8,0,2,3] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step363485 : Forces 13 101 14 [1,6,12,0,10,4,11,9,8,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279683 : Forces 13 101 13 [1,6,12,0,10,4,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step363483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363486 : Forces 13 101 14 [1,6,0,12,10,4,11,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363487 : Forces 13 101 14 [1,6,13,12,10,4,11,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step363488 : Forces 13 101 14 [1,6,0,12,10,4,11,9,8,13,2,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step279684 : Forces 13 101 13 [1,6,0,12,10,4,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step363486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279685 : Forces 13 101 13 [1,6,0,0,10,4,11,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191702 : Forces 13 101 12 [1,6,0,0,10,4,11,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step279682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279683⟩, step279684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191703 : Forces 13 101 12 [1,6,0,0,10,4,0,9,8,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step120331 : Forces 13 101 11 [1,6,0,0,10,4,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step191699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191700⟩, step191701⟩, True.intro⟩, True.intro⟩, step191702⟩, True.intro⟩, True.intro⟩, step191703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191704 : Forces 13 101 12 [1,6,0,0,0,4,10,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step191705 : Forces 13 101 12 [1,6,11,0,0,4,10,9,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step279686 : Forces 13 101 13 [1,6,0,11,0,4,10,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step279687 : Forces 13 101 13 [1,6,12,11,0,4,10,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step279688 : Forces 13 101 13 [1,6,0,11,12,4,10,9,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step279689 : Forces 13 101 13 [1,6,0,11,0,4,10,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191706 : Forces 13 101 12 [1,6,0,11,0,4,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step279686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279687⟩, True.intro⟩, step279688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279690 : Forces 13 101 13 [1,6,0,0,11,4,10,9,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279691 : Forces 13 101 13 [1,6,12,0,11,4,10,9,8,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step279692 : Forces 13 101 13 [1,6,0,12,11,4,10,9,8,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step279693 : Forces 13 101 13 [1,6,0,0,11,4,10,9,8,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191707 : Forces 13 101 12 [1,6,0,0,11,4,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step279690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279691⟩, step279692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191708 : Forces 13 101 12 [1,6,0,0,0,4,10,9,8,11,2,3] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step120332 : Forces 13 101 11 [1,6,0,0,0,4,10,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step191704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191705⟩, step191706⟩, step191707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120333 : Forces 13 101 11 [1,6,0,0,0,4,0,9,8,10,2,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step65375 : Forces 13 101 10 [1,6,0,0,0,4,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step120328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120329⟩, step120330⟩, step120331⟩, True.intro⟩, step120332⟩, True.intro⟩, True.intro⟩, step120333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65376 : Forces 13 101 10 [1,6,0,0,0,4,0,0,8,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step30874 : Forces 13 101 9 [1,6,0,0,0,4,0,0,0,8,2,3] [] Required := by
  refine priced 1 [(1,p 0x1344739c59218c6)] ?_
  decide +kernel

theorem step14104 : Forces 13 101 8 [1,0,6,0,0,4,0,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step65377 : Forces 13 101 10 [1,7,6,0,0,4,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step65378 : Forces 13 101 10 [1,7,6,9,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step65379 : Forces 13 101 10 [1,7,6,0,9,4,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step65380 : Forces 13 101 10 [1,7,6,0,0,4,9,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step120334 : Forces 13 101 11 [1,7,6,0,0,4,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step191709 : Forces 13 101 12 [1,7,6,10,0,4,0,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191710 : Forces 13 101 12 [1,7,6,10,11,4,0,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step191711 : Forces 13 101 12 [1,7,6,10,0,4,11,9,0,0,2,3] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step279694 : Forces 13 101 13 [1,7,6,10,0,4,0,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279695 : Forces 13 101 13 [1,7,6,10,12,4,0,9,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279696 : Forces 13 101 13 [1,7,6,10,0,4,12,9,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step279697 : Forces 13 101 13 [1,7,6,10,0,4,0,9,11,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step191712 : Forces 13 101 12 [1,7,6,10,0,4,0,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step279694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279695⟩, True.intro⟩, step279696⟩, True.intro⟩, True.intro⟩, step279697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191713 : Forces 13 101 12 [1,7,6,10,0,4,0,9,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120335 : Forces 13 101 11 [1,7,6,10,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step191709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191710⟩, True.intro⟩, step191711⟩, True.intro⟩, step191712⟩, step191713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120336 : Forces 13 101 11 [1,7,6,0,10,4,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step120337 : Forces 13 101 11 [1,7,6,0,0,4,10,9,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step191714 : Forces 13 101 12 [1,7,6,0,0,4,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step279698 : Forces 13 101 13 [1,7,6,11,0,4,0,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279699 : Forces 13 101 13 [1,7,6,11,12,4,0,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step279700 : Forces 13 101 13 [1,7,6,11,0,4,12,9,10,0,2,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step279701 : Forces 13 101 13 [1,7,6,11,0,4,0,9,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191715 : Forces 13 101 12 [1,7,6,11,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step279698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279699⟩, True.intro⟩, step279700⟩, True.intro⟩, True.intro⟩, step279701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279702 : Forces 13 101 13 [1,7,6,0,11,4,0,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279703 : Forces 13 101 13 [1,7,6,12,11,4,0,9,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step449536 : Forces 13 101 18 [1,7,6,0,11,4,12,9,10,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449537 : Forces 13 101 18 [1,7,6,17,11,4,12,9,10,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step449538 : Forces 13 101 18 [1,7,6,0,11,4,12,9,10,17,2,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step445651 : Forces 13 101 17 [1,7,6,0,11,4,12,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step449536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435501 : Forces 13 101 16 [1,7,6,0,11,4,12,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step445651
  decide +kernel

theorem step411363 : Forces 13 101 15 [1,7,6,0,11,4,12,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step435501
  decide +kernel

theorem step363489 : Forces 13 101 14 [1,7,6,0,11,4,12,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step411363
  decide +kernel

theorem step279704 : Forces 13 101 13 [1,7,6,0,11,4,12,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step363489
  decide +kernel

theorem step279705 : Forces 13 101 13 [1,7,6,0,11,4,0,9,10,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step191716 : Forces 13 101 12 [1,7,6,0,11,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step279702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279703⟩, True.intro⟩, True.intro⟩, step279704⟩, True.intro⟩, True.intro⟩, step279705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279706 : Forces 13 101 13 [1,7,6,0,0,4,11,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step445652 : Forces 13 101 17 [1,7,6,12,0,4,11,9,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step445653 : Forces 13 101 17 [1,7,6,12,16,4,11,9,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step445654 : Forces 13 101 17 [1,7,6,12,0,4,11,9,10,16,2,3] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step435502 : Forces 13 101 16 [1,7,6,12,0,4,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step445652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411364 : Forces 13 101 15 [1,7,6,12,0,4,11,9,10,0,2,3] [] Required := by
  refine advance 5 7 ?_ step435502
  decide +kernel

theorem step363490 : Forces 13 101 14 [1,7,6,12,0,4,11,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step411364
  decide +kernel

theorem step279707 : Forces 13 101 13 [1,7,6,12,0,4,11,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step363490
  decide +kernel

theorem step279708 : Forces 13 101 13 [1,7,6,0,12,4,11,9,10,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step279709 : Forces 13 101 13 [1,7,6,0,0,4,11,9,10,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step191717 : Forces 13 101 12 [1,7,6,0,0,4,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step279706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279707⟩, step279708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191718 : Forces 13 101 12 [1,7,6,0,0,4,0,9,10,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step120338 : Forces 13 101 11 [1,7,6,0,0,4,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step191714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191715⟩, step191716⟩, True.intro⟩, step191717⟩, True.intro⟩, True.intro⟩, step191718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120339 : Forces 13 101 11 [1,7,6,0,0,4,0,9,0,10,2,3] [] Required := by
  refine priced 10000 [(909,p 0xc98941120e61e68841842082102),(2727,p 0x12948f1ce61a2108),(1819,p 0x2108)] ?_
  decide +kernel

theorem step65381 : Forces 13 101 10 [1,7,6,0,0,4,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120335⟩, step120336⟩, True.intro⟩, step120337⟩, True.intro⟩, step120338⟩, step120339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120340 : Forces 13 101 11 [1,7,6,0,0,4,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step191719 : Forces 13 101 12 [1,7,6,10,0,4,0,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191720 : Forces 13 101 12 [1,7,6,10,11,4,0,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step279710 : Forces 13 101 13 [1,7,6,10,0,4,11,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step279711 : Forces 13 101 13 [1,7,6,10,12,4,11,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279712 : Forces 13 101 13 [1,7,6,10,0,4,11,12,9,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step279713 : Forces 13 101 13 [1,7,6,10,0,4,11,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step191721 : Forces 13 101 12 [1,7,6,10,0,4,11,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step279710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279711⟩, True.intro⟩, True.intro⟩, step279712⟩, True.intro⟩, step279713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279714 : Forces 13 101 13 [1,7,6,10,0,4,0,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279715 : Forces 13 101 13 [1,7,6,10,12,4,0,11,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279716 : Forces 13 101 13 [1,7,6,10,0,4,12,11,9,0,2,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step279717 : Forces 13 101 13 [1,7,6,10,0,4,0,11,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step191722 : Forces 13 101 12 [1,7,6,10,0,4,0,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step279714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279715⟩, True.intro⟩, step279716⟩, True.intro⟩, True.intro⟩, step279717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191723 : Forces 13 101 12 [1,7,6,10,0,4,0,0,9,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120341 : Forces 13 101 11 [1,7,6,10,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step191719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191720⟩, True.intro⟩, step191721⟩, step191722⟩, True.intro⟩, step191723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120342 : Forces 13 101 11 [1,7,6,0,10,4,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step120343 : Forces 13 101 11 [1,7,6,0,0,4,10,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step191724 : Forces 13 101 12 [1,7,6,0,0,4,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step279718 : Forces 13 101 13 [1,7,6,11,0,4,0,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279719 : Forces 13 101 13 [1,7,6,11,12,4,0,10,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step435503 : Forces 13 101 16 [1,7,6,11,0,4,12,10,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step435504 : Forces 13 101 16 [1,7,6,11,15,4,12,10,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step435505 : Forces 13 101 16 [1,7,6,11,0,4,12,10,9,15,2,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step411365 : Forces 13 101 15 [1,7,6,11,0,4,12,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step435503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363491 : Forces 13 101 14 [1,7,6,11,0,4,12,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step411365
  decide +kernel

theorem step279720 : Forces 13 101 13 [1,7,6,11,0,4,12,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step363491
  decide +kernel

theorem step279721 : Forces 13 101 13 [1,7,6,11,0,4,0,10,9,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step191725 : Forces 13 101 12 [1,7,6,11,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step279718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279719⟩, True.intro⟩, step279720⟩, True.intro⟩, True.intro⟩, step279721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279722 : Forces 13 101 13 [1,7,6,0,11,4,0,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279723 : Forces 13 101 13 [1,7,6,12,11,4,0,10,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step449539 : Forces 13 101 18 [1,7,6,0,11,4,12,10,9,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449540 : Forces 13 101 18 [1,7,6,17,11,4,12,10,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step449541 : Forces 13 101 18 [1,7,6,0,11,4,12,10,9,17,2,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step445655 : Forces 13 101 17 [1,7,6,0,11,4,12,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step449539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435506 : Forces 13 101 16 [1,7,6,0,11,4,12,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step445655
  decide +kernel

theorem step411366 : Forces 13 101 15 [1,7,6,0,11,4,12,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step435506
  decide +kernel

theorem step363492 : Forces 13 101 14 [1,7,6,0,11,4,12,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step411366
  decide +kernel

theorem step279724 : Forces 13 101 13 [1,7,6,0,11,4,12,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step363492
  decide +kernel

theorem step279725 : Forces 13 101 13 [1,7,6,0,11,4,0,10,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step191726 : Forces 13 101 12 [1,7,6,0,11,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step279722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279723⟩, True.intro⟩, True.intro⟩, step279724⟩, True.intro⟩, True.intro⟩, step279725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279726 : Forces 13 101 13 [1,7,6,0,0,4,11,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step279727 : Forces 13 101 13 [1,7,6,12,0,4,11,10,9,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step449542 : Forces 13 101 18 [1,7,6,0,12,4,11,10,9,0,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449543 : Forces 13 101 18 [1,7,6,17,12,4,11,10,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step449544 : Forces 13 101 18 [1,7,6,0,12,4,11,10,9,17,2,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step445656 : Forces 13 101 17 [1,7,6,0,12,4,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step449542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435507 : Forces 13 101 16 [1,7,6,0,12,4,11,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step445656
  decide +kernel

theorem step411367 : Forces 13 101 15 [1,7,6,0,12,4,11,10,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step435507
  decide +kernel

theorem step363493 : Forces 13 101 14 [1,7,6,0,12,4,11,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step411367
  decide +kernel

theorem step279728 : Forces 13 101 13 [1,7,6,0,12,4,11,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step363493
  decide +kernel

theorem step279729 : Forces 13 101 13 [1,7,6,0,0,4,11,10,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step191727 : Forces 13 101 12 [1,7,6,0,0,4,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step279726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279727⟩, step279728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191728 : Forces 13 101 12 [1,7,6,0,0,4,0,10,9,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step120344 : Forces 13 101 11 [1,7,6,0,0,4,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step191724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191725⟩, step191726⟩, True.intro⟩, step191727⟩, True.intro⟩, True.intro⟩, step191728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120345 : Forces 13 101 11 [1,7,6,0,0,4,0,0,9,10,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x4d11ce61a58841842082102),(1666,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step65382 : Forces 13 101 10 [1,7,6,0,0,4,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step120340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120341⟩, step120342⟩, True.intro⟩, step120343⟩, step120344⟩, True.intro⟩, step120345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65383 : Forces 13 101 10 [1,7,6,0,0,4,0,0,0,9,2,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step30875 : Forces 13 101 9 [1,7,6,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65378⟩, step65379⟩, True.intro⟩, step65380⟩, step65381⟩, step65382⟩, step65383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14105 : Forces 13 101 8 [1,7,6,0,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30875
  decide +kernel

theorem step30876 : Forces 13 101 9 [1,0,6,7,0,4,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step30877 : Forces 13 101 9 [1,8,6,7,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step30878 : Forces 13 101 9 [1,0,6,7,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step65384 : Forces 13 101 10 [1,0,6,7,0,4,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step65385 : Forces 13 101 10 [1,9,6,7,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x6594c941c420c3c62902946),(715,p 0x32ba64a0e21061e3148),(714,p 0x194d321071a2948),(714,p 0x264210)] ?_
  decide +kernel

theorem step65386 : Forces 13 101 10 [1,0,6,7,9,4,8,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step120346 : Forces 13 101 11 [1,0,6,7,0,4,8,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step120347 : Forces 13 101 11 [1,10,6,7,0,4,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step120348 : Forces 13 101 11 [1,0,6,7,10,4,8,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step120349 : Forces 13 101 11 [1,0,6,7,0,4,8,9,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step120350 : Forces 13 101 11 [1,0,6,7,0,4,8,9,0,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65387 : Forces 13 101 10 [1,0,6,7,0,4,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step120346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120347⟩, True.intro⟩, True.intro⟩, step120348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120349⟩, step120350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65388 : Forces 13 101 10 [1,0,6,7,0,4,8,0,9,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step65389 : Forces 13 101 10 [1,0,6,7,0,4,8,0,0,9,2,3] [] Required := by
  refine priced 8 [(1,p 0xcaa4a0e21061e314818a3122082),(1,p 0x9a2420e14a50a1082)] ?_
  decide +kernel

theorem step30879 : Forces 13 101 9 [1,0,6,7,0,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65385⟩, True.intro⟩, True.intro⟩, step65386⟩, True.intro⟩, True.intro⟩, step65387⟩, step65388⟩, step65389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65390 : Forces 13 101 10 [1,0,6,7,0,4,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step65391 : Forces 13 101 10 [1,9,6,7,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148),(1,p 0x4a52)] ?_
  decide +kernel

theorem step65392 : Forces 13 101 10 [1,0,6,7,9,4,0,8,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step65393 : Forces 13 101 10 [1,0,6,7,0,4,9,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step65394 : Forces 13 101 10 [1,0,6,7,0,4,0,8,9,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x19314916a41324e61e314818a3122082),(715,p 0xc98a49324e61e314818a3122082)] ?_
  decide +kernel

theorem step120351 : Forces 13 101 11 [1,0,6,7,0,4,0,8,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step120352 : Forces 13 101 11 [1,10,6,7,0,4,0,8,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step120353 : Forces 13 101 11 [1,0,6,7,10,4,0,8,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step120354 : Forces 13 101 11 [1,0,6,7,0,4,10,8,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120355 : Forces 13 101 11 [1,0,6,7,0,4,0,8,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step65395 : Forces 13 101 10 [1,0,6,7,0,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step120351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120352⟩, True.intro⟩, True.intro⟩, step120353⟩, True.intro⟩, step120354⟩, True.intro⟩, step120355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30880 : Forces 13 101 9 [1,0,6,7,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65391⟩, True.intro⟩, True.intro⟩, step65392⟩, True.intro⟩, step65393⟩, True.intro⟩, step65394⟩, step65395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30881 : Forces 13 101 9 [1,0,6,7,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x3262925d324e61e314818a3122082),(1,p 0x3262924d324e61e314818a3122082),(1,p 0x3262924d320e61e314814a3122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step30882 : Forces 13 101 9 [1,0,6,7,0,4,0,0,0,8,2,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step14106 : Forces 13 101 8 [1,0,6,7,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30877⟩, True.intro⟩, True.intro⟩, step30878⟩, True.intro⟩, step30879⟩, step30880⟩, step30881⟩, step30882⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
