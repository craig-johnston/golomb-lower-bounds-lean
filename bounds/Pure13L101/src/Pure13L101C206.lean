import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24699 : Forces 13 101 9 [1,2,0,0,0,0,0,7,6,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step24700 : Forces 13 101 9 [1,2,8,0,0,0,0,7,6,0,5,4] [] Required := by
  refine priced 2 [(1,p 0xa52889a5922106),(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step106965 : Forces 13 101 11 [1,2,0,8,0,0,0,7,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step106966 : Forces 13 101 11 [1,2,10,8,0,0,0,7,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step173554 : Forces 13 101 12 [1,2,0,8,10,0,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173555 : Forces 13 101 12 [1,2,11,8,10,0,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261682 : Forces 13 101 13 [1,2,0,8,10,11,0,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261683 : Forces 13 101 13 [1,2,12,8,10,11,0,7,6,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step405589 : Forces 13 101 15 [1,2,0,8,10,11,12,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405590 : Forces 13 101 15 [1,2,14,8,10,11,12,7,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step405591 : Forces 13 101 15 [1,2,0,8,10,11,12,7,6,14,5,4] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step352618 : Forces 13 101 14 [1,2,0,8,10,11,12,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step405589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261684 : Forces 13 101 13 [1,2,0,8,10,11,12,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352618
  decide +kernel

theorem step261685 : Forces 13 101 13 [1,2,0,8,10,11,0,7,6,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173556 : Forces 13 101 12 [1,2,0,8,10,11,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261684⟩, True.intro⟩, True.intro⟩, step261685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173557 : Forces 13 101 12 [1,2,0,8,10,0,11,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step173558 : Forces 13 101 12 [1,2,0,8,10,0,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step106967 : Forces 13 101 11 [1,2,0,8,10,0,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173555⟩, True.intro⟩, True.intro⟩, step173556⟩, step173557⟩, True.intro⟩, True.intro⟩, step173558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173559 : Forces 13 101 12 [1,2,0,8,0,10,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173560 : Forces 13 101 12 [1,2,11,8,0,10,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261686 : Forces 13 101 13 [1,2,0,8,11,10,0,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261687 : Forces 13 101 13 [1,2,12,8,11,10,0,7,6,0,5,4] [] Required := by
  refine priced 9999 [(1111,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step261688 : Forces 13 101 13 [1,2,0,8,11,10,12,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step261689 : Forces 13 101 13 [1,2,0,8,11,10,0,7,6,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step173561 : Forces 13 101 12 [1,2,0,8,11,10,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261688⟩, True.intro⟩, True.intro⟩, step261689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261690 : Forces 13 101 13 [1,2,0,8,0,10,11,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261691 : Forces 13 101 13 [1,2,12,8,0,10,11,7,6,0,5,4] [] Required := by
  refine priced 5 [(1,p 0x192d491a2948),(2,p 0x294a)] ?_
  decide +kernel

theorem step405592 : Forces 13 101 15 [1,2,0,8,12,10,11,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405593 : Forces 13 101 15 [1,2,14,8,12,10,11,7,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405594 : Forces 13 101 15 [1,2,0,8,12,10,11,7,6,14,5,4] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step352619 : Forces 13 101 14 [1,2,0,8,12,10,11,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step405592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261692 : Forces 13 101 13 [1,2,0,8,12,10,11,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352619
  decide +kernel

theorem step261693 : Forces 13 101 13 [1,2,0,8,0,10,11,7,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173562 : Forces 13 101 12 [1,2,0,8,0,10,11,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261691⟩, True.intro⟩, step261692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173563 : Forces 13 101 12 [1,2,0,8,0,10,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106968 : Forces 13 101 11 [1,2,0,8,0,10,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173560⟩, True.intro⟩, step173561⟩, True.intro⟩, step173562⟩, True.intro⟩, True.intro⟩, step173563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173564 : Forces 13 101 12 [1,2,0,8,0,0,10,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173565 : Forces 13 101 12 [1,2,11,8,0,0,10,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261694 : Forces 13 101 13 [1,2,0,8,11,0,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261695 : Forces 13 101 13 [1,2,12,8,11,0,10,7,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step261696 : Forces 13 101 13 [1,2,0,8,11,12,10,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step261697 : Forces 13 101 13 [1,2,0,8,11,0,10,7,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173566 : Forces 13 101 12 [1,2,0,8,11,0,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261695⟩, True.intro⟩, True.intro⟩, step261696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261698 : Forces 13 101 13 [1,2,0,8,0,11,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261699 : Forces 13 101 13 [1,2,12,8,0,11,10,7,6,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step261700 : Forces 13 101 13 [1,2,0,8,12,11,10,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step261701 : Forces 13 101 13 [1,2,0,8,0,11,10,7,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173567 : Forces 13 101 12 [1,2,0,8,0,11,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261699⟩, True.intro⟩, step261700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173568 : Forces 13 101 12 [1,2,0,8,0,0,10,7,6,11,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step106969 : Forces 13 101 11 [1,2,0,8,0,0,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173565⟩, True.intro⟩, step173566⟩, step173567⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106970 : Forces 13 101 11 [1,2,0,8,0,0,0,7,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step55078 : Forces 13 101 10 [1,2,0,8,0,0,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step106965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106966⟩, True.intro⟩, step106967⟩, step106968⟩, step106969⟩, True.intro⟩, True.intro⟩, step106970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24701 : Forces 13 101 9 [1,2,0,8,0,0,0,7,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55078
  decide +kernel

theorem step106971 : Forces 13 101 11 [1,2,0,0,8,0,0,7,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step106972 : Forces 13 101 11 [1,2,10,0,8,0,0,7,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step173569 : Forces 13 101 12 [1,2,0,10,8,0,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step173570 : Forces 13 101 12 [1,2,11,10,8,0,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261702 : Forces 13 101 13 [1,2,0,10,8,11,0,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261703 : Forces 13 101 13 [1,2,12,10,8,11,0,7,6,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c939841ca)] ?_
  decide +kernel

theorem step261704 : Forces 13 101 13 [1,2,0,10,8,11,12,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step261705 : Forces 13 101 13 [1,2,0,10,8,11,0,7,6,12,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step173571 : Forces 13 101 12 [1,2,0,10,8,11,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261704⟩, True.intro⟩, True.intro⟩, step261705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173572 : Forces 13 101 12 [1,2,0,10,8,0,11,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step173573 : Forces 13 101 12 [1,2,0,10,8,0,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step106973 : Forces 13 101 11 [1,2,0,10,8,0,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173570⟩, True.intro⟩, True.intro⟩, step173571⟩, step173572⟩, True.intro⟩, True.intro⟩, step173573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173574 : Forces 13 101 12 [1,2,0,0,8,10,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173575 : Forces 13 101 12 [1,2,11,0,8,10,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261706 : Forces 13 101 13 [1,2,0,11,8,10,0,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step261707 : Forces 13 101 13 [1,2,12,11,8,10,0,7,6,0,5,4] [] Required := by
  refine priced 9999 [(1111,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step261708 : Forces 13 101 13 [1,2,0,11,8,10,12,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step261709 : Forces 13 101 13 [1,2,0,11,8,10,0,7,6,12,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step173576 : Forces 13 101 12 [1,2,0,11,8,10,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261708⟩, True.intro⟩, True.intro⟩, step261709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173577 : Forces 13 101 12 [1,2,0,0,8,10,11,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step173578 : Forces 13 101 12 [1,2,0,0,8,10,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step106974 : Forces 13 101 11 [1,2,0,0,8,10,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173575⟩, step173576⟩, True.intro⟩, True.intro⟩, step173577⟩, True.intro⟩, True.intro⟩, step173578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173579 : Forces 13 101 12 [1,2,0,0,8,0,10,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173580 : Forces 13 101 12 [1,2,11,0,8,0,10,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261710 : Forces 13 101 13 [1,2,0,11,8,0,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step261711 : Forces 13 101 13 [1,2,12,11,8,0,10,7,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step405595 : Forces 13 101 15 [1,2,0,11,8,12,10,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405596 : Forces 13 101 15 [1,2,14,11,8,12,10,7,6,0,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405597 : Forces 13 101 15 [1,2,0,11,8,12,10,7,6,14,5,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step352620 : Forces 13 101 14 [1,2,0,11,8,12,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step405595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261712 : Forces 13 101 13 [1,2,0,11,8,12,10,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352620
  decide +kernel

theorem step261713 : Forces 13 101 13 [1,2,0,11,8,0,10,7,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173581 : Forces 13 101 12 [1,2,0,11,8,0,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261711⟩, True.intro⟩, True.intro⟩, step261712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261714 : Forces 13 101 13 [1,2,0,0,8,11,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step444661 : Forces 13 101 17 [1,2,12,0,8,11,10,7,6,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444662 : Forces 13 101 17 [1,2,12,16,8,11,10,7,6,0,5,4] [] Required := by
  refine collision 2 4 5 8 28 ?_
  decide +kernel

theorem step444663 : Forces 13 101 17 [1,2,12,0,8,11,10,7,6,16,5,4] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step432838 : Forces 13 101 16 [1,2,12,0,8,11,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step444661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405598 : Forces 13 101 15 [1,2,12,0,8,11,10,7,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step432838
  decide +kernel

theorem step352621 : Forces 13 101 14 [1,2,12,0,8,11,10,7,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step405598
  decide +kernel

theorem step261715 : Forces 13 101 13 [1,2,12,0,8,11,10,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352621
  decide +kernel

theorem step405599 : Forces 13 101 15 [1,2,0,12,8,11,10,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405600 : Forces 13 101 15 [1,2,14,12,8,11,10,7,6,0,5,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step405601 : Forces 13 101 15 [1,2,0,12,8,11,10,7,6,14,5,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step352622 : Forces 13 101 14 [1,2,0,12,8,11,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step405599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261716 : Forces 13 101 13 [1,2,0,12,8,11,10,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352622
  decide +kernel

theorem step261717 : Forces 13 101 13 [1,2,0,0,8,11,10,7,6,12,5,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step173582 : Forces 13 101 12 [1,2,0,0,8,11,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261715⟩, step261716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173583 : Forces 13 101 12 [1,2,0,0,8,0,10,7,6,11,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step106975 : Forces 13 101 11 [1,2,0,0,8,0,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173580⟩, step173581⟩, True.intro⟩, step173582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106976 : Forces 13 101 11 [1,2,0,0,8,0,0,7,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step55079 : Forces 13 101 10 [1,2,0,0,8,0,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step106971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106972⟩, step106973⟩, True.intro⟩, step106974⟩, step106975⟩, True.intro⟩, True.intro⟩, step106976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24702 : Forces 13 101 9 [1,2,0,0,8,0,0,7,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55079
  decide +kernel

theorem step106977 : Forces 13 101 11 [1,2,0,0,0,8,0,7,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step106978 : Forces 13 101 11 [1,2,10,0,0,8,0,7,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step173584 : Forces 13 101 12 [1,2,0,10,0,8,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step173585 : Forces 13 101 12 [1,2,11,10,0,8,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261718 : Forces 13 101 13 [1,2,0,10,11,8,0,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444664 : Forces 13 101 17 [1,2,12,10,11,8,0,7,6,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444665 : Forces 13 101 17 [1,2,12,10,11,8,16,7,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step444666 : Forces 13 101 17 [1,2,12,10,11,8,0,7,6,16,5,4] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step432839 : Forces 13 101 16 [1,2,12,10,11,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step444664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444665⟩, True.intro⟩, True.intro⟩, step444666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405602 : Forces 13 101 15 [1,2,12,10,11,8,0,7,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step432839
  decide +kernel

theorem step352623 : Forces 13 101 14 [1,2,12,10,11,8,0,7,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step405602
  decide +kernel

theorem step261719 : Forces 13 101 13 [1,2,12,10,11,8,0,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352623
  decide +kernel

theorem step261720 : Forces 13 101 13 [1,2,0,10,11,8,12,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step261721 : Forces 13 101 13 [1,2,0,10,11,8,0,7,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173586 : Forces 13 101 12 [1,2,0,10,11,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261720⟩, True.intro⟩, True.intro⟩, step261721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261722 : Forces 13 101 13 [1,2,0,10,0,8,11,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261723 : Forces 13 101 13 [1,2,12,10,0,8,11,7,6,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step405603 : Forces 13 101 15 [1,2,0,10,12,8,11,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405604 : Forces 13 101 15 [1,2,14,10,12,8,11,7,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step405605 : Forces 13 101 15 [1,2,0,10,12,8,11,7,6,14,5,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step352624 : Forces 13 101 14 [1,2,0,10,12,8,11,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step405603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261724 : Forces 13 101 13 [1,2,0,10,12,8,11,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352624
  decide +kernel

theorem step261725 : Forces 13 101 13 [1,2,0,10,0,8,11,7,6,12,5,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step173587 : Forces 13 101 12 [1,2,0,10,0,8,11,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261723⟩, True.intro⟩, step261724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173588 : Forces 13 101 12 [1,2,0,10,0,8,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step106979 : Forces 13 101 11 [1,2,0,10,0,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173585⟩, True.intro⟩, step173586⟩, True.intro⟩, step173587⟩, True.intro⟩, True.intro⟩, step173588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173589 : Forces 13 101 12 [1,2,0,0,10,8,0,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step173590 : Forces 13 101 12 [1,2,11,0,10,8,0,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261726 : Forces 13 101 13 [1,2,0,11,10,8,0,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step444667 : Forces 13 101 17 [1,2,12,11,10,8,0,7,6,0,5,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step444668 : Forces 13 101 17 [1,2,12,11,10,8,16,7,6,0,5,4] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step444669 : Forces 13 101 17 [1,2,12,11,10,8,0,7,6,16,5,4] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step432840 : Forces 13 101 16 [1,2,12,11,10,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step444667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444668⟩, True.intro⟩, True.intro⟩, step444669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405606 : Forces 13 101 15 [1,2,12,11,10,8,0,7,6,0,5,4] [] Required := by
  refine advance 0 3 ?_ step432840
  decide +kernel

theorem step352625 : Forces 13 101 14 [1,2,12,11,10,8,0,7,6,0,5,4] [] Required := by
  refine advance 1 3 ?_ step405606
  decide +kernel

theorem step261727 : Forces 13 101 13 [1,2,12,11,10,8,0,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352625
  decide +kernel

theorem step405607 : Forces 13 101 15 [1,2,0,11,10,8,12,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405608 : Forces 13 101 15 [1,2,14,11,10,8,12,7,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step405609 : Forces 13 101 15 [1,2,0,11,10,8,12,7,6,14,5,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step352626 : Forces 13 101 14 [1,2,0,11,10,8,12,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step405607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261728 : Forces 13 101 13 [1,2,0,11,10,8,12,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352626
  decide +kernel

theorem step261729 : Forces 13 101 13 [1,2,0,11,10,8,0,7,6,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step173591 : Forces 13 101 12 [1,2,0,11,10,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261728⟩, True.intro⟩, True.intro⟩, step261729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173592 : Forces 13 101 12 [1,2,0,0,10,8,11,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step173593 : Forces 13 101 12 [1,2,0,0,10,8,0,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step106980 : Forces 13 101 11 [1,2,0,0,10,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173590⟩, step173591⟩, True.intro⟩, True.intro⟩, step173592⟩, True.intro⟩, True.intro⟩, step173593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173594 : Forces 13 101 12 [1,2,0,0,0,8,10,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173595 : Forces 13 101 12 [1,2,11,0,0,8,10,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261730 : Forces 13 101 13 [1,2,0,11,0,8,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261731 : Forces 13 101 13 [1,2,12,11,0,8,10,7,6,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step261732 : Forces 13 101 13 [1,2,0,11,12,8,10,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step261733 : Forces 13 101 13 [1,2,0,11,0,8,10,7,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173596 : Forces 13 101 12 [1,2,0,11,0,8,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261731⟩, True.intro⟩, step261732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261734 : Forces 13 101 13 [1,2,0,0,11,8,10,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step261735 : Forces 13 101 13 [1,2,12,0,11,8,10,7,6,0,5,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step261736 : Forces 13 101 13 [1,2,0,12,11,8,10,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step261737 : Forces 13 101 13 [1,2,0,0,11,8,10,7,6,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step173597 : Forces 13 101 12 [1,2,0,0,11,8,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261735⟩, step261736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173598 : Forces 13 101 12 [1,2,0,0,0,8,10,7,6,11,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step106981 : Forces 13 101 11 [1,2,0,0,0,8,10,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173595⟩, step173596⟩, step173597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106982 : Forces 13 101 11 [1,2,0,0,0,8,0,7,6,10,5,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step55080 : Forces 13 101 10 [1,2,0,0,0,8,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step106977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106978⟩, step106979⟩, step106980⟩, True.intro⟩, step106981⟩, True.intro⟩, True.intro⟩, step106982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24703 : Forces 13 101 9 [1,2,0,0,0,8,0,7,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55080
  decide +kernel

theorem step106983 : Forces 13 101 11 [1,2,0,0,0,0,8,7,6,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step106984 : Forces 13 101 11 [1,2,10,0,0,0,8,7,6,0,5,4] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step173599 : Forces 13 101 12 [1,2,0,10,0,0,8,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step173600 : Forces 13 101 12 [1,2,11,10,0,0,8,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step173601 : Forces 13 101 12 [1,2,0,10,11,0,8,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step261738 : Forces 13 101 13 [1,2,0,10,0,11,8,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261739 : Forces 13 101 13 [1,2,12,10,0,11,8,7,6,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step405610 : Forces 13 101 15 [1,2,0,10,12,11,8,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405611 : Forces 13 101 15 [1,2,14,10,12,11,8,7,6,0,5,4] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step405612 : Forces 13 101 15 [1,2,0,10,12,11,8,7,6,14,5,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step352627 : Forces 13 101 14 [1,2,0,10,12,11,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step405610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261740 : Forces 13 101 13 [1,2,0,10,12,11,8,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352627
  decide +kernel

theorem step261741 : Forces 13 101 13 [1,2,0,10,0,11,8,7,6,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step173602 : Forces 13 101 12 [1,2,0,10,0,11,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261739⟩, True.intro⟩, step261740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173603 : Forces 13 101 12 [1,2,0,10,0,0,8,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106985 : Forces 13 101 11 [1,2,0,10,0,0,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173600⟩, True.intro⟩, step173601⟩, step173602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173604 : Forces 13 101 12 [1,2,0,0,10,0,8,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step173605 : Forces 13 101 12 [1,2,11,0,10,0,8,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step173606 : Forces 13 101 12 [1,2,0,11,10,0,8,7,6,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step173607 : Forces 13 101 12 [1,2,0,0,10,11,8,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step173608 : Forces 13 101 12 [1,2,0,0,10,0,8,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106986 : Forces 13 101 11 [1,2,0,0,10,0,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173605⟩, step173606⟩, True.intro⟩, step173607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173609 : Forces 13 101 12 [1,2,0,0,0,10,8,7,6,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step173610 : Forces 13 101 12 [1,2,11,0,0,10,8,7,6,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step261742 : Forces 13 101 13 [1,2,0,11,0,10,8,7,6,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step261743 : Forces 13 101 13 [1,2,12,11,0,10,8,7,6,0,5,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step405613 : Forces 13 101 15 [1,2,0,11,12,10,8,7,6,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step405614 : Forces 13 101 15 [1,2,14,11,12,10,8,7,6,0,5,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step405615 : Forces 13 101 15 [1,2,0,11,12,10,8,7,6,14,5,4] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step352628 : Forces 13 101 14 [1,2,0,11,12,10,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step405613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step261744 : Forces 13 101 13 [1,2,0,11,12,10,8,7,6,0,5,4] [] Required := by
  refine advance 7 9 ?_ step352628
  decide +kernel

theorem step261745 : Forces 13 101 13 [1,2,0,11,0,10,8,7,6,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step173611 : Forces 13 101 12 [1,2,0,11,0,10,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step261742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step261743⟩, True.intro⟩, step261744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step261745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173612 : Forces 13 101 12 [1,2,0,0,11,10,8,7,6,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step173613 : Forces 13 101 12 [1,2,0,0,0,10,8,7,6,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step106987 : Forces 13 101 11 [1,2,0,0,0,10,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step173609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173610⟩, step173611⟩, step173612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106988 : Forces 13 101 11 [1,2,0,0,0,0,8,7,6,10,5,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step55081 : Forces 13 101 10 [1,2,0,0,0,0,8,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step106983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106984⟩, step106985⟩, step106986⟩, step106987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step106988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24704 : Forces 13 101 9 [1,2,0,0,0,0,8,7,6,0,5,4] [] Required := by
  refine advance 10 12 ?_ step55081
  decide +kernel

theorem step24705 : Forces 13 101 9 [1,2,0,0,0,0,0,7,6,8,5,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step11083 : Forces 13 101 8 [1,2,0,0,0,0,0,7,6,0,5,4] [] Required := by
  refine splitGap ?_ step24699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24700⟩, step24701⟩, step24702⟩, step24703⟩, step24704⟩, True.intro⟩, True.intro⟩, step24705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11084 : Forces 13 101 8 [1,2,0,0,0,0,0,0,6,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step11085 : Forces 13 101 8 [1,2,0,0,0,0,0,0,0,6,5,4] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f2c518828c2),(1,p 0x6534d13cd24418820c2),(1,p 0x4d344f34b1c318818c2)] ?_
  decide +kernel

theorem step11086 : Forces 13 101 8 [1,2,7,0,0,0,0,0,0,6,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
