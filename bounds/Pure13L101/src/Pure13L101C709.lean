import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31091 : Forces 13 101 9 [1,0,0,0,0,4,0,7,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904c939889e5962882),(1,p 0x3262924c839879a4922082),(1,p 0x629444739869638e1882)] ?_
  decide +kernel

theorem step120823 : Forces 13 101 11 [1,8,0,0,0,4,0,7,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step192498 : Forces 13 101 12 [1,8,10,0,0,4,0,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step280784 : Forces 13 101 13 [1,8,10,11,0,4,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step411732 : Forces 13 101 15 [1,8,10,11,12,4,0,7,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411733 : Forces 13 101 15 [1,8,10,11,12,4,14,7,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step411734 : Forces 13 101 15 [1,8,10,11,12,4,0,7,6,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364207 : Forces 13 101 14 [1,8,10,11,12,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step411732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411733⟩, True.intro⟩, True.intro⟩, step411734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280785 : Forces 13 101 13 [1,8,10,11,12,4,0,7,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364207
  decide +kernel

theorem step280786 : Forces 13 101 13 [1,8,10,11,0,4,12,7,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step280787 : Forces 13 101 13 [1,8,10,11,0,4,0,7,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step192499 : Forces 13 101 12 [1,8,10,11,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280785⟩, True.intro⟩, step280786⟩, True.intro⟩, True.intro⟩, step280787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280788 : Forces 13 101 13 [1,8,10,0,11,4,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step411735 : Forces 13 101 15 [1,8,10,12,11,4,0,7,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411736 : Forces 13 101 15 [1,8,10,12,11,4,14,7,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step411737 : Forces 13 101 15 [1,8,10,12,11,4,0,7,6,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364208 : Forces 13 101 14 [1,8,10,12,11,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step411735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411736⟩, True.intro⟩, True.intro⟩, step411737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280789 : Forces 13 101 13 [1,8,10,12,11,4,0,7,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364208
  decide +kernel

theorem step280790 : Forces 13 101 13 [1,8,10,0,11,4,12,7,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step280791 : Forces 13 101 13 [1,8,10,0,11,4,0,7,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step192500 : Forces 13 101 12 [1,8,10,0,11,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280789⟩, True.intro⟩, True.intro⟩, step280790⟩, True.intro⟩, True.intro⟩, step280791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192501 : Forces 13 101 12 [1,8,10,0,0,4,11,7,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step192502 : Forces 13 101 12 [1,8,10,0,0,4,0,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120824 : Forces 13 101 11 [1,8,10,0,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step192498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192499⟩, step192500⟩, True.intro⟩, step192501⟩, True.intro⟩, True.intro⟩, step192502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192503 : Forces 13 101 12 [1,8,0,10,0,4,0,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280792 : Forces 13 101 13 [1,8,11,10,0,4,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step411738 : Forces 13 101 15 [1,8,11,10,12,4,0,7,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411739 : Forces 13 101 15 [1,8,11,10,12,4,14,7,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step411740 : Forces 13 101 15 [1,8,11,10,12,4,0,7,6,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364209 : Forces 13 101 14 [1,8,11,10,12,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step411738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411739⟩, True.intro⟩, True.intro⟩, step411740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280793 : Forces 13 101 13 [1,8,11,10,12,4,0,7,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364209
  decide +kernel

theorem step280794 : Forces 13 101 13 [1,8,11,10,0,4,12,7,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step280795 : Forces 13 101 13 [1,8,11,10,0,4,0,7,6,12,2,3] [] Required := by
  refine collision 0 3 8 11 20 ?_
  decide +kernel

theorem step192504 : Forces 13 101 12 [1,8,11,10,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280793⟩, True.intro⟩, step280794⟩, True.intro⟩, True.intro⟩, step280795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280796 : Forces 13 101 13 [1,8,0,10,11,4,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280797 : Forces 13 101 13 [1,8,12,10,11,4,0,7,6,0,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step280798 : Forces 13 101 13 [1,8,0,10,11,4,12,7,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step280799 : Forces 13 101 13 [1,8,0,10,11,4,0,7,6,12,2,3] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step192505 : Forces 13 101 12 [1,8,0,10,11,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280798⟩, True.intro⟩, True.intro⟩, step280799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280800 : Forces 13 101 13 [1,8,0,10,0,4,11,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280801 : Forces 13 101 13 [1,8,12,10,0,4,11,7,6,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step280802 : Forces 13 101 13 [1,8,0,10,12,4,11,7,6,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step280803 : Forces 13 101 13 [1,8,0,10,0,4,11,7,6,12,2,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step192506 : Forces 13 101 12 [1,8,0,10,0,4,11,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280801⟩, True.intro⟩, step280802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192507 : Forces 13 101 12 [1,8,0,10,0,4,0,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120825 : Forces 13 101 11 [1,8,0,10,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step192503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192504⟩, True.intro⟩, step192505⟩, True.intro⟩, step192506⟩, True.intro⟩, True.intro⟩, step192507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192508 : Forces 13 101 12 [1,8,0,0,10,4,0,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step280804 : Forces 13 101 13 [1,8,11,0,10,4,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step435626 : Forces 13 101 16 [1,8,11,12,10,4,0,7,6,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step435627 : Forces 13 101 16 [1,8,11,12,10,4,15,7,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step435628 : Forces 13 101 16 [1,8,11,12,10,4,0,7,6,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step411741 : Forces 13 101 15 [1,8,11,12,10,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step435626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435627⟩, True.intro⟩, True.intro⟩, step435628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364210 : Forces 13 101 14 [1,8,11,12,10,4,0,7,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411741
  decide +kernel

theorem step280805 : Forces 13 101 13 [1,8,11,12,10,4,0,7,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364210
  decide +kernel

theorem step280806 : Forces 13 101 13 [1,8,11,0,10,4,12,7,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step280807 : Forces 13 101 13 [1,8,11,0,10,4,0,7,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192509 : Forces 13 101 12 [1,8,11,0,10,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280805⟩, True.intro⟩, True.intro⟩, step280806⟩, True.intro⟩, True.intro⟩, step280807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192510 : Forces 13 101 12 [1,8,0,11,10,4,0,7,6,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834518828c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step192511 : Forces 13 101 12 [1,8,0,0,10,4,11,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step192512 : Forces 13 101 12 [1,8,0,0,10,4,0,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120826 : Forces 13 101 11 [1,8,0,0,10,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step192508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192509⟩, step192510⟩, True.intro⟩, True.intro⟩, step192511⟩, True.intro⟩, True.intro⟩, step192512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192513 : Forces 13 101 12 [1,8,0,0,0,4,10,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step280808 : Forces 13 101 13 [1,8,11,0,0,4,10,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step280809 : Forces 13 101 13 [1,8,11,12,0,4,10,7,6,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step280810 : Forces 13 101 13 [1,8,11,0,12,4,10,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step280811 : Forces 13 101 13 [1,8,11,0,0,4,10,7,6,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192514 : Forces 13 101 12 [1,8,11,0,0,4,10,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280809⟩, step280810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280812 : Forces 13 101 13 [1,8,0,11,0,4,10,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280813 : Forces 13 101 13 [1,8,12,11,0,4,10,7,6,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step280814 : Forces 13 101 13 [1,8,0,11,12,4,10,7,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step280815 : Forces 13 101 13 [1,8,0,11,0,4,10,7,6,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192515 : Forces 13 101 12 [1,8,0,11,0,4,10,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280813⟩, True.intro⟩, step280814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192516 : Forces 13 101 12 [1,8,0,0,11,4,10,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step192517 : Forces 13 101 12 [1,8,0,0,0,4,10,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120827 : Forces 13 101 11 [1,8,0,0,0,4,10,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step192513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192514⟩, step192515⟩, step192516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120828 : Forces 13 101 11 [1,8,0,0,0,4,0,7,6,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step65824 : Forces 13 101 10 [1,8,0,0,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step120823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120824⟩, step120825⟩, step120826⟩, True.intro⟩, step120827⟩, True.intro⟩, True.intro⟩, step120828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31092 : Forces 13 101 9 [1,8,0,0,0,4,0,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65824
  decide +kernel

theorem step65825 : Forces 13 101 10 [1,0,8,0,0,4,0,7,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step192518 : Forces 13 101 12 [1,9,8,0,0,4,0,7,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step280816 : Forces 13 101 13 [1,9,8,11,0,4,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280817 : Forces 13 101 13 [1,9,8,11,12,4,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280818 : Forces 13 101 13 [1,9,8,11,0,4,12,7,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step280819 : Forces 13 101 13 [1,9,8,11,0,4,0,7,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192519 : Forces 13 101 12 [1,9,8,11,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280817⟩, True.intro⟩, step280818⟩, True.intro⟩, True.intro⟩, step280819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280820 : Forces 13 101 13 [1,9,8,0,11,4,0,7,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step280821 : Forces 13 101 13 [1,9,8,12,11,4,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step411742 : Forces 13 101 15 [1,9,8,0,11,4,12,7,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411743 : Forces 13 101 15 [1,9,8,14,11,4,12,7,6,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step411744 : Forces 13 101 15 [1,9,8,0,11,4,12,7,6,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step364211 : Forces 13 101 14 [1,9,8,0,11,4,12,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step411742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280822 : Forces 13 101 13 [1,9,8,0,11,4,12,7,6,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364211
  decide +kernel

theorem step280823 : Forces 13 101 13 [1,9,8,0,11,4,0,7,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192520 : Forces 13 101 12 [1,9,8,0,11,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step280820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280821⟩, True.intro⟩, True.intro⟩, step280822⟩, True.intro⟩, True.intro⟩, step280823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192521 : Forces 13 101 12 [1,9,8,0,0,4,11,7,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step192522 : Forces 13 101 12 [1,9,8,0,0,4,0,7,6,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120829 : Forces 13 101 11 [1,9,8,0,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step192518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192519⟩, step192520⟩, True.intro⟩, step192521⟩, True.intro⟩, True.intro⟩, step192522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65826 : Forces 13 101 10 [1,9,8,0,0,4,0,7,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120829
  decide +kernel

theorem step65827 : Forces 13 101 10 [1,0,8,9,0,4,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394818a3122082)] ?_
  decide +kernel

theorem step65828 : Forces 13 101 10 [1,0,8,0,9,4,0,7,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step65829 : Forces 13 101 10 [1,0,8,0,0,4,9,7,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step65830 : Forces 13 101 10 [1,0,8,0,0,4,0,7,6,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step31093 : Forces 13 101 9 [1,0,8,0,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step65825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65826⟩, True.intro⟩, step65827⟩, step65828⟩, True.intro⟩, step65829⟩, True.intro⟩, True.intro⟩, step65830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31094 : Forces 13 101 9 [1,0,0,8,0,4,0,7,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step31095 : Forces 13 101 9 [1,0,0,0,8,4,0,7,6,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc24e51e6962882),(278,p 0x32629231482649cc24e51e6922082),(555,p 0x32629231482649cc20e51a6922082),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step31096 : Forces 13 101 9 [1,0,0,0,0,4,8,7,6,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31097 : Forces 13 101 9 [1,0,0,0,0,4,0,7,6,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step14150 : Forces 13 101 8 [1,0,0,0,0,4,0,7,6,0,2,3] [] Required := by
  refine splitGap ?_ step31091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31092⟩, step31093⟩, step31094⟩, step31095⟩, True.intro⟩, step31096⟩, True.intro⟩, True.intro⟩, step31097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14151 : Forces 13 101 8 [1,0,0,0,0,4,0,0,6,7,2,3] [] Required := by
  refine priced 9999 [(161,p 0x195c939889e7922082),(323,p 0x174c839879e68e1882),(1935,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step14152 : Forces 13 101 8 [1,0,0,0,0,4,0,0,0,6,2,3] [7] Required := by
  refine priced 18 [(1,p 0x6594c939889e5962882),(1,p 0x6534c839879a4922082),(1,p 0x4d344739869638e1882)] ?_
  decide +kernel

theorem step14153 : Forces 13 101 8 [1,7,0,0,0,4,0,0,0,6,2,3] [] Required := by
  refine collision 0 2 9 11 8 ?_
  decide +kernel

theorem step65831 : Forces 13 101 10 [1,0,7,0,0,4,0,0,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step65832 : Forces 13 101 10 [1,9,7,0,0,4,0,0,0,6,2,3] [] Required := by
  refine priced 10 [(1,p 0x6534483986962106),(1,p 0x5d13c73986962106),(2,p 0x4d13c73986922106)] ?_
  decide +kernel

theorem step65833 : Forces 13 101 10 [1,0,7,9,0,4,0,0,0,6,2,3] [] Required := by
  refine priced 6 [(1,p 0x1955120e61e314814a3122082)] ?_
  decide +kernel

theorem step65834 : Forces 13 101 10 [1,0,7,0,9,4,0,0,0,6,2,3] [] Required := by
  refine priced 10000 [(333,p 0x194d120e60e728d1883122082),(1667,p 0x194d120e60e728d10830e1882),(667,p 0x421010840a1082)] ?_
  decide +kernel

theorem step65835 : Forces 13 101 10 [1,0,7,0,0,4,9,0,0,6,2,3] [] Required := by
  refine priced 9998 [(294,p 0x1964a41c4a0c44f1883122082),(882,p 0x194c841c420c3cb10830e1882),(883,p 0x9a2420e34910830a1082),(588,p 0x26421034910830a1082),(882,p 0x2642102c910830a1082)] ?_
  decide +kernel

theorem step120830 : Forces 13 101 11 [1,0,7,0,0,4,0,9,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step120831 : Forces 13 101 11 [1,10,7,0,0,4,0,9,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step120832 : Forces 13 101 11 [1,0,7,10,0,4,0,9,0,6,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314814a3122082),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step120833 : Forces 13 101 11 [1,0,7,0,10,4,0,9,0,6,2,3] [] Required := by
  refine priced 9999 [(882,p 0xc98941320e610728d1883122082),(294,p 0xc94941120e60e728d10830e1882),(295,p 0x25292239cc10840a1082),(1470,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step120834 : Forces 13 101 11 [1,0,7,0,0,4,10,9,0,6,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x324a503cb10830e1882),(1666,p 0x4a5234910830a1082),(1667,p 0x2108)] ?_
  decide +kernel

theorem step120835 : Forces 13 101 11 [1,0,7,0,0,4,0,9,10,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step65836 : Forces 13 101 10 [1,0,7,0,0,4,0,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step120830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120831⟩, True.intro⟩, step120832⟩, step120833⟩, True.intro⟩, step120834⟩, True.intro⟩, step120835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65837 : Forces 13 101 10 [1,0,7,0,0,4,0,0,9,6,2,3] [] Required := by
  refine priced 10004 [(273,p 0xcae49cc44f1c83122082),(182,p 0xba241cc3cd18830e1882),(181,p 0x9a239cc34b10830e1882),(1637,p 0x2688e730d14840e1882),(182,p 0x2278e730d14840a1082)] ?_
  decide +kernel

theorem step31098 : Forces 13 101 9 [1,0,7,0,0,4,0,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step65831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65832⟩, True.intro⟩, step65833⟩, step65834⟩, True.intro⟩, step65835⟩, step65836⟩, step65837⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14154 : Forces 13 101 8 [1,0,7,0,0,4,0,0,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step31098
  decide +kernel

theorem step65838 : Forces 13 101 10 [1,0,0,7,0,4,0,0,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step65839 : Forces 13 101 10 [1,9,0,7,0,4,0,0,0,6,2,3] [] Required := by
  refine priced 1 [(1,p 0x2688e738529418c6)] ?_
  decide +kernel

theorem step65840 : Forces 13 101 10 [1,0,9,7,0,4,0,0,0,6,2,3] [] Required := by
  refine priced 6 [(1,p 0x1955120e61e314814a3122082)] ?_
  decide +kernel

theorem step65841 : Forces 13 101 10 [1,0,0,7,9,4,0,0,0,6,2,3] [] Required := by
  refine priced 9998 [(204,p 0x1965320e610728739069a3082),(612,p 0x1965320e61072873906922082),(204,p 0x1965120e61072873906922082),(1021,p 0x4d13c739838a1082)] ?_
  decide +kernel

theorem step65842 : Forces 13 101 10 [1,0,0,7,0,4,9,0,0,6,2,3] [] Required := by
  refine priced 10002 [(556,p 0x1964941c4a0c4472906922082),(555,p 0x194c841c420c3c629048e1882),(1667,p 0x990840529438a1082),(555,p 0x10840529438a1082)] ?_
  decide +kernel

theorem step120836 : Forces 13 101 11 [1,0,0,7,0,4,0,9,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step120837 : Forces 13 101 11 [1,10,0,7,0,4,0,9,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step120838 : Forces 13 101 11 [1,0,10,7,0,4,0,9,0,6,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314814a3122082),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step120839 : Forces 13 101 11 [1,0,0,7,10,4,0,9,0,6,2,3] [] Required := by
  refine priced 9998 [(294,p 0xc98941320e61072883906962882),(588,p 0xc98941320e61072873906922082),(294,p 0x4a5244739848a1082),(1765,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step120840 : Forces 13 101 11 [1,0,0,7,0,4,10,9,0,6,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98940949c4a4c4472906922082),(1,p 0x529438a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step120841 : Forces 13 101 11 [1,0,0,7,0,4,0,9,10,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step65843 : Forces 13 101 10 [1,0,0,7,0,4,0,9,0,6,2,3] [] Required := by
  refine splitGap ?_ step120836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120837⟩, step120838⟩, True.intro⟩, step120839⟩, True.intro⟩, step120840⟩, True.intro⟩, step120841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65844 : Forces 13 101 10 [1,0,0,7,0,4,0,0,9,6,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629048a1082)] ?_
  decide +kernel

theorem step31099 : Forces 13 101 9 [1,0,0,7,0,4,0,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step65838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65839⟩, step65840⟩, True.intro⟩, step65841⟩, True.intro⟩, step65842⟩, step65843⟩, step65844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14155 : Forces 13 101 8 [1,0,0,7,0,4,0,0,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step31099
  decide +kernel

theorem step14156 : Forces 13 101 8 [1,0,0,0,7,4,0,0,0,6,2,3] [] Required := by
  refine collision 4 6 9 12 11 ?_
  decide +kernel

theorem step14157 : Forces 13 101 8 [1,0,0,0,0,4,7,0,0,6,2,3] [] Required := by
  refine collision 5 7 9 12 11 ?_
  decide +kernel

theorem step65845 : Forces 13 101 10 [1,0,0,0,0,4,0,7,0,6,2,3] [9] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step65846 : Forces 13 101 10 [1,9,0,0,0,4,0,7,0,6,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1929282241cc34d24318818c2),(3333,p 0x739c59218c6)] ?_
  decide +kernel

theorem step120842 : Forces 13 101 11 [1,0,9,0,0,4,0,7,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step120843 : Forces 13 101 11 [1,10,9,0,0,4,0,7,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step280824 : Forces 13 101 13 [1,0,9,10,0,4,0,7,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step280825 : Forces 13 101 13 [1,12,9,10,0,4,0,7,0,6,2,3] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc3c62902946),(2,p 0x739c294a),(1,p 0x39ce)] ?_
  decide +kernel

theorem step280826 : Forces 13 101 13 [1,0,9,10,12,4,0,7,0,6,2,3] [] Required := by
  refine priced 10001 [(769,p 0x3262504c839841ca1ce4122082),(385,p 0x1931282241cc20e5122082),(1538,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step280827 : Forces 13 101 13 [1,0,9,10,0,4,12,7,0,6,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step280828 : Forces 13 101 13 [1,0,9,10,0,4,0,7,12,6,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step192523 : Forces 13 101 12 [1,0,9,10,0,4,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step280824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step280825⟩, True.intro⟩, True.intro⟩, step280826⟩, True.intro⟩, step280827⟩, True.intro⟩, step280828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120844 : Forces 13 101 11 [1,0,9,10,0,4,0,7,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step192523
  decide +kernel

theorem step120845 : Forces 13 101 11 [1,0,9,0,10,4,0,7,0,6,2,3] [] Required := by
  refine priced 9999 [(882,p 0xc98941320e610728d1883122082),(294,p 0xc94941120e60e728d10830e1882),(295,p 0x25292239cc10840a1082),(1470,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step120846 : Forces 13 101 11 [1,0,9,0,0,4,10,7,0,6,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x324a503cb10830e1882),(1666,p 0x4a5234910830a1082),(1667,p 0x2108)] ?_
  decide +kernel

theorem step120847 : Forces 13 101 11 [1,0,9,0,0,4,0,7,10,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step65847 : Forces 13 101 10 [1,0,9,0,0,4,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step120842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120843⟩, True.intro⟩, step120844⟩, step120845⟩, True.intro⟩, step120846⟩, True.intro⟩, step120847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120848 : Forces 13 101 11 [1,0,0,9,0,4,0,7,0,6,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step120849 : Forces 13 101 11 [1,10,0,9,0,4,0,7,0,6,2,3] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step280829 : Forces 13 101 13 [1,0,10,9,0,4,0,7,0,6,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step280830 : Forces 13 101 13 [1,12,10,9,0,4,0,7,0,6,2,3] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc3c62902946),(2,p 0x739c294a),(1,p 0x39ce)] ?_
  decide +kernel

theorem step280831 : Forces 13 101 13 [1,0,10,9,12,4,0,7,0,6,2,3] [] Required := by
  refine priced 10001 [(769,p 0x3262504c839841ca1ce4122082),(385,p 0x1931282241cc20e5122082),(1538,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step280832 : Forces 13 101 13 [1,0,10,9,0,4,12,7,0,6,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step280833 : Forces 13 101 13 [1,0,10,9,0,4,0,7,12,6,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step192524 : Forces 13 101 12 [1,0,10,9,0,4,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step280829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step280830⟩, True.intro⟩, True.intro⟩, step280831⟩, True.intro⟩, step280832⟩, True.intro⟩, step280833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120850 : Forces 13 101 11 [1,0,10,9,0,4,0,7,0,6,2,3] [] Required := by
  refine advance 9 12 ?_ step192524
  decide +kernel

theorem step120851 : Forces 13 101 11 [1,0,0,9,10,4,0,7,0,6,2,3] [] Required := by
  refine priced 9998 [(294,p 0xc98941320e61072883906962882),(588,p 0xc98941320e61072873906922082),(294,p 0x4a5244739848a1082),(1765,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step120852 : Forces 13 101 11 [1,0,0,9,0,4,10,7,0,6,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98940949c4a4c4472906922082),(1,p 0x529438a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step120853 : Forces 13 101 11 [1,0,0,9,0,4,0,7,10,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step65848 : Forces 13 101 10 [1,0,0,9,0,4,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step120848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120849⟩, step120850⟩, True.intro⟩, step120851⟩, True.intro⟩, step120852⟩, True.intro⟩, step120853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65849 : Forces 13 101 10 [1,0,0,0,9,4,0,7,0,6,2,3] [] Required := by
  refine priced 10003 [(385,p 0x1931282641cc20e51e6962882),(577,p 0x1931282641cc20e51a58e1882),(192,p 0x192d282241cc1ce51a58e1882),(1923,p 0x1ce71238a1082)] ?_
  decide +kernel

theorem step65850 : Forces 13 101 10 [1,0,0,0,0,4,9,7,0,6,2,3] [] Required := by
  refine priced 10006 [(385,p 0x19312818938c49889e6922082),(3269,p 0x94a469238a1082),(577,p 0x25291238a1082)] ?_
  decide +kernel

theorem step65851 : Forces 13 101 10 [1,0,0,0,0,4,0,7,9,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step31100 : Forces 13 101 9 [1,0,0,0,0,4,0,7,0,6,2,3] [] Required := by
  refine splitGap ?_ step65845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65846⟩, step65847⟩, step65848⟩, step65849⟩, True.intro⟩, step65850⟩, True.intro⟩, step65851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14158 : Forces 13 101 8 [1,0,0,0,0,4,0,7,0,6,2,3] [] Required := by
  refine advance 9 11 ?_ step31100
  decide +kernel

theorem step14159 : Forces 13 101 8 [1,0,0,0,0,4,0,0,7,6,2,3] [] Required := by
  refine priced 9999 [(161,p 0x195c939889e7922082),(323,p 0x174c839879e68e1882),(1935,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step6740 : Forces 13 101 7 [1,0,0,0,0,4,0,0,0,6,2,3] [] Required := by
  refine splitGap ?_ step14152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14153⟩, step14154⟩, step14155⟩, step14156⟩, True.intro⟩, step14157⟩, step14158⟩, step14159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6741 : Forces 13 101 7 [1,0,0,0,0,0,4,0,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x1965925072689e5962882),(1,p 0x1965325072279a4922082),(1,p 0x194d321071e69638e1882)] ?_
  decide +kernel

theorem step31101 : Forces 13 101 9 [1,6,0,0,0,0,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
