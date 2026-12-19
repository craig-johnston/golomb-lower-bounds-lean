import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step153033 : Forces 13 101 11 [1,6,0,0,0,9,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step234231 : Forces 13 101 12 [1,6,10,0,0,9,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step394833 : Forces 13 101 14 [1,6,10,11,0,9,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428543 : Forces 13 101 15 [1,6,10,11,13,9,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428544 : Forces 13 101 15 [1,6,10,11,13,9,14,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step428545 : Forces 13 101 15 [1,6,10,11,13,9,0,8,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394834 : Forces 13 101 14 [1,6,10,11,13,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428544⟩, True.intro⟩, True.intro⟩, step428545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394835 : Forces 13 101 14 [1,6,10,11,0,9,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step394836 : Forces 13 101 14 [1,6,10,11,0,9,0,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329511 : Forces 13 101 13 [1,6,10,11,0,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394834⟩, True.intro⟩, step394835⟩, True.intro⟩, True.intro⟩, step394836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234232 : Forces 13 101 12 [1,6,10,11,0,9,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329511
  decide +kernel

theorem step394837 : Forces 13 101 14 [1,6,10,0,11,9,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428546 : Forces 13 101 15 [1,6,10,13,11,9,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428547 : Forces 13 101 15 [1,6,10,13,11,9,14,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step428548 : Forces 13 101 15 [1,6,10,13,11,9,0,8,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394838 : Forces 13 101 14 [1,6,10,13,11,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428547⟩, True.intro⟩, True.intro⟩, step428548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428549 : Forces 13 101 15 [1,6,10,0,11,9,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428550 : Forces 13 101 15 [1,6,10,14,11,9,13,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428551 : Forces 13 101 15 [1,6,10,0,11,9,13,8,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394839 : Forces 13 101 14 [1,6,10,0,11,9,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394840 : Forces 13 101 14 [1,6,10,0,11,9,0,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329512 : Forces 13 101 13 [1,6,10,0,11,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394838⟩, True.intro⟩, True.intro⟩, step394839⟩, True.intro⟩, True.intro⟩, step394840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234233 : Forces 13 101 12 [1,6,10,0,11,9,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329512
  decide +kernel

theorem step394841 : Forces 13 101 14 [1,6,10,0,0,9,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step394842 : Forces 13 101 14 [1,6,10,13,0,9,11,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step428552 : Forces 13 101 15 [1,6,10,0,13,9,11,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443052 : Forces 13 101 16 [1,6,10,14,13,9,11,8,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step443053 : Forces 13 101 16 [1,6,10,14,13,9,11,8,4,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step428553 : Forces 13 101 15 [1,6,10,14,13,9,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step443052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428554 : Forces 13 101 15 [1,6,10,0,13,9,11,8,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step394843 : Forces 13 101 14 [1,6,10,0,13,9,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394844 : Forces 13 101 14 [1,6,10,0,0,9,11,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329513 : Forces 13 101 13 [1,6,10,0,0,9,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394842⟩, step394843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234234 : Forces 13 101 12 [1,6,10,0,0,9,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329513
  decide +kernel

theorem step234235 : Forces 13 101 12 [1,6,10,0,0,9,0,8,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153034 : Forces 13 101 11 [1,6,10,0,0,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234232⟩, step234233⟩, True.intro⟩, step234234⟩, True.intro⟩, True.intro⟩, step234235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234236 : Forces 13 101 12 [1,6,0,10,0,9,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step394845 : Forces 13 101 14 [1,6,11,10,0,9,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428555 : Forces 13 101 15 [1,6,11,10,13,9,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428556 : Forces 13 101 15 [1,6,11,10,13,9,14,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step428557 : Forces 13 101 15 [1,6,11,10,13,9,0,8,4,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step394846 : Forces 13 101 14 [1,6,11,10,13,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428556⟩, True.intro⟩, True.intro⟩, step428557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394847 : Forces 13 101 14 [1,6,11,10,0,9,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step394848 : Forces 13 101 14 [1,6,11,10,0,9,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329514 : Forces 13 101 13 [1,6,11,10,0,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394846⟩, True.intro⟩, step394847⟩, True.intro⟩, True.intro⟩, step394848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234237 : Forces 13 101 12 [1,6,11,10,0,9,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329514
  decide +kernel

theorem step394849 : Forces 13 101 14 [1,6,0,10,11,9,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394850 : Forces 13 101 14 [1,6,13,10,11,9,0,8,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step394851 : Forces 13 101 14 [1,6,0,10,11,9,13,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step394852 : Forces 13 101 14 [1,6,0,10,11,9,0,8,4,13,3,2] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step329515 : Forces 13 101 13 [1,6,0,10,11,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394851⟩, True.intro⟩, True.intro⟩, step394852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234238 : Forces 13 101 12 [1,6,0,10,11,9,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329515
  decide +kernel

theorem step394853 : Forces 13 101 14 [1,6,0,10,0,9,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394854 : Forces 13 101 14 [1,6,13,10,0,9,11,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step394855 : Forces 13 101 14 [1,6,0,10,13,9,11,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step394856 : Forces 13 101 14 [1,6,0,10,0,9,11,8,4,13,3,2] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step329516 : Forces 13 101 13 [1,6,0,10,0,9,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394854⟩, True.intro⟩, step394855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234239 : Forces 13 101 12 [1,6,0,10,0,9,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329516
  decide +kernel

theorem step234240 : Forces 13 101 12 [1,6,0,10,0,9,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153035 : Forces 13 101 11 [1,6,0,10,0,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234237⟩, True.intro⟩, step234238⟩, True.intro⟩, step234239⟩, True.intro⟩, True.intro⟩, step234240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234241 : Forces 13 101 12 [1,6,0,0,10,9,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step394857 : Forces 13 101 14 [1,6,11,0,10,9,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428558 : Forces 13 101 15 [1,6,11,13,10,9,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428559 : Forces 13 101 15 [1,6,11,13,10,9,14,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step428560 : Forces 13 101 15 [1,6,11,13,10,9,0,8,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394858 : Forces 13 101 14 [1,6,11,13,10,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428559⟩, True.intro⟩, True.intro⟩, step428560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428561 : Forces 13 101 15 [1,6,11,0,10,9,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428562 : Forces 13 101 15 [1,6,11,14,10,9,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428563 : Forces 13 101 15 [1,6,11,0,10,9,13,8,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394859 : Forces 13 101 14 [1,6,11,0,10,9,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394860 : Forces 13 101 14 [1,6,11,0,10,9,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329517 : Forces 13 101 13 [1,6,11,0,10,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394858⟩, True.intro⟩, True.intro⟩, step394859⟩, True.intro⟩, True.intro⟩, step394860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234242 : Forces 13 101 12 [1,6,11,0,10,9,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329517
  decide +kernel

theorem step394861 : Forces 13 101 14 [1,6,0,11,10,9,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394862 : Forces 13 101 14 [1,6,13,11,10,9,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step394863 : Forces 13 101 14 [1,6,0,11,10,9,13,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step394864 : Forces 13 101 14 [1,6,0,11,10,9,0,8,4,13,3,2] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step329518 : Forces 13 101 13 [1,6,0,11,10,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394863⟩, True.intro⟩, True.intro⟩, step394864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234243 : Forces 13 101 12 [1,6,0,11,10,9,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329518
  decide +kernel

theorem step234244 : Forces 13 101 12 [1,6,0,0,10,9,11,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step234245 : Forces 13 101 12 [1,6,0,0,10,9,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step153036 : Forces 13 101 11 [1,6,0,0,10,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234242⟩, step234243⟩, True.intro⟩, True.intro⟩, step234244⟩, True.intro⟩, True.intro⟩, step234245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234246 : Forces 13 101 12 [1,6,0,0,0,9,10,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step234247 : Forces 13 101 12 [1,6,11,0,0,9,10,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step394865 : Forces 13 101 14 [1,6,0,11,0,9,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394866 : Forces 13 101 14 [1,6,13,11,0,9,10,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step394867 : Forces 13 101 14 [1,6,0,11,13,9,10,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step394868 : Forces 13 101 14 [1,6,0,11,0,9,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329519 : Forces 13 101 13 [1,6,0,11,0,9,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394866⟩, True.intro⟩, step394867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234248 : Forces 13 101 12 [1,6,0,11,0,9,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329519
  decide +kernel

theorem step394869 : Forces 13 101 14 [1,6,0,0,11,9,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step394870 : Forces 13 101 14 [1,6,13,0,11,9,10,8,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step428564 : Forces 13 101 15 [1,6,0,13,11,9,10,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428565 : Forces 13 101 15 [1,6,14,13,11,9,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step428566 : Forces 13 101 15 [1,6,0,13,11,9,10,8,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394871 : Forces 13 101 14 [1,6,0,13,11,9,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394872 : Forces 13 101 14 [1,6,0,0,11,9,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329520 : Forces 13 101 13 [1,6,0,0,11,9,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394870⟩, step394871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234249 : Forces 13 101 12 [1,6,0,0,11,9,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329520
  decide +kernel

theorem step234250 : Forces 13 101 12 [1,6,0,0,0,9,10,8,4,11,3,2] [] Required := by
  refine collision 6 8 8 11 18 ?_
  decide +kernel

theorem step153037 : Forces 13 101 11 [1,6,0,0,0,9,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234247⟩, step234248⟩, step234249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153038 : Forces 13 101 11 [1,6,0,0,0,9,0,8,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step89993 : Forces 13 101 10 [1,6,0,0,0,9,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153034⟩, step153035⟩, step153036⟩, True.intro⟩, step153037⟩, True.intro⟩, True.intro⟩, step153038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153039 : Forces 13 101 11 [1,6,0,0,0,0,9,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step153040 : Forces 13 101 11 [1,6,10,0,0,0,9,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step234251 : Forces 13 101 12 [1,6,0,10,0,0,9,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step234252 : Forces 13 101 12 [1,6,11,10,0,0,9,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step234253 : Forces 13 101 12 [1,6,0,10,11,0,9,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step394873 : Forces 13 101 14 [1,6,0,10,0,11,9,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394874 : Forces 13 101 14 [1,6,13,10,0,11,9,8,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step428567 : Forces 13 101 15 [1,6,0,10,13,11,9,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428568 : Forces 13 101 15 [1,6,14,10,13,11,9,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step428569 : Forces 13 101 15 [1,6,0,10,13,11,9,8,4,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step394875 : Forces 13 101 14 [1,6,0,10,13,11,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394876 : Forces 13 101 14 [1,6,0,10,0,11,9,8,4,13,3,2] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step329521 : Forces 13 101 13 [1,6,0,10,0,11,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394874⟩, True.intro⟩, step394875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234254 : Forces 13 101 12 [1,6,0,10,0,11,9,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329521
  decide +kernel

theorem step234255 : Forces 13 101 12 [1,6,0,10,0,0,9,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step153041 : Forces 13 101 11 [1,6,0,10,0,0,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234252⟩, True.intro⟩, step234253⟩, step234254⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234256 : Forces 13 101 12 [1,6,0,0,10,0,9,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step234257 : Forces 13 101 12 [1,6,11,0,10,0,9,8,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step234258 : Forces 13 101 12 [1,6,0,11,10,0,9,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step234259 : Forces 13 101 12 [1,6,0,0,10,11,9,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step234260 : Forces 13 101 12 [1,6,0,0,10,0,9,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step153042 : Forces 13 101 11 [1,6,0,0,10,0,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234257⟩, step234258⟩, True.intro⟩, step234259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234261 : Forces 13 101 12 [1,6,0,0,0,10,9,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step234262 : Forces 13 101 12 [1,6,11,0,0,10,9,8,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step394877 : Forces 13 101 14 [1,6,0,11,0,10,9,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394878 : Forces 13 101 14 [1,6,13,11,0,10,9,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step428570 : Forces 13 101 15 [1,6,0,11,13,10,9,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428571 : Forces 13 101 15 [1,6,14,11,13,10,9,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step428572 : Forces 13 101 15 [1,6,0,11,13,10,9,8,4,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step394879 : Forces 13 101 14 [1,6,0,11,13,10,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394880 : Forces 13 101 14 [1,6,0,11,0,10,9,8,4,13,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step329522 : Forces 13 101 13 [1,6,0,11,0,10,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394878⟩, True.intro⟩, step394879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234263 : Forces 13 101 12 [1,6,0,11,0,10,9,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329522
  decide +kernel

theorem step234264 : Forces 13 101 12 [1,6,0,0,11,10,9,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step234265 : Forces 13 101 12 [1,6,0,0,0,10,9,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step153043 : Forces 13 101 11 [1,6,0,0,0,10,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234262⟩, step234263⟩, step234264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153044 : Forces 13 101 11 [1,6,0,0,0,0,9,8,4,10,3,2] [] Required := by
  refine collision 6 8 8 11 17 ?_
  decide +kernel

theorem step89994 : Forces 13 101 10 [1,6,0,0,0,0,9,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153040⟩, step153041⟩, step153042⟩, step153043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89995 : Forces 13 101 10 [1,6,0,0,0,0,0,8,4,9,3,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step43303 : Forces 13 101 9 [1,6,0,0,0,0,0,0,4,8,3,2] [] Required := by
  refine priced 3 [(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step19359 : Forces 13 101 8 [1,0,6,0,0,0,0,0,4,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step89996 : Forces 13 101 10 [1,7,6,0,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step89997 : Forces 13 101 10 [1,7,6,9,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a4934cf3452902946),(3333,p 0x2279a294a)] ?_
  decide +kernel

theorem step153045 : Forces 13 101 11 [1,7,6,0,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step153046 : Forces 13 101 11 [1,7,6,10,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step234266 : Forces 13 101 12 [1,7,6,0,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234267 : Forces 13 101 12 [1,7,6,11,9,10,0,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step329523 : Forces 13 101 13 [1,7,6,0,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329524 : Forces 13 101 13 [1,7,6,12,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step443054 : Forces 13 101 16 [1,7,6,0,9,10,11,12,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443055 : Forces 13 101 16 [1,7,6,15,9,10,11,12,4,0,3,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step443056 : Forces 13 101 16 [1,7,6,0,9,10,11,12,4,15,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step428573 : Forces 13 101 15 [1,7,6,0,9,10,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step443054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394881 : Forces 13 101 14 [1,7,6,0,9,10,11,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428573
  decide +kernel

theorem step329525 : Forces 13 101 13 [1,7,6,0,9,10,11,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394881
  decide +kernel

theorem step329526 : Forces 13 101 13 [1,7,6,0,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step234268 : Forces 13 101 12 [1,7,6,0,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329525⟩, True.intro⟩, step329526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329527 : Forces 13 101 13 [1,7,6,0,9,10,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step329528 : Forces 13 101 13 [1,7,6,12,9,10,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step448872 : Forces 13 101 17 [1,7,6,0,9,10,12,11,4,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448873 : Forces 13 101 17 [1,7,6,16,9,10,12,11,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step448874 : Forces 13 101 17 [1,7,6,0,9,10,12,11,4,16,3,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step443057 : Forces 13 101 16 [1,7,6,0,9,10,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step448872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428574 : Forces 13 101 15 [1,7,6,0,9,10,12,11,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step443057
  decide +kernel

theorem step394882 : Forces 13 101 14 [1,7,6,0,9,10,12,11,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428574
  decide +kernel

theorem step329529 : Forces 13 101 13 [1,7,6,0,9,10,12,11,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394882
  decide +kernel

theorem step329530 : Forces 13 101 13 [1,7,6,0,9,10,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234269 : Forces 13 101 12 [1,7,6,0,9,10,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329528⟩, True.intro⟩, True.intro⟩, step329529⟩, True.intro⟩, True.intro⟩, step329530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234270 : Forces 13 101 12 [1,7,6,0,9,10,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step153047 : Forces 13 101 11 [1,7,6,0,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234267⟩, True.intro⟩, True.intro⟩, step234268⟩, step234269⟩, True.intro⟩, step234270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234271 : Forces 13 101 12 [1,7,6,0,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step234272 : Forces 13 101 12 [1,7,6,11,9,0,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step329531 : Forces 13 101 13 [1,7,6,0,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329532 : Forces 13 101 13 [1,7,6,12,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step443058 : Forces 13 101 16 [1,7,6,0,9,11,10,12,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443059 : Forces 13 101 16 [1,7,6,15,9,11,10,12,4,0,3,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step443060 : Forces 13 101 16 [1,7,6,0,9,11,10,12,4,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step428575 : Forces 13 101 15 [1,7,6,0,9,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step443058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394883 : Forces 13 101 14 [1,7,6,0,9,11,10,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428575
  decide +kernel

theorem step329533 : Forces 13 101 13 [1,7,6,0,9,11,10,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394883
  decide +kernel

theorem step329534 : Forces 13 101 13 [1,7,6,0,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step234273 : Forces 13 101 12 [1,7,6,0,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329533⟩, True.intro⟩, step329534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329535 : Forces 13 101 13 [1,7,6,0,9,0,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329536 : Forces 13 101 13 [1,7,6,12,9,0,10,11,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step329537 : Forces 13 101 13 [1,7,6,0,9,12,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329538 : Forces 13 101 13 [1,7,6,0,9,0,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234274 : Forces 13 101 12 [1,7,6,0,9,0,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329536⟩, True.intro⟩, step329537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234275 : Forces 13 101 12 [1,7,6,0,9,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step153048 : Forces 13 101 11 [1,7,6,0,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234272⟩, True.intro⟩, step234273⟩, True.intro⟩, step234274⟩, True.intro⟩, step234275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153049 : Forces 13 101 11 [1,7,6,0,9,0,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step153050 : Forces 13 101 11 [1,7,6,0,9,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step89998 : Forces 13 101 10 [1,7,6,0,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153046⟩, True.intro⟩, step153047⟩, step153048⟩, step153049⟩, True.intro⟩, step153050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153051 : Forces 13 101 11 [1,7,6,0,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step234276 : Forces 13 101 12 [1,7,6,10,0,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step234277 : Forces 13 101 12 [1,7,6,10,11,9,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0xc98a4954c839839ca),(769,p 0xc98a4934c839839ca),(770,p 0x2639ce)] ?_
  decide +kernel

theorem step329539 : Forces 13 101 13 [1,7,6,10,0,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step329540 : Forces 13 101 13 [1,7,6,10,12,9,11,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e),(3333,p 0x4210)] ?_
  decide +kernel

theorem step329541 : Forces 13 101 13 [1,7,6,10,0,9,11,12,4,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step329542 : Forces 13 101 13 [1,7,6,10,0,9,11,0,4,12,3,2] [] Required := by
  refine collision 2 4 8 10 16 ?_
  decide +kernel

theorem step234278 : Forces 13 101 12 [1,7,6,10,0,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329540⟩, True.intro⟩, True.intro⟩, step329541⟩, True.intro⟩, step329542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234279 : Forces 13 101 12 [1,7,6,10,0,9,0,11,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931492639cc3452902946),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step234280 : Forces 13 101 12 [1,7,6,10,0,9,0,0,4,11,3,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step153052 : Forces 13 101 11 [1,7,6,10,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234277⟩, True.intro⟩, step234278⟩, step234279⟩, True.intro⟩, step234280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234281 : Forces 13 101 12 [1,7,6,0,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step234282 : Forces 13 101 12 [1,7,6,11,10,9,0,0,4,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a4954c839839ca),(1428,p 0x2239ce)] ?_
  decide +kernel

theorem step329543 : Forces 13 101 13 [1,7,6,0,10,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443061 : Forces 13 101 16 [1,7,6,12,10,9,11,0,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443062 : Forces 13 101 16 [1,7,6,12,10,9,11,15,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step443063 : Forces 13 101 16 [1,7,6,12,10,9,11,0,4,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step428576 : Forces 13 101 15 [1,7,6,12,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step443061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443062⟩, True.intro⟩, step443063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394884 : Forces 13 101 14 [1,7,6,12,10,9,11,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428576
  decide +kernel

theorem step329544 : Forces 13 101 13 [1,7,6,12,10,9,11,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394884
  decide +kernel

theorem step443064 : Forces 13 101 16 [1,7,6,0,10,9,11,12,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450436 : Forces 13 101 18 [1,7,6,15,10,9,11,12,4,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450437 : Forces 13 101 18 [1,7,6,15,10,9,11,12,4,17,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step448875 : Forces 13 101 17 [1,7,6,15,10,9,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step450436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step443065 : Forces 13 101 16 [1,7,6,15,10,9,11,12,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448875
  decide +kernel

theorem step443066 : Forces 13 101 16 [1,7,6,0,10,9,11,12,4,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step428577 : Forces 13 101 15 [1,7,6,0,10,9,11,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step443064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394885 : Forces 13 101 14 [1,7,6,0,10,9,11,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428577
  decide +kernel

theorem step329545 : Forces 13 101 13 [1,7,6,0,10,9,11,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394885
  decide +kernel

theorem step329546 : Forces 13 101 13 [1,7,6,0,10,9,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step234283 : Forces 13 101 12 [1,7,6,0,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329545⟩, True.intro⟩, step329546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329547 : Forces 13 101 13 [1,7,6,0,10,9,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step329548 : Forces 13 101 13 [1,7,6,12,10,9,0,11,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step448876 : Forces 13 101 17 [1,7,6,0,10,9,12,11,4,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448877 : Forces 13 101 17 [1,7,6,16,10,9,12,11,4,0,3,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step448878 : Forces 13 101 17 [1,7,6,0,10,9,12,11,4,16,3,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step443067 : Forces 13 101 16 [1,7,6,0,10,9,12,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step448876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428578 : Forces 13 101 15 [1,7,6,0,10,9,12,11,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step443067
  decide +kernel

theorem step394886 : Forces 13 101 14 [1,7,6,0,10,9,12,11,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428578
  decide +kernel

theorem step329549 : Forces 13 101 13 [1,7,6,0,10,9,12,11,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394886
  decide +kernel

theorem step329550 : Forces 13 101 13 [1,7,6,0,10,9,0,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234284 : Forces 13 101 12 [1,7,6,0,10,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329548⟩, True.intro⟩, True.intro⟩, step329549⟩, True.intro⟩, True.intro⟩, step329550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234285 : Forces 13 101 12 [1,7,6,0,10,9,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step153053 : Forces 13 101 11 [1,7,6,0,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234282⟩, True.intro⟩, True.intro⟩, step234283⟩, step234284⟩, True.intro⟩, step234285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234286 : Forces 13 101 12 [1,7,6,0,0,9,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step329551 : Forces 13 101 13 [1,7,6,11,0,9,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step443068 : Forces 13 101 16 [1,7,6,11,12,9,10,0,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443069 : Forces 13 101 16 [1,7,6,11,12,9,10,15,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step443070 : Forces 13 101 16 [1,7,6,11,12,9,10,0,4,15,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step428579 : Forces 13 101 15 [1,7,6,11,12,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step443068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443069⟩, True.intro⟩, step443070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394887 : Forces 13 101 14 [1,7,6,11,12,9,10,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428579
  decide +kernel

theorem step329552 : Forces 13 101 13 [1,7,6,11,12,9,10,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394887
  decide +kernel

theorem step443071 : Forces 13 101 16 [1,7,6,11,0,9,10,12,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step443072 : Forces 13 101 16 [1,7,6,11,15,9,10,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step443073 : Forces 13 101 16 [1,7,6,11,0,9,10,12,4,15,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step428580 : Forces 13 101 15 [1,7,6,11,0,9,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step443071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394888 : Forces 13 101 14 [1,7,6,11,0,9,10,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428580
  decide +kernel

theorem step329553 : Forces 13 101 13 [1,7,6,11,0,9,10,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394888
  decide +kernel

theorem step329554 : Forces 13 101 13 [1,7,6,11,0,9,10,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234287 : Forces 13 101 12 [1,7,6,11,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329552⟩, True.intro⟩, True.intro⟩, step329553⟩, True.intro⟩, step329554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329555 : Forces 13 101 13 [1,7,6,0,11,9,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443074 : Forces 13 101 16 [1,7,6,12,11,9,10,0,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443075 : Forces 13 101 16 [1,7,6,12,11,9,10,15,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step443076 : Forces 13 101 16 [1,7,6,12,11,9,10,0,4,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step428581 : Forces 13 101 15 [1,7,6,12,11,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step443074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443075⟩, True.intro⟩, step443076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394889 : Forces 13 101 14 [1,7,6,12,11,9,10,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428581
  decide +kernel

theorem step329556 : Forces 13 101 13 [1,7,6,12,11,9,10,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394889
  decide +kernel

theorem step443077 : Forces 13 101 16 [1,7,6,0,11,9,10,12,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443078 : Forces 13 101 16 [1,7,6,15,11,9,10,12,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step443079 : Forces 13 101 16 [1,7,6,0,11,9,10,12,4,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step428582 : Forces 13 101 15 [1,7,6,0,11,9,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step443077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394890 : Forces 13 101 14 [1,7,6,0,11,9,10,12,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428582
  decide +kernel

theorem step329557 : Forces 13 101 13 [1,7,6,0,11,9,10,12,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394890
  decide +kernel

theorem step329558 : Forces 13 101 13 [1,7,6,0,11,9,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step234288 : Forces 13 101 12 [1,7,6,0,11,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329557⟩, True.intro⟩, step329558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329559 : Forces 13 101 13 [1,7,6,0,0,9,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step329560 : Forces 13 101 13 [1,7,6,12,0,9,10,11,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step329561 : Forces 13 101 13 [1,7,6,0,12,9,10,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329562 : Forces 13 101 13 [1,7,6,0,0,9,10,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234289 : Forces 13 101 12 [1,7,6,0,0,9,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329560⟩, step329561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234290 : Forces 13 101 12 [1,7,6,0,0,9,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step153054 : Forces 13 101 11 [1,7,6,0,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234287⟩, step234288⟩, True.intro⟩, True.intro⟩, step234289⟩, True.intro⟩, step234290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153055 : Forces 13 101 11 [1,7,6,0,0,9,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step153056 : Forces 13 101 11 [1,7,6,0,0,9,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step89999 : Forces 13 101 10 [1,7,6,0,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153052⟩, step153053⟩, True.intro⟩, step153054⟩, step153055⟩, True.intro⟩, step153056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153057 : Forces 13 101 11 [1,7,6,0,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step153058 : Forces 13 101 11 [1,7,6,10,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c524992838f3452902946),(3333,p 0x21081a294a)] ?_
  decide +kernel

theorem step234291 : Forces 13 101 12 [1,7,6,0,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step234292 : Forces 13 101 12 [1,7,6,11,10,0,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e4473143188),(834,p 0xc98a49325071e318a),(2500,p 0x8420318c)] ?_
  decide +kernel

theorem step329563 : Forces 13 101 13 [1,7,6,0,10,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443080 : Forces 13 101 16 [1,7,6,12,10,11,9,0,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443081 : Forces 13 101 16 [1,7,6,12,10,11,9,15,4,0,3,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step443082 : Forces 13 101 16 [1,7,6,12,10,11,9,0,4,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step428583 : Forces 13 101 15 [1,7,6,12,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step443080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443081⟩, True.intro⟩, step443082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394891 : Forces 13 101 14 [1,7,6,12,10,11,9,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428583
  decide +kernel

theorem step329564 : Forces 13 101 13 [1,7,6,12,10,11,9,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394891
  decide +kernel

theorem step329565 : Forces 13 101 13 [1,7,6,0,10,11,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329566 : Forces 13 101 13 [1,7,6,0,10,11,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step234293 : Forces 13 101 12 [1,7,6,0,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329565⟩, True.intro⟩, step329566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329567 : Forces 13 101 13 [1,7,6,0,10,0,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329568 : Forces 13 101 13 [1,7,6,12,10,0,9,11,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e318a),(5000,p 0x318c)] ?_
  decide +kernel

theorem step448879 : Forces 13 101 17 [1,7,6,0,10,12,9,11,4,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448880 : Forces 13 101 17 [1,7,6,16,10,12,9,11,4,0,3,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step448881 : Forces 13 101 17 [1,7,6,0,10,12,9,11,4,16,3,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step443083 : Forces 13 101 16 [1,7,6,0,10,12,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step448879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428584 : Forces 13 101 15 [1,7,6,0,10,12,9,11,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step443083
  decide +kernel

theorem step394892 : Forces 13 101 14 [1,7,6,0,10,12,9,11,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428584
  decide +kernel

theorem step329569 : Forces 13 101 13 [1,7,6,0,10,12,9,11,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394892
  decide +kernel

theorem step329570 : Forces 13 101 13 [1,7,6,0,10,0,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234294 : Forces 13 101 12 [1,7,6,0,10,0,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329568⟩, True.intro⟩, step329569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234295 : Forces 13 101 12 [1,7,6,0,10,0,9,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step153059 : Forces 13 101 11 [1,7,6,0,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234292⟩, True.intro⟩, step234293⟩, True.intro⟩, step234294⟩, True.intro⟩, step234295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234296 : Forces 13 101 12 [1,7,6,0,0,10,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step329571 : Forces 13 101 13 [1,7,6,11,0,10,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step443084 : Forces 13 101 16 [1,7,6,11,12,10,9,0,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443085 : Forces 13 101 16 [1,7,6,11,12,10,9,15,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step443086 : Forces 13 101 16 [1,7,6,11,12,10,9,0,4,15,3,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step428585 : Forces 13 101 15 [1,7,6,11,12,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step443084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443085⟩, True.intro⟩, step443086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394893 : Forces 13 101 14 [1,7,6,11,12,10,9,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428585
  decide +kernel

theorem step329572 : Forces 13 101 13 [1,7,6,11,12,10,9,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394893
  decide +kernel

theorem step329573 : Forces 13 101 13 [1,7,6,11,0,10,9,12,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step329574 : Forces 13 101 13 [1,7,6,11,0,10,9,0,4,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step234297 : Forces 13 101 12 [1,7,6,11,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329572⟩, True.intro⟩, True.intro⟩, step329573⟩, True.intro⟩, step329574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329575 : Forces 13 101 13 [1,7,6,0,11,10,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443087 : Forces 13 101 16 [1,7,6,12,11,10,9,0,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443088 : Forces 13 101 16 [1,7,6,12,11,10,9,15,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step443089 : Forces 13 101 16 [1,7,6,12,11,10,9,0,4,15,3,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step428586 : Forces 13 101 15 [1,7,6,12,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step443087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443088⟩, True.intro⟩, step443089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394894 : Forces 13 101 14 [1,7,6,12,11,10,9,0,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428586
  decide +kernel

theorem step329576 : Forces 13 101 13 [1,7,6,12,11,10,9,0,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394894
  decide +kernel

theorem step329577 : Forces 13 101 13 [1,7,6,0,11,10,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step329578 : Forces 13 101 13 [1,7,6,0,11,10,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step234298 : Forces 13 101 12 [1,7,6,0,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329577⟩, True.intro⟩, step329578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329579 : Forces 13 101 13 [1,7,6,0,0,10,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step329580 : Forces 13 101 13 [1,7,6,12,0,10,9,11,4,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step448882 : Forces 13 101 17 [1,7,6,0,12,10,9,11,4,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448883 : Forces 13 101 17 [1,7,6,16,12,10,9,11,4,0,3,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step448884 : Forces 13 101 17 [1,7,6,0,12,10,9,11,4,16,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step443090 : Forces 13 101 16 [1,7,6,0,12,10,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step448882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428587 : Forces 13 101 15 [1,7,6,0,12,10,9,11,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step443090
  decide +kernel

theorem step394895 : Forces 13 101 14 [1,7,6,0,12,10,9,11,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step428587
  decide +kernel

theorem step329581 : Forces 13 101 13 [1,7,6,0,12,10,9,11,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step394895
  decide +kernel

theorem step329582 : Forces 13 101 13 [1,7,6,0,0,10,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step234299 : Forces 13 101 12 [1,7,6,0,0,10,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329580⟩, step329581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234300 : Forces 13 101 12 [1,7,6,0,0,10,9,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step153060 : Forces 13 101 11 [1,7,6,0,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step234296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234297⟩, step234298⟩, True.intro⟩, True.intro⟩, step234299⟩, True.intro⟩, step234300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153061 : Forces 13 101 11 [1,7,6,0,0,0,9,10,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step153062 : Forces 13 101 11 [1,7,6,0,0,0,9,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step90000 : Forces 13 101 10 [1,7,6,0,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step153057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153058⟩, step153059⟩, step153060⟩, True.intro⟩, step153061⟩, True.intro⟩, step153062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90001 : Forces 13 101 10 [1,7,6,0,0,0,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step90002 : Forces 13 101 10 [1,7,6,0,0,0,0,0,4,9,3,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step43304 : Forces 13 101 9 [1,7,6,0,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step89996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step89997⟩, step89998⟩, step89999⟩, step90000⟩, step90001⟩, True.intro⟩, step90002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19360 : Forces 13 101 8 [1,7,6,0,0,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step43304
  decide +kernel

end Pure13L101
