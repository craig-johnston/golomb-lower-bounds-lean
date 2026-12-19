import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step121604 : Forces 13 101 11 [1,6,9,0,0,8,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step194027 : Forces 13 101 12 [1,6,9,10,0,8,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194028 : Forces 13 101 12 [1,6,9,10,11,8,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step194029 : Forces 13 101 12 [1,6,9,10,0,8,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194030 : Forces 13 101 12 [1,6,9,10,0,8,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194031 : Forces 13 101 12 [1,6,9,10,0,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121605 : Forces 13 101 11 [1,6,9,10,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194028⟩, True.intro⟩, step194029⟩, True.intro⟩, step194030⟩, step194031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194032 : Forces 13 101 12 [1,6,9,0,10,8,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step282780 : Forces 13 101 13 [1,6,9,11,10,8,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step282781 : Forces 13 101 13 [1,6,9,11,10,8,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282782 : Forces 13 101 13 [1,6,9,11,10,8,0,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step282783 : Forces 13 101 13 [1,6,9,11,10,8,0,4,0,12,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a041ce)] ?_
  decide +kernel

theorem step194033 : Forces 13 101 12 [1,6,9,11,10,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282781⟩, True.intro⟩, step282782⟩, step282783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194034 : Forces 13 101 12 [1,6,9,0,10,8,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194035 : Forces 13 101 12 [1,6,9,0,10,8,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194036 : Forces 13 101 12 [1,6,9,0,10,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121606 : Forces 13 101 11 [1,6,9,0,10,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194033⟩, True.intro⟩, True.intro⟩, step194034⟩, True.intro⟩, step194035⟩, step194036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194037 : Forces 13 101 12 [1,6,9,0,0,8,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step282784 : Forces 13 101 13 [1,6,9,11,0,8,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step282785 : Forces 13 101 13 [1,6,9,11,12,8,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step282786 : Forces 13 101 13 [1,6,9,11,0,8,10,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step282787 : Forces 13 101 13 [1,6,9,11,0,8,10,4,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194038 : Forces 13 101 12 [1,6,9,11,0,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282786⟩, step282787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282788 : Forces 13 101 13 [1,6,9,0,11,8,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step365326 : Forces 13 101 14 [1,6,9,12,11,8,10,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step365327 : Forces 13 101 14 [1,6,9,12,11,8,10,4,13,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step365328 : Forces 13 101 14 [1,6,9,12,11,8,10,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282789 : Forces 13 101 13 [1,6,9,12,11,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365327⟩, step365328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282790 : Forces 13 101 13 [1,6,9,0,11,8,10,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step282791 : Forces 13 101 13 [1,6,9,0,11,8,10,4,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194039 : Forces 13 101 12 [1,6,9,0,11,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282790⟩, step282791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194040 : Forces 13 101 12 [1,6,9,0,0,8,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194041 : Forces 13 101 12 [1,6,9,0,0,8,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121607 : Forces 13 101 11 [1,6,9,0,0,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194038⟩, step194039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194040⟩, step194041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194042 : Forces 13 101 12 [1,6,9,0,0,8,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step282792 : Forces 13 101 13 [1,6,9,11,0,8,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step282793 : Forces 13 101 13 [1,6,9,11,12,8,0,4,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step282794 : Forces 13 101 13 [1,6,9,11,0,8,12,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step282795 : Forces 13 101 13 [1,6,9,11,0,8,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194043 : Forces 13 101 12 [1,6,9,11,0,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282793⟩, True.intro⟩, step282794⟩, True.intro⟩, True.intro⟩, step282795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282796 : Forces 13 101 13 [1,6,9,0,11,8,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step365329 : Forces 13 101 14 [1,6,9,12,11,8,0,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365330 : Forces 13 101 14 [1,6,9,12,11,8,13,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step365331 : Forces 13 101 14 [1,6,9,12,11,8,0,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282797 : Forces 13 101 13 [1,6,9,12,11,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365330⟩, True.intro⟩, True.intro⟩, step365331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282798 : Forces 13 101 13 [1,6,9,0,11,8,12,4,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step282799 : Forces 13 101 13 [1,6,9,0,11,8,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194044 : Forces 13 101 12 [1,6,9,0,11,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282797⟩, True.intro⟩, True.intro⟩, step282798⟩, True.intro⟩, True.intro⟩, step282799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194045 : Forces 13 101 12 [1,6,9,0,0,8,11,4,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194046 : Forces 13 101 12 [1,6,9,0,0,8,0,4,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121608 : Forces 13 101 11 [1,6,9,0,0,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194043⟩, step194044⟩, True.intro⟩, step194045⟩, True.intro⟩, True.intro⟩, step194046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121609 : Forces 13 101 11 [1,6,9,0,0,8,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66371 : Forces 13 101 10 [1,6,9,0,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121605⟩, step121606⟩, True.intro⟩, step121607⟩, True.intro⟩, step121608⟩, step121609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121610 : Forces 13 101 11 [1,6,0,9,0,8,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step194047 : Forces 13 101 12 [1,6,10,9,0,8,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194048 : Forces 13 101 12 [1,6,10,9,11,8,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step194049 : Forces 13 101 12 [1,6,10,9,0,8,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step282800 : Forces 13 101 13 [1,6,10,9,0,8,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365332 : Forces 13 101 14 [1,6,10,9,12,8,0,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365333 : Forces 13 101 14 [1,6,10,9,12,8,13,4,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step365334 : Forces 13 101 14 [1,6,10,9,12,8,0,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282801 : Forces 13 101 13 [1,6,10,9,12,8,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365333⟩, True.intro⟩, True.intro⟩, step365334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282802 : Forces 13 101 13 [1,6,10,9,0,8,12,4,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282803 : Forces 13 101 13 [1,6,10,9,0,8,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194050 : Forces 13 101 12 [1,6,10,9,0,8,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282801⟩, True.intro⟩, step282802⟩, True.intro⟩, True.intro⟩, step282803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194051 : Forces 13 101 12 [1,6,10,9,0,8,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121611 : Forces 13 101 11 [1,6,10,9,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194048⟩, True.intro⟩, step194049⟩, True.intro⟩, step194050⟩, step194051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194052 : Forces 13 101 12 [1,6,0,9,10,8,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194053 : Forces 13 101 12 [1,6,11,9,10,8,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step194054 : Forces 13 101 12 [1,6,0,9,10,8,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step282804 : Forces 13 101 13 [1,6,0,9,10,8,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282805 : Forces 13 101 13 [1,6,12,9,10,8,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step282806 : Forces 13 101 13 [1,6,0,9,10,8,12,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282807 : Forces 13 101 13 [1,6,0,9,10,8,0,4,11,12,2,3] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step194055 : Forces 13 101 12 [1,6,0,9,10,8,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282806⟩, True.intro⟩, True.intro⟩, step282807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282808 : Forces 13 101 13 [1,6,0,9,10,8,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step282809 : Forces 13 101 13 [1,6,12,9,10,8,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step282810 : Forces 13 101 13 [1,6,0,9,10,8,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step282811 : Forces 13 101 13 [1,6,0,9,10,8,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194056 : Forces 13 101 12 [1,6,0,9,10,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282810⟩, True.intro⟩, step282811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121612 : Forces 13 101 11 [1,6,0,9,10,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194054⟩, True.intro⟩, step194055⟩, step194056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194057 : Forces 13 101 12 [1,6,0,9,0,8,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194058 : Forces 13 101 12 [1,6,11,9,0,8,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step282812 : Forces 13 101 13 [1,6,0,9,11,8,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282813 : Forces 13 101 13 [1,6,12,9,11,8,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step365335 : Forces 13 101 14 [1,6,0,9,11,8,10,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365336 : Forces 13 101 14 [1,6,13,9,11,8,10,4,12,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step365337 : Forces 13 101 14 [1,6,0,9,11,8,10,4,12,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282814 : Forces 13 101 13 [1,6,0,9,11,8,10,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282815 : Forces 13 101 13 [1,6,0,9,11,8,10,4,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194059 : Forces 13 101 12 [1,6,0,9,11,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282814⟩, step282815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282816 : Forces 13 101 13 [1,6,0,9,0,8,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282817 : Forces 13 101 13 [1,6,12,9,0,8,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step365338 : Forces 13 101 14 [1,6,0,9,12,8,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365339 : Forces 13 101 14 [1,6,13,9,12,8,10,4,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step365340 : Forces 13 101 14 [1,6,0,9,12,8,10,4,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282818 : Forces 13 101 13 [1,6,0,9,12,8,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282819 : Forces 13 101 13 [1,6,0,9,0,8,10,4,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194060 : Forces 13 101 12 [1,6,0,9,0,8,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282817⟩, True.intro⟩, step282818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282820 : Forces 13 101 13 [1,6,0,9,0,8,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step282821 : Forces 13 101 13 [1,6,12,9,0,8,10,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step435891 : Forces 13 101 16 [1,6,0,9,12,8,10,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435892 : Forces 13 101 16 [1,6,15,9,12,8,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step435893 : Forces 13 101 16 [1,6,0,9,12,8,10,4,15,11,2,3] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step412298 : Forces 13 101 15 [1,6,0,9,12,8,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365341 : Forces 13 101 14 [1,6,0,9,12,8,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412298
  decide +kernel

theorem step282822 : Forces 13 101 13 [1,6,0,9,12,8,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365341
  decide +kernel

theorem step282823 : Forces 13 101 13 [1,6,0,9,0,8,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194061 : Forces 13 101 12 [1,6,0,9,0,8,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282821⟩, True.intro⟩, step282822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121613 : Forces 13 101 11 [1,6,0,9,0,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194058⟩, True.intro⟩, step194059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194060⟩, step194061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194062 : Forces 13 101 12 [1,6,0,9,0,8,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step282824 : Forces 13 101 13 [1,6,11,9,0,8,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step282825 : Forces 13 101 13 [1,6,11,9,12,8,0,4,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step282826 : Forces 13 101 13 [1,6,11,9,0,8,12,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step282827 : Forces 13 101 13 [1,6,11,9,0,8,0,4,10,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194063 : Forces 13 101 12 [1,6,11,9,0,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282825⟩, True.intro⟩, step282826⟩, True.intro⟩, True.intro⟩, step282827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282828 : Forces 13 101 13 [1,6,0,9,11,8,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282829 : Forces 13 101 13 [1,6,12,9,11,8,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282830 : Forces 13 101 13 [1,6,0,9,11,8,12,4,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step282831 : Forces 13 101 13 [1,6,0,9,11,8,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194064 : Forces 13 101 12 [1,6,0,9,11,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282829⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282830⟩, True.intro⟩, True.intro⟩, step282831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282832 : Forces 13 101 13 [1,6,0,9,0,8,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282833 : Forces 13 101 13 [1,6,12,9,0,8,11,4,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step365342 : Forces 13 101 14 [1,6,0,9,12,8,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365343 : Forces 13 101 14 [1,6,13,9,12,8,11,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step365344 : Forces 13 101 14 [1,6,0,9,12,8,11,4,10,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282834 : Forces 13 101 13 [1,6,0,9,12,8,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282835 : Forces 13 101 13 [1,6,0,9,0,8,11,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194065 : Forces 13 101 12 [1,6,0,9,0,8,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282833⟩, True.intro⟩, step282834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194066 : Forces 13 101 12 [1,6,0,9,0,8,0,4,10,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step121614 : Forces 13 101 11 [1,6,0,9,0,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194063⟩, True.intro⟩, step194064⟩, True.intro⟩, step194065⟩, True.intro⟩, True.intro⟩, step194066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194067 : Forces 13 101 12 [1,6,0,9,0,8,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365345 : Forces 13 101 14 [1,6,11,9,0,8,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step412299 : Forces 13 101 15 [1,6,11,9,13,8,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step412300 : Forces 13 101 15 [1,6,11,9,13,8,14,4,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412301 : Forces 13 101 15 [1,6,11,9,13,8,0,4,14,10,2,3] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step365346 : Forces 13 101 14 [1,6,11,9,13,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412300⟩, True.intro⟩, step412301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365347 : Forces 13 101 14 [1,6,11,9,0,8,13,4,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step365348 : Forces 13 101 14 [1,6,11,9,0,8,0,4,13,10,2,3] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step282836 : Forces 13 101 13 [1,6,11,9,0,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365346⟩, True.intro⟩, step365347⟩, True.intro⟩, step365348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194068 : Forces 13 101 12 [1,6,11,9,0,8,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step282836
  decide +kernel

theorem step365349 : Forces 13 101 14 [1,6,0,9,11,8,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365350 : Forces 13 101 14 [1,6,13,9,11,8,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step412302 : Forces 13 101 15 [1,6,0,9,11,8,13,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step412303 : Forces 13 101 15 [1,6,14,9,11,8,13,4,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step412304 : Forces 13 101 15 [1,6,0,9,11,8,13,4,14,10,2,3] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step365351 : Forces 13 101 14 [1,6,0,9,11,8,13,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365352 : Forces 13 101 14 [1,6,0,9,11,8,0,4,13,10,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282837 : Forces 13 101 13 [1,6,0,9,11,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365351⟩, True.intro⟩, step365352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194069 : Forces 13 101 12 [1,6,0,9,11,8,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step282837
  decide +kernel

theorem step194070 : Forces 13 101 12 [1,6,0,9,0,8,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194071 : Forces 13 101 12 [1,6,0,9,0,8,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121615 : Forces 13 101 11 [1,6,0,9,0,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194068⟩, True.intro⟩, step194069⟩, True.intro⟩, step194070⟩, True.intro⟩, step194071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66372 : Forces 13 101 10 [1,6,0,9,0,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121611⟩, True.intro⟩, step121612⟩, True.intro⟩, step121613⟩, True.intro⟩, step121614⟩, step121615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121616 : Forces 13 101 11 [1,6,0,0,9,8,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step121617 : Forces 13 101 11 [1,6,10,0,9,8,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step194072 : Forces 13 101 12 [1,6,0,10,9,8,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194073 : Forces 13 101 12 [1,6,11,10,9,8,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step194074 : Forces 13 101 12 [1,6,0,10,9,8,11,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step282838 : Forces 13 101 13 [1,6,0,10,9,8,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282839 : Forces 13 101 13 [1,6,12,10,9,8,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step282840 : Forces 13 101 13 [1,6,0,10,9,8,12,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step282841 : Forces 13 101 13 [1,6,0,10,9,8,0,4,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194075 : Forces 13 101 12 [1,6,0,10,9,8,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282840⟩, True.intro⟩, True.intro⟩, step282841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282842 : Forces 13 101 13 [1,6,0,10,9,8,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step282843 : Forces 13 101 13 [1,6,12,10,9,8,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step282844 : Forces 13 101 13 [1,6,0,10,9,8,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step282845 : Forces 13 101 13 [1,6,0,10,9,8,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194076 : Forces 13 101 12 [1,6,0,10,9,8,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282844⟩, True.intro⟩, step282845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121618 : Forces 13 101 11 [1,6,0,10,9,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194074⟩, True.intro⟩, step194075⟩, step194076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194077 : Forces 13 101 12 [1,6,0,0,9,8,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194078 : Forces 13 101 12 [1,6,11,0,9,8,10,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step282846 : Forces 13 101 13 [1,6,0,11,9,8,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step282847 : Forces 13 101 13 [1,6,12,11,9,8,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step365353 : Forces 13 101 14 [1,6,0,11,9,8,10,4,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365354 : Forces 13 101 14 [1,6,13,11,9,8,10,4,12,0,2,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step365355 : Forces 13 101 14 [1,6,0,11,9,8,10,4,12,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282848 : Forces 13 101 13 [1,6,0,11,9,8,10,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step365353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282849 : Forces 13 101 13 [1,6,0,11,9,8,10,4,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194079 : Forces 13 101 12 [1,6,0,11,9,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step282846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282848⟩, step282849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282850 : Forces 13 101 13 [1,6,0,0,9,8,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282851 : Forces 13 101 13 [1,6,12,0,9,8,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step365356 : Forces 13 101 14 [1,6,0,12,9,8,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365357 : Forces 13 101 14 [1,6,13,12,9,8,10,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step365358 : Forces 13 101 14 [1,6,0,12,9,8,10,4,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282852 : Forces 13 101 13 [1,6,0,12,9,8,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282853 : Forces 13 101 13 [1,6,0,0,9,8,10,4,11,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194080 : Forces 13 101 12 [1,6,0,0,9,8,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282851⟩, step282852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282854 : Forces 13 101 13 [1,6,0,0,9,8,10,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step282855 : Forces 13 101 13 [1,6,12,0,9,8,10,4,0,11,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step435894 : Forces 13 101 16 [1,6,0,12,9,8,10,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435895 : Forces 13 101 16 [1,6,15,12,9,8,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step435896 : Forces 13 101 16 [1,6,0,12,9,8,10,4,15,11,2,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step412305 : Forces 13 101 15 [1,6,0,12,9,8,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365359 : Forces 13 101 14 [1,6,0,12,9,8,10,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step412305
  decide +kernel

theorem step282856 : Forces 13 101 13 [1,6,0,12,9,8,10,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365359
  decide +kernel

theorem step282857 : Forces 13 101 13 [1,6,0,0,9,8,10,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194081 : Forces 13 101 12 [1,6,0,0,9,8,10,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step282854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282855⟩, step282856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121619 : Forces 13 101 11 [1,6,0,0,9,8,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194078⟩, step194079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194080⟩, step194081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194082 : Forces 13 101 12 [1,6,0,0,9,8,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step194083 : Forces 13 101 12 [1,6,11,0,9,8,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step282858 : Forces 13 101 13 [1,6,0,11,9,8,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step365360 : Forces 13 101 14 [1,6,12,11,9,8,0,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365361 : Forces 13 101 14 [1,6,12,11,9,8,13,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step365362 : Forces 13 101 14 [1,6,12,11,9,8,0,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step282859 : Forces 13 101 13 [1,6,12,11,9,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365361⟩, True.intro⟩, True.intro⟩, step365362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282860 : Forces 13 101 13 [1,6,0,11,9,8,12,4,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step282861 : Forces 13 101 13 [1,6,0,11,9,8,0,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194084 : Forces 13 101 12 [1,6,0,11,9,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282860⟩, True.intro⟩, True.intro⟩, step282861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282862 : Forces 13 101 13 [1,6,0,0,9,8,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282863 : Forces 13 101 13 [1,6,12,0,9,8,11,4,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step365363 : Forces 13 101 14 [1,6,0,12,9,8,11,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365364 : Forces 13 101 14 [1,6,13,12,9,8,11,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step365365 : Forces 13 101 14 [1,6,0,12,9,8,11,4,10,13,2,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step282864 : Forces 13 101 13 [1,6,0,12,9,8,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282865 : Forces 13 101 13 [1,6,0,0,9,8,11,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194085 : Forces 13 101 12 [1,6,0,0,9,8,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282863⟩, step282864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194086 : Forces 13 101 12 [1,6,0,0,9,8,0,4,10,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step121620 : Forces 13 101 11 [1,6,0,0,9,8,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194083⟩, step194084⟩, True.intro⟩, True.intro⟩, step194085⟩, True.intro⟩, True.intro⟩, step194086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194087 : Forces 13 101 12 [1,6,0,0,9,8,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step194088 : Forces 13 101 12 [1,6,11,0,9,8,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step365366 : Forces 13 101 14 [1,6,0,11,9,8,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365367 : Forces 13 101 14 [1,6,13,11,9,8,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step365368 : Forces 13 101 14 [1,6,0,11,9,8,13,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step365369 : Forces 13 101 14 [1,6,0,11,9,8,0,4,13,10,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step282866 : Forces 13 101 13 [1,6,0,11,9,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365367⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365368⟩, True.intro⟩, step365369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194089 : Forces 13 101 12 [1,6,0,11,9,8,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step282866
  decide +kernel

theorem step194090 : Forces 13 101 12 [1,6,0,0,9,8,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194091 : Forces 13 101 12 [1,6,0,0,9,8,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121621 : Forces 13 101 11 [1,6,0,0,9,8,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194088⟩, step194089⟩, True.intro⟩, True.intro⟩, step194090⟩, True.intro⟩, step194091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66373 : Forces 13 101 10 [1,6,0,0,9,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121617⟩, step121618⟩, True.intro⟩, True.intro⟩, step121619⟩, True.intro⟩, step121620⟩, step121621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121622 : Forces 13 101 11 [1,6,0,0,0,8,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step121623 : Forces 13 101 11 [1,6,10,0,0,8,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step194092 : Forces 13 101 12 [1,6,0,10,0,8,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194093 : Forces 13 101 12 [1,6,11,10,0,8,9,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step194094 : Forces 13 101 12 [1,6,0,10,11,8,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step282867 : Forces 13 101 13 [1,6,0,10,0,8,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step412306 : Forces 13 101 15 [1,6,12,10,0,8,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412307 : Forces 13 101 15 [1,6,12,10,14,8,9,4,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step412308 : Forces 13 101 15 [1,6,12,10,0,8,9,4,11,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step365370 : Forces 13 101 14 [1,6,12,10,0,8,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282868 : Forces 13 101 13 [1,6,12,10,0,8,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365370
  decide +kernel

theorem step412309 : Forces 13 101 15 [1,6,0,10,12,8,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412310 : Forces 13 101 15 [1,6,14,10,12,8,9,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412311 : Forces 13 101 15 [1,6,0,10,12,8,9,4,11,14,2,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step365371 : Forces 13 101 14 [1,6,0,10,12,8,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282869 : Forces 13 101 13 [1,6,0,10,12,8,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365371
  decide +kernel

theorem step282870 : Forces 13 101 13 [1,6,0,10,0,8,9,4,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194095 : Forces 13 101 12 [1,6,0,10,0,8,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282868⟩, True.intro⟩, step282869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194096 : Forces 13 101 12 [1,6,0,10,0,8,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121624 : Forces 13 101 11 [1,6,0,10,0,8,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194093⟩, True.intro⟩, step194094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194095⟩, step194096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194097 : Forces 13 101 12 [1,6,0,0,10,8,9,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194098 : Forces 13 101 12 [1,6,11,0,10,8,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step194099 : Forces 13 101 12 [1,6,0,11,10,8,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step282871 : Forces 13 101 13 [1,6,0,0,10,8,9,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282872 : Forces 13 101 13 [1,6,12,0,10,8,9,4,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step412312 : Forces 13 101 15 [1,6,0,12,10,8,9,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412313 : Forces 13 101 15 [1,6,14,12,10,8,9,4,11,0,2,3] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step412314 : Forces 13 101 15 [1,6,0,12,10,8,9,4,11,14,2,3] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step365372 : Forces 13 101 14 [1,6,0,12,10,8,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282873 : Forces 13 101 13 [1,6,0,12,10,8,9,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step365372
  decide +kernel

theorem step282874 : Forces 13 101 13 [1,6,0,0,10,8,9,4,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194100 : Forces 13 101 12 [1,6,0,0,10,8,9,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step282871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282872⟩, step282873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194101 : Forces 13 101 12 [1,6,0,0,10,8,9,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121625 : Forces 13 101 11 [1,6,0,0,10,8,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194098⟩, step194099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194100⟩, step194101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194102 : Forces 13 101 12 [1,6,0,0,0,8,9,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step194103 : Forces 13 101 12 [1,6,11,0,0,8,9,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step282875 : Forces 13 101 13 [1,6,0,11,0,8,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282876 : Forces 13 101 13 [1,6,12,11,0,8,9,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step282877 : Forces 13 101 13 [1,6,0,11,12,8,9,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step282878 : Forces 13 101 13 [1,6,0,11,0,8,9,4,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194104 : Forces 13 101 12 [1,6,0,11,0,8,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282876⟩, True.intro⟩, step282877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282879 : Forces 13 101 13 [1,6,0,0,11,8,9,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282880 : Forces 13 101 13 [1,6,12,0,11,8,9,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step282881 : Forces 13 101 13 [1,6,0,12,11,8,9,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step282882 : Forces 13 101 13 [1,6,0,0,11,8,9,4,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194105 : Forces 13 101 12 [1,6,0,0,11,8,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step282879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282880⟩, step282881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194106 : Forces 13 101 12 [1,6,0,0,0,8,9,4,10,11,2,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step121626 : Forces 13 101 11 [1,6,0,0,0,8,9,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194103⟩, step194104⟩, step194105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121627 : Forces 13 101 11 [1,6,0,0,0,8,9,4,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step66374 : Forces 13 101 10 [1,6,0,0,0,8,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121623⟩, step121624⟩, step121625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121626⟩, step121627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121628 : Forces 13 101 11 [1,6,0,0,0,8,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step194107 : Forces 13 101 12 [1,6,10,0,0,8,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step282883 : Forces 13 101 13 [1,6,10,11,0,8,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412315 : Forces 13 101 15 [1,6,10,11,12,8,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412316 : Forces 13 101 15 [1,6,10,11,12,8,14,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step412317 : Forces 13 101 15 [1,6,10,11,12,8,0,4,9,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365373 : Forces 13 101 14 [1,6,10,11,12,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412316⟩, True.intro⟩, True.intro⟩, step412317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282884 : Forces 13 101 13 [1,6,10,11,12,8,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365373
  decide +kernel

theorem step282885 : Forces 13 101 13 [1,6,10,11,0,8,12,4,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282886 : Forces 13 101 13 [1,6,10,11,0,8,0,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194108 : Forces 13 101 12 [1,6,10,11,0,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282884⟩, True.intro⟩, step282885⟩, True.intro⟩, True.intro⟩, step282886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282887 : Forces 13 101 13 [1,6,10,0,11,8,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step412318 : Forces 13 101 15 [1,6,10,12,11,8,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412319 : Forces 13 101 15 [1,6,10,12,11,8,14,4,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step412320 : Forces 13 101 15 [1,6,10,12,11,8,0,4,9,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365374 : Forces 13 101 14 [1,6,10,12,11,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412319⟩, True.intro⟩, True.intro⟩, step412320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282888 : Forces 13 101 13 [1,6,10,12,11,8,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365374
  decide +kernel

theorem step282889 : Forces 13 101 13 [1,6,10,0,11,8,12,4,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step282890 : Forces 13 101 13 [1,6,10,0,11,8,0,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194109 : Forces 13 101 12 [1,6,10,0,11,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282888⟩, True.intro⟩, True.intro⟩, step282889⟩, True.intro⟩, True.intro⟩, step282890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282891 : Forces 13 101 13 [1,6,10,0,0,8,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step412321 : Forces 13 101 15 [1,6,10,12,0,8,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412322 : Forces 13 101 15 [1,6,10,12,14,8,11,4,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step412323 : Forces 13 101 15 [1,6,10,12,0,8,11,4,9,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365375 : Forces 13 101 14 [1,6,10,12,0,8,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282892 : Forces 13 101 13 [1,6,10,12,0,8,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365375
  decide +kernel

theorem step412324 : Forces 13 101 15 [1,6,10,0,12,8,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412325 : Forces 13 101 15 [1,6,10,14,12,8,11,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412326 : Forces 13 101 15 [1,6,10,0,12,8,11,4,9,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365376 : Forces 13 101 14 [1,6,10,0,12,8,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282893 : Forces 13 101 13 [1,6,10,0,12,8,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365376
  decide +kernel

theorem step282894 : Forces 13 101 13 [1,6,10,0,0,8,11,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194110 : Forces 13 101 12 [1,6,10,0,0,8,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step282892⟩, step282893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194111 : Forces 13 101 12 [1,6,10,0,0,8,0,4,9,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121629 : Forces 13 101 11 [1,6,10,0,0,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194108⟩, step194109⟩, True.intro⟩, step194110⟩, True.intro⟩, True.intro⟩, step194111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194112 : Forces 13 101 12 [1,6,0,10,0,8,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step282895 : Forces 13 101 13 [1,6,11,10,0,8,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step412327 : Forces 13 101 15 [1,6,11,10,12,8,0,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step412328 : Forces 13 101 15 [1,6,11,10,12,8,14,4,9,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step412329 : Forces 13 101 15 [1,6,11,10,12,8,0,4,9,14,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step365377 : Forces 13 101 14 [1,6,11,10,12,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412328⟩, True.intro⟩, True.intro⟩, step412329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282896 : Forces 13 101 13 [1,6,11,10,12,8,0,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365377
  decide +kernel

theorem step412330 : Forces 13 101 15 [1,6,11,10,0,8,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412331 : Forces 13 101 15 [1,6,11,10,14,8,12,4,9,0,2,3] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step412332 : Forces 13 101 15 [1,6,11,10,0,8,12,4,9,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step365378 : Forces 13 101 14 [1,6,11,10,0,8,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282897 : Forces 13 101 13 [1,6,11,10,0,8,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365378
  decide +kernel

theorem step282898 : Forces 13 101 13 [1,6,11,10,0,8,0,4,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194113 : Forces 13 101 12 [1,6,11,10,0,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282896⟩, True.intro⟩, step282897⟩, True.intro⟩, True.intro⟩, step282898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282899 : Forces 13 101 13 [1,6,0,10,11,8,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282900 : Forces 13 101 13 [1,6,12,10,11,8,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step412333 : Forces 13 101 15 [1,6,0,10,11,8,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412334 : Forces 13 101 15 [1,6,14,10,11,8,12,4,9,0,2,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step412335 : Forces 13 101 15 [1,6,0,10,11,8,12,4,9,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365379 : Forces 13 101 14 [1,6,0,10,11,8,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282901 : Forces 13 101 13 [1,6,0,10,11,8,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365379
  decide +kernel

theorem step282902 : Forces 13 101 13 [1,6,0,10,11,8,0,4,9,12,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step194114 : Forces 13 101 12 [1,6,0,10,11,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282901⟩, True.intro⟩, True.intro⟩, step282902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282903 : Forces 13 101 13 [1,6,0,10,0,8,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282904 : Forces 13 101 13 [1,6,12,10,0,8,11,4,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step412336 : Forces 13 101 15 [1,6,0,10,12,8,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412337 : Forces 13 101 15 [1,6,14,10,12,8,11,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step412338 : Forces 13 101 15 [1,6,0,10,12,8,11,4,9,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365380 : Forces 13 101 14 [1,6,0,10,12,8,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282905 : Forces 13 101 13 [1,6,0,10,12,8,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365380
  decide +kernel

theorem step282906 : Forces 13 101 13 [1,6,0,10,0,8,11,4,9,12,2,3] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step194115 : Forces 13 101 12 [1,6,0,10,0,8,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282904⟩, True.intro⟩, step282905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194116 : Forces 13 101 12 [1,6,0,10,0,8,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121630 : Forces 13 101 11 [1,6,0,10,0,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194113⟩, True.intro⟩, step194114⟩, True.intro⟩, step194115⟩, True.intro⟩, True.intro⟩, step194116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194117 : Forces 13 101 12 [1,6,0,0,10,8,0,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step194118 : Forces 13 101 12 [1,6,11,0,10,8,0,4,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step282907 : Forces 13 101 13 [1,6,0,11,10,8,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step282908 : Forces 13 101 13 [1,6,12,11,10,8,0,4,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step412339 : Forces 13 101 15 [1,6,0,11,10,8,12,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412340 : Forces 13 101 15 [1,6,14,11,10,8,12,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412341 : Forces 13 101 15 [1,6,0,11,10,8,12,4,9,14,2,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step365381 : Forces 13 101 14 [1,6,0,11,10,8,12,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282909 : Forces 13 101 13 [1,6,0,11,10,8,12,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365381
  decide +kernel

theorem step282910 : Forces 13 101 13 [1,6,0,11,10,8,0,4,9,12,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step194119 : Forces 13 101 12 [1,6,0,11,10,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282909⟩, True.intro⟩, True.intro⟩, step282910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282911 : Forces 13 101 13 [1,6,0,0,10,8,11,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282912 : Forces 13 101 13 [1,6,12,0,10,8,11,4,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step412342 : Forces 13 101 15 [1,6,0,12,10,8,11,4,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412343 : Forces 13 101 15 [1,6,14,12,10,8,11,4,9,0,2,3] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step412344 : Forces 13 101 15 [1,6,0,12,10,8,11,4,9,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365382 : Forces 13 101 14 [1,6,0,12,10,8,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step412342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282913 : Forces 13 101 13 [1,6,0,12,10,8,11,4,9,0,2,3] [] Required := by
  refine advance 7 9 ?_ step365382
  decide +kernel

theorem step282914 : Forces 13 101 13 [1,6,0,0,10,8,11,4,9,12,2,3] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step194120 : Forces 13 101 12 [1,6,0,0,10,8,11,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282912⟩, step282913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194121 : Forces 13 101 12 [1,6,0,0,10,8,0,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121631 : Forces 13 101 11 [1,6,0,0,10,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194118⟩, step194119⟩, True.intro⟩, True.intro⟩, step194120⟩, True.intro⟩, True.intro⟩, step194121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194122 : Forces 13 101 12 [1,6,0,0,0,8,10,4,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step194123 : Forces 13 101 12 [1,6,11,0,0,8,10,4,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step282915 : Forces 13 101 13 [1,6,0,11,0,8,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step282916 : Forces 13 101 13 [1,6,12,11,0,8,10,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step282917 : Forces 13 101 13 [1,6,0,11,12,8,10,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step282918 : Forces 13 101 13 [1,6,0,11,0,8,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194124 : Forces 13 101 12 [1,6,0,11,0,8,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282916⟩, True.intro⟩, step282917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282919 : Forces 13 101 13 [1,6,0,0,11,8,10,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step282920 : Forces 13 101 13 [1,6,12,0,11,8,10,4,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step282921 : Forces 13 101 13 [1,6,0,12,11,8,10,4,9,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step282922 : Forces 13 101 13 [1,6,0,0,11,8,10,4,9,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194125 : Forces 13 101 12 [1,6,0,0,11,8,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step282919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step282920⟩, step282921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step282922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194126 : Forces 13 101 12 [1,6,0,0,0,8,10,4,9,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step121632 : Forces 13 101 11 [1,6,0,0,0,8,10,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step194122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194123⟩, step194124⟩, step194125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121633 : Forces 13 101 11 [1,6,0,0,0,8,0,4,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step66375 : Forces 13 101 10 [1,6,0,0,0,8,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121629⟩, step121630⟩, step121631⟩, True.intro⟩, step121632⟩, True.intro⟩, True.intro⟩, step121633⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
