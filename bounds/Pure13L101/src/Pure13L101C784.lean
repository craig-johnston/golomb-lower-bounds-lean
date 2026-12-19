import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31730 : Forces 13 101 9 [1,3,0,5,0,6,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step31731 : Forces 13 101 9 [1,3,8,5,0,6,0,0,0,0,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x6534d11ce61a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step122976 : Forces 13 101 11 [1,3,0,5,8,6,0,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step122977 : Forces 13 101 11 [1,3,10,5,8,6,0,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step196515 : Forces 13 101 12 [1,3,0,5,8,6,10,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step196516 : Forces 13 101 12 [1,3,11,5,8,6,10,0,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step196517 : Forces 13 101 12 [1,3,0,5,8,6,10,11,0,0,7,2] [] Required := by
  refine priced 9998 [(833,p 0x32c94940949c4a4c34618830c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step285810 : Forces 13 101 13 [1,3,0,5,8,6,10,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285811 : Forces 13 101 13 [1,3,12,5,8,6,10,0,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step285812 : Forces 13 101 13 [1,3,0,5,8,6,10,12,11,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step285813 : Forces 13 101 13 [1,3,0,5,8,6,10,0,11,12,7,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step196518 : Forces 13 101 12 [1,3,0,5,8,6,10,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step285810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285812⟩, True.intro⟩, step285813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285814 : Forces 13 101 13 [1,3,0,5,8,6,10,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step285815 : Forces 13 101 13 [1,3,12,5,8,6,10,0,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step436138 : Forces 13 101 16 [1,3,0,5,8,6,10,12,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436139 : Forces 13 101 16 [1,3,15,5,8,6,10,12,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step449603 : Forces 13 101 18 [1,3,0,5,8,6,10,12,15,11,7,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449604 : Forces 13 101 18 [1,3,17,5,8,6,10,12,15,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step445838 : Forces 13 101 17 [1,3,0,5,8,6,10,12,15,11,7,2] [] Required := by
  refine splitGap ?_ step449603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436140 : Forces 13 101 16 [1,3,0,5,8,6,10,12,15,11,7,2] [] Required := by
  refine advance 5 7 ?_ step445838
  decide +kernel

theorem step413046 : Forces 13 101 15 [1,3,0,5,8,6,10,12,0,11,7,2] [] Required := by
  refine splitGap ?_ step436138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366797 : Forces 13 101 14 [1,3,0,5,8,6,10,12,0,11,7,2] [] Required := by
  refine advance 4 6 ?_ step413046
  decide +kernel

theorem step285816 : Forces 13 101 13 [1,3,0,5,8,6,10,12,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step366797
  decide +kernel

theorem step436141 : Forces 13 101 16 [1,3,0,5,8,6,10,0,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436142 : Forces 13 101 16 [1,3,15,5,8,6,10,0,12,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step449605 : Forces 13 101 18 [1,3,0,5,8,6,10,15,12,11,7,2] [17] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step449606 : Forces 13 101 18 [1,3,17,5,8,6,10,15,12,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step445839 : Forces 13 101 17 [1,3,0,5,8,6,10,15,12,11,7,2] [] Required := by
  refine splitGap ?_ step449605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436143 : Forces 13 101 16 [1,3,0,5,8,6,10,15,12,11,7,2] [] Required := by
  refine advance 5 7 ?_ step445839
  decide +kernel

theorem step413047 : Forces 13 101 15 [1,3,0,5,8,6,10,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step436141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366798 : Forces 13 101 14 [1,3,0,5,8,6,10,0,12,11,7,2] [] Required := by
  refine advance 4 6 ?_ step413047
  decide +kernel

theorem step285817 : Forces 13 101 13 [1,3,0,5,8,6,10,0,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step366798
  decide +kernel

theorem step196519 : Forces 13 101 12 [1,3,0,5,8,6,10,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step285814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285816⟩, step285817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122978 : Forces 13 101 11 [1,3,0,5,8,6,10,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step196515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196517⟩, step196518⟩, step196519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196520 : Forces 13 101 12 [1,3,0,5,8,6,0,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step196521 : Forces 13 101 12 [1,3,11,5,8,6,0,10,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step196522 : Forces 13 101 12 [1,3,0,5,8,6,11,10,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x32c98940949c4a4c34618830c2),(1667,p 0x2a4a52)] ?_
  decide +kernel

theorem step196523 : Forces 13 101 12 [1,3,0,5,8,6,0,10,11,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839441c834618830c2),(1667,p 0xa52839ce)] ?_
  decide +kernel

theorem step285818 : Forces 13 101 13 [1,3,0,5,8,6,0,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step285819 : Forces 13 101 13 [1,3,12,5,8,6,0,10,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step285820 : Forces 13 101 13 [1,3,0,5,8,6,12,10,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step436144 : Forces 13 101 16 [1,3,0,5,8,6,0,10,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436145 : Forces 13 101 16 [1,3,15,5,8,6,0,10,12,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step445840 : Forces 13 101 17 [1,3,0,5,8,6,15,10,12,11,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445841 : Forces 13 101 17 [1,3,16,5,8,6,15,10,12,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step436146 : Forces 13 101 16 [1,3,0,5,8,6,15,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step445840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413048 : Forces 13 101 15 [1,3,0,5,8,6,0,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step436144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366799 : Forces 13 101 14 [1,3,0,5,8,6,0,10,12,11,7,2] [] Required := by
  refine advance 4 6 ?_ step413048
  decide +kernel

theorem step285821 : Forces 13 101 13 [1,3,0,5,8,6,0,10,12,11,7,2] [] Required := by
  refine advance 3 5 ?_ step366799
  decide +kernel

theorem step196524 : Forces 13 101 12 [1,3,0,5,8,6,0,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step285818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285820⟩, True.intro⟩, step285821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122979 : Forces 13 101 11 [1,3,0,5,8,6,0,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step196520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196522⟩, True.intro⟩, step196523⟩, step196524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196525 : Forces 13 101 12 [1,3,0,5,8,6,0,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step196526 : Forces 13 101 12 [1,3,11,5,8,6,0,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step285822 : Forces 13 101 13 [1,3,0,5,8,6,11,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285823 : Forces 13 101 13 [1,3,12,5,8,6,11,0,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step285824 : Forces 13 101 13 [1,3,0,5,8,6,11,12,10,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step285825 : Forces 13 101 13 [1,3,0,5,8,6,11,0,10,12,7,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step196527 : Forces 13 101 12 [1,3,0,5,8,6,11,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step285822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285824⟩, True.intro⟩, step285825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285826 : Forces 13 101 13 [1,3,0,5,8,6,0,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285827 : Forces 13 101 13 [1,3,12,5,8,6,0,11,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step285828 : Forces 13 101 13 [1,3,0,5,8,6,12,11,10,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520528e34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step285829 : Forces 13 101 13 [1,3,0,5,8,6,0,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196528 : Forces 13 101 12 [1,3,0,5,8,6,0,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step285826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285828⟩, True.intro⟩, True.intro⟩, step285829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285830 : Forces 13 101 13 [1,3,0,5,8,6,0,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step285831 : Forces 13 101 13 [1,3,12,5,8,6,0,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step285832 : Forces 13 101 13 [1,3,0,5,8,6,12,0,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step436147 : Forces 13 101 16 [1,3,0,5,8,6,0,12,10,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436148 : Forces 13 101 16 [1,3,15,5,8,6,0,12,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step436149 : Forces 13 101 16 [1,3,0,5,8,6,15,12,10,11,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step413049 : Forces 13 101 15 [1,3,0,5,8,6,0,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step436147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366800 : Forces 13 101 14 [1,3,0,5,8,6,0,12,10,11,7,2] [] Required := by
  refine advance 4 6 ?_ step413049
  decide +kernel

theorem step285833 : Forces 13 101 13 [1,3,0,5,8,6,0,12,10,11,7,2] [] Required := by
  refine advance 3 5 ?_ step366800
  decide +kernel

theorem step196529 : Forces 13 101 12 [1,3,0,5,8,6,0,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step285830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285832⟩, step285833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122980 : Forces 13 101 11 [1,3,0,5,8,6,0,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step196525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196527⟩, step196528⟩, True.intro⟩, step196529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122981 : Forces 13 101 11 [1,3,0,5,8,6,0,0,0,10,7,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step67234 : Forces 13 101 10 [1,3,0,5,8,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step122976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122978⟩, step122979⟩, step122980⟩, step122981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31732 : Forces 13 101 9 [1,3,0,5,8,6,0,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67234
  decide +kernel

theorem step122982 : Forces 13 101 11 [1,3,0,5,0,6,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step122983 : Forces 13 101 11 [1,3,10,5,0,6,8,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step196530 : Forces 13 101 12 [1,3,0,5,10,6,8,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step196531 : Forces 13 101 12 [1,3,11,5,10,6,8,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step285834 : Forces 13 101 13 [1,3,0,5,10,6,8,11,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step285835 : Forces 13 101 13 [1,3,12,5,10,6,8,11,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step366801 : Forces 13 101 14 [1,3,0,5,10,6,8,11,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366802 : Forces 13 101 14 [1,3,13,5,10,6,8,11,12,0,7,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step366803 : Forces 13 101 14 [1,3,0,5,10,6,8,11,12,13,7,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step285836 : Forces 13 101 13 [1,3,0,5,10,6,8,11,12,0,7,2] [] Required := by
  refine splitGap ?_ step366801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285837 : Forces 13 101 13 [1,3,0,5,10,6,8,11,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step196532 : Forces 13 101 12 [1,3,0,5,10,6,8,11,0,0,7,2] [] Required := by
  refine splitGap ?_ step285834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285836⟩, step285837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285838 : Forces 13 101 13 [1,3,0,5,10,6,8,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285839 : Forces 13 101 13 [1,3,12,5,10,6,8,0,11,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step366804 : Forces 13 101 14 [1,3,0,5,10,6,8,12,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366805 : Forces 13 101 14 [1,3,13,5,10,6,8,12,11,0,7,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step366806 : Forces 13 101 14 [1,3,0,5,10,6,8,12,11,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step285840 : Forces 13 101 13 [1,3,0,5,10,6,8,12,11,0,7,2] [] Required := by
  refine splitGap ?_ step366804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285841 : Forces 13 101 13 [1,3,0,5,10,6,8,0,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step196533 : Forces 13 101 12 [1,3,0,5,10,6,8,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step285838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285840⟩, True.intro⟩, step285841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285842 : Forces 13 101 13 [1,3,0,5,10,6,8,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step285843 : Forces 13 101 13 [1,3,12,5,10,6,8,0,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step285844 : Forces 13 101 13 [1,3,0,5,10,6,8,12,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step366807 : Forces 13 101 14 [1,3,0,5,10,6,8,0,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step366808 : Forces 13 101 14 [1,3,13,5,10,6,8,0,12,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step366809 : Forces 13 101 14 [1,3,0,5,10,6,8,13,12,11,7,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step285845 : Forces 13 101 13 [1,3,0,5,10,6,8,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step366807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196534 : Forces 13 101 12 [1,3,0,5,10,6,8,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step285842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285844⟩, step285845⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122984 : Forces 13 101 11 [1,3,0,5,10,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step196530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196532⟩, step196533⟩, step196534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196535 : Forces 13 101 12 [1,3,0,5,0,6,8,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196536 : Forces 13 101 12 [1,3,11,5,0,6,8,10,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step285846 : Forces 13 101 13 [1,3,0,5,11,6,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step285847 : Forces 13 101 13 [1,3,12,5,11,6,8,10,0,0,7,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step285848 : Forces 13 101 13 [1,3,0,5,11,6,8,10,12,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step366810 : Forces 13 101 14 [1,3,0,5,11,6,8,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step366811 : Forces 13 101 14 [1,3,13,5,11,6,8,10,0,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366812 : Forces 13 101 14 [1,3,0,5,11,6,8,10,13,12,7,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step285849 : Forces 13 101 13 [1,3,0,5,11,6,8,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step366810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196537 : Forces 13 101 12 [1,3,0,5,11,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step285846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285848⟩, step285849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285850 : Forces 13 101 13 [1,3,0,5,0,6,8,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285851 : Forces 13 101 13 [1,3,12,5,0,6,8,10,11,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step285852 : Forces 13 101 13 [1,3,0,5,12,6,8,10,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step285853 : Forces 13 101 13 [1,3,0,5,0,6,8,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196538 : Forces 13 101 12 [1,3,0,5,0,6,8,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step285850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285851⟩, True.intro⟩, step285852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196539 : Forces 13 101 12 [1,3,0,5,0,6,8,10,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step122985 : Forces 13 101 11 [1,3,0,5,0,6,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step196535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196536⟩, True.intro⟩, step196537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196538⟩, step196539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196540 : Forces 13 101 12 [1,3,0,5,0,6,8,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step196541 : Forces 13 101 12 [1,3,11,5,0,6,8,0,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step285854 : Forces 13 101 13 [1,3,0,5,11,6,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285855 : Forces 13 101 13 [1,3,12,5,11,6,8,0,10,0,7,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step285856 : Forces 13 101 13 [1,3,0,5,11,6,8,12,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step285857 : Forces 13 101 13 [1,3,0,5,11,6,8,0,10,12,7,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step196542 : Forces 13 101 12 [1,3,0,5,11,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step285854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285856⟩, True.intro⟩, step285857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285858 : Forces 13 101 13 [1,3,0,5,0,6,8,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285859 : Forces 13 101 13 [1,3,12,5,0,6,8,11,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step366813 : Forces 13 101 14 [1,3,0,5,12,6,8,11,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366814 : Forces 13 101 14 [1,3,13,5,12,6,8,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step366815 : Forces 13 101 14 [1,3,0,5,12,6,8,11,10,13,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step285860 : Forces 13 101 13 [1,3,0,5,12,6,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step366813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285861 : Forces 13 101 13 [1,3,0,5,0,6,8,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196543 : Forces 13 101 12 [1,3,0,5,0,6,8,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step285858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285859⟩, True.intro⟩, step285860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285862 : Forces 13 101 13 [1,3,0,5,0,6,8,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285863 : Forces 13 101 13 [1,3,12,5,0,6,8,0,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step285864 : Forces 13 101 13 [1,3,0,5,12,6,8,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step285865 : Forces 13 101 13 [1,3,0,5,0,6,8,12,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step196544 : Forces 13 101 12 [1,3,0,5,0,6,8,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step285862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285863⟩, True.intro⟩, step285864⟩, True.intro⟩, True.intro⟩, step285865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122986 : Forces 13 101 11 [1,3,0,5,0,6,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step196540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196541⟩, True.intro⟩, step196542⟩, True.intro⟩, True.intro⟩, step196543⟩, True.intro⟩, step196544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196545 : Forces 13 101 12 [1,3,0,5,0,6,8,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step196546 : Forces 13 101 12 [1,3,11,5,0,6,8,0,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196547 : Forces 13 101 12 [1,3,0,5,11,6,8,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step196548 : Forces 13 101 12 [1,3,0,5,0,6,8,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step285866 : Forces 13 101 13 [1,3,0,5,0,6,8,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285867 : Forces 13 101 13 [1,3,12,5,0,6,8,0,11,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285868 : Forces 13 101 13 [1,3,0,5,12,6,8,0,11,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step366816 : Forces 13 101 14 [1,3,0,5,0,6,8,12,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366817 : Forces 13 101 14 [1,3,13,5,0,6,8,12,11,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366818 : Forces 13 101 14 [1,3,0,5,13,6,8,12,11,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step285869 : Forces 13 101 13 [1,3,0,5,0,6,8,12,11,10,7,2] [] Required := by
  refine splitGap ?_ step366816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366817⟩, True.intro⟩, step366818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196549 : Forces 13 101 12 [1,3,0,5,0,6,8,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step285866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285867⟩, True.intro⟩, step285868⟩, True.intro⟩, True.intro⟩, step285869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122987 : Forces 13 101 11 [1,3,0,5,0,6,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step196545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196546⟩, True.intro⟩, step196547⟩, True.intro⟩, True.intro⟩, step196548⟩, step196549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67235 : Forces 13 101 10 [1,3,0,5,0,6,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step122982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122983⟩, True.intro⟩, step122984⟩, True.intro⟩, True.intro⟩, step122985⟩, step122986⟩, step122987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31733 : Forces 13 101 9 [1,3,0,5,0,6,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67235
  decide +kernel

theorem step122988 : Forces 13 101 11 [1,3,0,5,0,6,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122989 : Forces 13 101 11 [1,3,10,5,0,6,0,8,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step196550 : Forces 13 101 12 [1,3,0,5,10,6,0,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step196551 : Forces 13 101 12 [1,3,11,5,10,6,0,8,0,0,7,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step285870 : Forces 13 101 13 [1,3,0,5,10,6,11,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step285871 : Forces 13 101 13 [1,3,12,5,10,6,11,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step366819 : Forces 13 101 14 [1,3,0,5,10,6,11,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366820 : Forces 13 101 14 [1,3,13,5,10,6,11,8,12,0,7,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step366821 : Forces 13 101 14 [1,3,0,5,10,6,11,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step285872 : Forces 13 101 13 [1,3,0,5,10,6,11,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step366819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285873 : Forces 13 101 13 [1,3,0,5,10,6,11,8,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step196552 : Forces 13 101 12 [1,3,0,5,10,6,11,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step285870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285872⟩, step285873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285874 : Forces 13 101 13 [1,3,0,5,10,6,0,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285875 : Forces 13 101 13 [1,3,12,5,10,6,0,8,11,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step366822 : Forces 13 101 14 [1,3,0,5,10,6,12,8,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366823 : Forces 13 101 14 [1,3,13,5,10,6,12,8,11,0,7,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step366824 : Forces 13 101 14 [1,3,0,5,10,6,12,8,11,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step285876 : Forces 13 101 13 [1,3,0,5,10,6,12,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step366822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285877 : Forces 13 101 13 [1,3,0,5,10,6,0,8,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step196553 : Forces 13 101 12 [1,3,0,5,10,6,0,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step285874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285876⟩, True.intro⟩, True.intro⟩, step285877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285878 : Forces 13 101 13 [1,3,0,5,10,6,0,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step285879 : Forces 13 101 13 [1,3,12,5,10,6,0,8,0,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step285880 : Forces 13 101 13 [1,3,0,5,10,6,12,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step285881 : Forces 13 101 13 [1,3,0,5,10,6,0,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step196554 : Forces 13 101 12 [1,3,0,5,10,6,0,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step285878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285880⟩, True.intro⟩, step285881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122990 : Forces 13 101 11 [1,3,0,5,10,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step196550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196552⟩, True.intro⟩, step196553⟩, step196554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196555 : Forces 13 101 12 [1,3,0,5,0,6,10,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196556 : Forces 13 101 12 [1,3,11,5,0,6,10,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step196557 : Forces 13 101 12 [1,3,0,5,11,6,10,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step285882 : Forces 13 101 13 [1,3,0,5,0,6,10,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285883 : Forces 13 101 13 [1,3,12,5,0,6,10,8,11,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step285884 : Forces 13 101 13 [1,3,0,5,12,6,10,8,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step285885 : Forces 13 101 13 [1,3,0,5,0,6,10,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196558 : Forces 13 101 12 [1,3,0,5,0,6,10,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step285882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285883⟩, True.intro⟩, step285884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196559 : Forces 13 101 12 [1,3,0,5,0,6,10,8,0,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step122991 : Forces 13 101 11 [1,3,0,5,0,6,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step196555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196556⟩, True.intro⟩, step196557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196558⟩, step196559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196560 : Forces 13 101 12 [1,3,0,5,0,6,0,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196561 : Forces 13 101 12 [1,3,11,5,0,6,0,8,10,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step285886 : Forces 13 101 13 [1,3,0,5,11,6,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285887 : Forces 13 101 13 [1,3,12,5,11,6,0,8,10,0,7,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step285888 : Forces 13 101 13 [1,3,0,5,11,6,12,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step285889 : Forces 13 101 13 [1,3,0,5,11,6,0,8,10,12,7,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step196562 : Forces 13 101 12 [1,3,0,5,11,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step285886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285888⟩, True.intro⟩, True.intro⟩, step285889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285890 : Forces 13 101 13 [1,3,0,5,0,6,11,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285891 : Forces 13 101 13 [1,3,12,5,0,6,11,8,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step285892 : Forces 13 101 13 [1,3,0,5,12,6,11,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step285893 : Forces 13 101 13 [1,3,0,5,0,6,11,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step196563 : Forces 13 101 12 [1,3,0,5,0,6,11,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step285890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285891⟩, True.intro⟩, step285892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196564 : Forces 13 101 12 [1,3,0,5,0,6,0,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step122992 : Forces 13 101 11 [1,3,0,5,0,6,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step196560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196561⟩, True.intro⟩, step196562⟩, True.intro⟩, step196563⟩, True.intro⟩, True.intro⟩, step196564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196565 : Forces 13 101 12 [1,3,0,5,0,6,0,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196566 : Forces 13 101 12 [1,3,11,5,0,6,0,8,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196567 : Forces 13 101 12 [1,3,0,5,11,6,0,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step196568 : Forces 13 101 12 [1,3,0,5,0,6,11,8,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step196569 : Forces 13 101 12 [1,3,0,5,0,6,0,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step122993 : Forces 13 101 11 [1,3,0,5,0,6,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step196565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196566⟩, True.intro⟩, step196567⟩, True.intro⟩, step196568⟩, True.intro⟩, step196569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67236 : Forces 13 101 10 [1,3,0,5,0,6,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step122988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122989⟩, True.intro⟩, step122990⟩, True.intro⟩, step122991⟩, True.intro⟩, step122992⟩, step122993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31734 : Forces 13 101 9 [1,3,0,5,0,6,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67236
  decide +kernel

theorem step122994 : Forces 13 101 11 [1,3,0,5,0,6,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122995 : Forces 13 101 11 [1,3,10,5,0,6,0,0,8,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step196570 : Forces 13 101 12 [1,3,0,5,10,6,0,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step196571 : Forces 13 101 12 [1,3,11,5,10,6,0,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step285894 : Forces 13 101 13 [1,3,0,5,10,6,11,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285895 : Forces 13 101 13 [1,3,12,5,10,6,11,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step366825 : Forces 13 101 14 [1,3,0,5,10,6,11,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366826 : Forces 13 101 14 [1,3,13,5,10,6,11,12,8,0,7,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step366827 : Forces 13 101 14 [1,3,0,5,10,6,11,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step285896 : Forces 13 101 13 [1,3,0,5,10,6,11,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step366825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285897 : Forces 13 101 13 [1,3,0,5,10,6,11,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step196572 : Forces 13 101 12 [1,3,0,5,10,6,11,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step285894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285896⟩, True.intro⟩, step285897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285898 : Forces 13 101 13 [1,3,0,5,10,6,0,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285899 : Forces 13 101 13 [1,3,12,5,10,6,0,11,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step366828 : Forces 13 101 14 [1,3,0,5,10,6,12,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366829 : Forces 13 101 14 [1,3,13,5,10,6,12,11,8,0,7,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step366830 : Forces 13 101 14 [1,3,0,5,10,6,12,11,8,13,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step285900 : Forces 13 101 13 [1,3,0,5,10,6,12,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step366828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285901 : Forces 13 101 13 [1,3,0,5,10,6,0,11,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step196573 : Forces 13 101 12 [1,3,0,5,10,6,0,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step285898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285900⟩, True.intro⟩, True.intro⟩, step285901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285902 : Forces 13 101 13 [1,3,0,5,10,6,0,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step285903 : Forces 13 101 13 [1,3,12,5,10,6,0,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step285904 : Forces 13 101 13 [1,3,0,5,10,6,12,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step285905 : Forces 13 101 13 [1,3,0,5,10,6,0,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step196574 : Forces 13 101 12 [1,3,0,5,10,6,0,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step285902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285904⟩, step285905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122996 : Forces 13 101 11 [1,3,0,5,10,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step196570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196572⟩, step196573⟩, True.intro⟩, step196574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196575 : Forces 13 101 12 [1,3,0,5,0,6,10,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step196576 : Forces 13 101 12 [1,3,11,5,0,6,10,0,8,0,7,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step196577 : Forces 13 101 12 [1,3,0,5,11,6,10,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step285906 : Forces 13 101 13 [1,3,0,5,0,6,10,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285907 : Forces 13 101 13 [1,3,12,5,0,6,10,11,8,0,7,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step366831 : Forces 13 101 14 [1,3,0,5,12,6,10,11,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366832 : Forces 13 101 14 [1,3,13,5,12,6,10,11,8,0,7,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step366833 : Forces 13 101 14 [1,3,0,5,12,6,10,11,8,13,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step285908 : Forces 13 101 13 [1,3,0,5,12,6,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step366831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285909 : Forces 13 101 13 [1,3,0,5,0,6,10,11,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step196578 : Forces 13 101 12 [1,3,0,5,0,6,10,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step285906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285907⟩, True.intro⟩, step285908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285910 : Forces 13 101 13 [1,3,0,5,0,6,10,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285911 : Forces 13 101 13 [1,3,12,5,0,6,10,0,8,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step285912 : Forces 13 101 13 [1,3,0,5,12,6,10,0,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step285913 : Forces 13 101 13 [1,3,0,5,0,6,10,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step196579 : Forces 13 101 12 [1,3,0,5,0,6,10,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step285910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285911⟩, True.intro⟩, step285912⟩, True.intro⟩, True.intro⟩, step285913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122997 : Forces 13 101 11 [1,3,0,5,0,6,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step196575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196576⟩, True.intro⟩, step196577⟩, True.intro⟩, True.intro⟩, step196578⟩, True.intro⟩, step196579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196580 : Forces 13 101 12 [1,3,0,5,0,6,0,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196581 : Forces 13 101 12 [1,3,11,5,0,6,0,10,8,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step285914 : Forces 13 101 13 [1,3,0,5,11,6,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285915 : Forces 13 101 13 [1,3,12,5,11,6,0,10,8,0,7,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step285916 : Forces 13 101 13 [1,3,0,5,11,6,12,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step366834 : Forces 13 101 14 [1,3,0,5,11,6,0,10,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step366835 : Forces 13 101 14 [1,3,13,5,11,6,0,10,8,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366836 : Forces 13 101 14 [1,3,0,5,11,6,13,10,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step285917 : Forces 13 101 13 [1,3,0,5,11,6,0,10,8,12,7,2] [] Required := by
  refine splitGap ?_ step366834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196582 : Forces 13 101 12 [1,3,0,5,11,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step285914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285916⟩, True.intro⟩, True.intro⟩, step285917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285918 : Forces 13 101 13 [1,3,0,5,0,6,11,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285919 : Forces 13 101 13 [1,3,12,5,0,6,11,10,8,0,7,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step285920 : Forces 13 101 13 [1,3,0,5,12,6,11,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step285921 : Forces 13 101 13 [1,3,0,5,0,6,11,10,8,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step196583 : Forces 13 101 12 [1,3,0,5,0,6,11,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step285918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285919⟩, True.intro⟩, step285920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196584 : Forces 13 101 12 [1,3,0,5,0,6,0,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step122998 : Forces 13 101 11 [1,3,0,5,0,6,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step196580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196581⟩, True.intro⟩, step196582⟩, True.intro⟩, step196583⟩, True.intro⟩, True.intro⟩, step196584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196585 : Forces 13 101 12 [1,3,0,5,0,6,0,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196586 : Forces 13 101 12 [1,3,11,5,0,6,0,0,8,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196587 : Forces 13 101 12 [1,3,0,5,11,6,0,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step196588 : Forces 13 101 12 [1,3,0,5,0,6,11,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step196589 : Forces 13 101 12 [1,3,0,5,0,6,0,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step122999 : Forces 13 101 11 [1,3,0,5,0,6,0,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step196585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196586⟩, True.intro⟩, step196587⟩, True.intro⟩, step196588⟩, step196589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67237 : Forces 13 101 10 [1,3,0,5,0,6,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step122994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122995⟩, True.intro⟩, step122996⟩, True.intro⟩, step122997⟩, step122998⟩, True.intro⟩, step122999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31735 : Forces 13 101 9 [1,3,0,5,0,6,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67237
  decide +kernel

theorem step123000 : Forces 13 101 11 [1,3,0,5,0,6,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123001 : Forces 13 101 11 [1,3,10,5,0,6,0,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123002 : Forces 13 101 11 [1,3,0,5,10,6,0,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step196590 : Forces 13 101 12 [1,3,0,5,0,6,10,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step196591 : Forces 13 101 12 [1,3,11,5,0,6,10,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196592 : Forces 13 101 12 [1,3,0,5,11,6,10,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step285922 : Forces 13 101 13 [1,3,0,5,0,6,10,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step285923 : Forces 13 101 13 [1,3,12,5,0,6,10,11,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step285924 : Forces 13 101 13 [1,3,0,5,12,6,10,11,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step285925 : Forces 13 101 13 [1,3,0,5,0,6,10,11,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step196593 : Forces 13 101 12 [1,3,0,5,0,6,10,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step285922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285923⟩, True.intro⟩, step285924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285926 : Forces 13 101 13 [1,3,0,5,0,6,10,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285927 : Forces 13 101 13 [1,3,12,5,0,6,10,0,11,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step285928 : Forces 13 101 13 [1,3,0,5,12,6,10,0,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step285929 : Forces 13 101 13 [1,3,0,5,0,6,10,12,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step196594 : Forces 13 101 12 [1,3,0,5,0,6,10,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step285926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285927⟩, True.intro⟩, step285928⟩, True.intro⟩, True.intro⟩, step285929⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123003 : Forces 13 101 11 [1,3,0,5,0,6,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step196590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196591⟩, True.intro⟩, step196592⟩, True.intro⟩, True.intro⟩, step196593⟩, step196594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196595 : Forces 13 101 12 [1,3,0,5,0,6,0,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196596 : Forces 13 101 12 [1,3,11,5,0,6,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196597 : Forces 13 101 12 [1,3,0,5,11,6,0,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196598 : Forces 13 101 12 [1,3,0,5,0,6,11,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step285930 : Forces 13 101 13 [1,3,0,5,0,6,0,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285931 : Forces 13 101 13 [1,3,12,5,0,6,0,10,11,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step285932 : Forces 13 101 13 [1,3,0,5,12,6,0,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step285933 : Forces 13 101 13 [1,3,0,5,0,6,12,10,11,8,7,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step196599 : Forces 13 101 12 [1,3,0,5,0,6,0,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step285930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285931⟩, True.intro⟩, step285932⟩, True.intro⟩, step285933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123004 : Forces 13 101 11 [1,3,0,5,0,6,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step196595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196596⟩, True.intro⟩, step196597⟩, True.intro⟩, step196598⟩, True.intro⟩, step196599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196600 : Forces 13 101 12 [1,3,0,5,0,6,0,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196601 : Forces 13 101 12 [1,3,11,5,0,6,0,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196602 : Forces 13 101 12 [1,3,0,5,11,6,0,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196603 : Forces 13 101 12 [1,3,0,5,0,6,11,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step285934 : Forces 13 101 13 [1,3,0,5,0,6,0,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285935 : Forces 13 101 13 [1,3,12,5,0,6,0,11,10,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step285936 : Forces 13 101 13 [1,3,0,5,12,6,0,11,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step285937 : Forces 13 101 13 [1,3,0,5,0,6,12,11,10,8,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step196604 : Forces 13 101 12 [1,3,0,5,0,6,0,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step285934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285935⟩, True.intro⟩, step285936⟩, True.intro⟩, step285937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123005 : Forces 13 101 11 [1,3,0,5,0,6,0,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step196600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196601⟩, True.intro⟩, step196602⟩, True.intro⟩, step196603⟩, step196604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67238 : Forces 13 101 10 [1,3,0,5,0,6,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step123000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123001⟩, True.intro⟩, step123002⟩, True.intro⟩, step123003⟩, step123004⟩, step123005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31736 : Forces 13 101 9 [1,3,0,5,0,6,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step67238
  decide +kernel

theorem step14346 : Forces 13 101 8 [1,3,0,5,0,6,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step31730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31731⟩, True.intro⟩, step31732⟩, True.intro⟩, step31733⟩, step31734⟩, step31735⟩, step31736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14347 : Forces 13 101 8 [1,3,0,5,0,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step14348 : Forces 13 101 8 [1,3,7,5,0,0,6,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32cb299283913c52902946),(1,p 0x32caa99283913c52902946)] ?_
  decide +kernel

end Pure13L101
