import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38764 : Forces 13 101 9 [1,4,0,6,0,0,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step38765 : Forces 13 101 9 [1,4,8,6,0,0,0,3,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step141838 : Forces 13 101 11 [1,4,0,6,8,0,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step141839 : Forces 13 101 11 [1,4,10,6,8,0,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step219720 : Forces 13 101 12 [1,4,0,6,8,10,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step219721 : Forces 13 101 12 [1,4,11,6,8,10,0,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step219722 : Forces 13 101 12 [1,4,0,6,8,10,11,3,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step219723 : Forces 13 101 12 [1,4,0,6,8,10,0,3,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step219724 : Forces 13 101 12 [1,4,0,6,8,10,0,3,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step141840 : Forces 13 101 11 [1,4,0,6,8,10,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219722⟩, True.intro⟩, step219723⟩, step219724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219725 : Forces 13 101 12 [1,4,0,6,8,0,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step219726 : Forces 13 101 12 [1,4,11,6,8,0,10,3,0,0,7,2] [] Required := by
  refine priced 10001 [(1429,p 0xcaa4a50252722398a),(1428,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step312899 : Forces 13 101 13 [1,4,0,6,8,11,10,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step312900 : Forces 13 101 13 [1,4,12,6,8,11,10,3,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step312901 : Forces 13 101 13 [1,4,0,6,8,11,10,3,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step312902 : Forces 13 101 13 [1,4,0,6,8,11,10,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step219727 : Forces 13 101 12 [1,4,0,6,8,11,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step312899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312901⟩, step312902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219728 : Forces 13 101 12 [1,4,0,6,8,0,10,3,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step312903 : Forces 13 101 13 [1,4,0,6,8,0,10,3,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312904 : Forces 13 101 13 [1,4,12,6,8,0,10,3,0,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step312905 : Forces 13 101 13 [1,4,0,6,8,12,10,3,0,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step312906 : Forces 13 101 13 [1,4,0,6,8,0,10,3,12,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step219729 : Forces 13 101 12 [1,4,0,6,8,0,10,3,0,11,7,2] [] Required := by
  refine splitGap ?_ step312903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312904⟩, True.intro⟩, True.intro⟩, step312905⟩, True.intro⟩, True.intro⟩, step312906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141841 : Forces 13 101 11 [1,4,0,6,8,0,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219726⟩, True.intro⟩, True.intro⟩, step219727⟩, True.intro⟩, True.intro⟩, step219728⟩, step219729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219730 : Forces 13 101 12 [1,4,0,6,8,0,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step219731 : Forces 13 101 12 [1,4,11,6,8,0,0,3,10,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x192d4914a4134463143188),(1428,p 0x294a22318c)] ?_
  decide +kernel

theorem step312907 : Forces 13 101 13 [1,4,0,6,8,11,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step312908 : Forces 13 101 13 [1,4,12,6,8,11,0,3,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step312909 : Forces 13 101 13 [1,4,0,6,8,11,12,3,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step312910 : Forces 13 101 13 [1,4,0,6,8,11,0,3,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step219732 : Forces 13 101 12 [1,4,0,6,8,11,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step312907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312909⟩, True.intro⟩, True.intro⟩, step312910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219733 : Forces 13 101 12 [1,4,0,6,8,0,11,3,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step219734 : Forces 13 101 12 [1,4,0,6,8,0,0,3,10,11,7,2] [] Required := by
  refine priced 9999 [(833,p 0x154c831439882c518828c2),(278,p 0x1344731431882c518828c2)] ?_
  decide +kernel

theorem step141842 : Forces 13 101 11 [1,4,0,6,8,0,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step219730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219731⟩, True.intro⟩, True.intro⟩, step219732⟩, step219733⟩, True.intro⟩, True.intro⟩, step219734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219735 : Forces 13 101 12 [1,4,0,6,8,0,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step219736 : Forces 13 101 12 [1,4,11,6,8,0,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step219737 : Forces 13 101 12 [1,4,0,6,8,11,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step219738 : Forces 13 101 12 [1,4,0,6,8,0,11,3,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step219739 : Forces 13 101 12 [1,4,0,6,8,0,0,3,11,10,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step141843 : Forces 13 101 11 [1,4,0,6,8,0,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step219735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219736⟩, True.intro⟩, True.intro⟩, step219737⟩, step219738⟩, True.intro⟩, step219739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81228 : Forces 13 101 10 [1,4,0,6,8,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step141838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141839⟩, True.intro⟩, True.intro⟩, step141840⟩, step141841⟩, True.intro⟩, step141842⟩, step141843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38766 : Forces 13 101 9 [1,4,0,6,8,0,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81228
  decide +kernel

theorem step141844 : Forces 13 101 11 [1,4,0,6,0,8,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step141845 : Forces 13 101 11 [1,4,10,6,0,8,0,3,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x65529282641cc3462902946)] ?_
  decide +kernel

theorem step219740 : Forces 13 101 12 [1,4,0,6,10,8,0,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step219741 : Forces 13 101 12 [1,4,11,6,10,8,0,3,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step312911 : Forces 13 101 13 [1,4,0,6,10,8,11,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step312912 : Forces 13 101 13 [1,4,12,6,10,8,11,3,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step312913 : Forces 13 101 13 [1,4,0,6,10,8,11,3,12,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step312914 : Forces 13 101 13 [1,4,0,6,10,8,11,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step219742 : Forces 13 101 12 [1,4,0,6,10,8,11,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step312911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312913⟩, step312914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312915 : Forces 13 101 13 [1,4,0,6,10,8,0,3,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step312916 : Forces 13 101 13 [1,4,12,6,10,8,0,3,11,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step312917 : Forces 13 101 13 [1,4,0,6,10,8,12,3,11,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step383650 : Forces 13 101 14 [1,4,0,6,10,8,0,3,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step383651 : Forces 13 101 14 [1,4,13,6,10,8,0,3,11,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step383652 : Forces 13 101 14 [1,4,0,6,10,8,13,3,11,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step312918 : Forces 13 101 13 [1,4,0,6,10,8,0,3,11,12,7,2] [] Required := by
  refine splitGap ?_ step383650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219743 : Forces 13 101 12 [1,4,0,6,10,8,0,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step312915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312917⟩, True.intro⟩, True.intro⟩, step312918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219744 : Forces 13 101 12 [1,4,0,6,10,8,0,3,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step141846 : Forces 13 101 11 [1,4,0,6,10,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219742⟩, True.intro⟩, step219743⟩, step219744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219745 : Forces 13 101 12 [1,4,0,6,0,8,10,3,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step219746 : Forces 13 101 12 [1,4,11,6,0,8,10,3,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step312919 : Forces 13 101 13 [1,4,0,6,11,8,10,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step312920 : Forces 13 101 13 [1,4,12,6,11,8,10,3,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step312921 : Forces 13 101 13 [1,4,0,6,11,8,10,3,12,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step312922 : Forces 13 101 13 [1,4,0,6,11,8,10,3,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step219747 : Forces 13 101 12 [1,4,0,6,11,8,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step312919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312921⟩, step312922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312923 : Forces 13 101 13 [1,4,0,6,0,8,10,3,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312924 : Forces 13 101 13 [1,4,12,6,0,8,10,3,11,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step312925 : Forces 13 101 13 [1,4,0,6,12,8,10,3,11,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step312926 : Forces 13 101 13 [1,4,0,6,0,8,10,3,11,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step219748 : Forces 13 101 12 [1,4,0,6,0,8,10,3,11,0,7,2] [] Required := by
  refine splitGap ?_ step312923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312924⟩, True.intro⟩, step312925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219749 : Forces 13 101 12 [1,4,0,6,0,8,10,3,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step141847 : Forces 13 101 11 [1,4,0,6,0,8,10,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step219745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219746⟩, True.intro⟩, step219747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219748⟩, step219749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219750 : Forces 13 101 12 [1,4,0,6,0,8,0,3,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step312927 : Forces 13 101 13 [1,4,11,6,0,8,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step312928 : Forces 13 101 13 [1,4,11,6,12,8,0,3,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c8),(2,p 0xc98a48c520a92730839439c8),(2,p 0x64c524629054939841ca)] ?_
  decide +kernel

theorem step312929 : Forces 13 101 13 [1,4,11,6,0,8,12,3,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step312930 : Forces 13 101 13 [1,4,11,6,0,8,0,3,10,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step219751 : Forces 13 101 12 [1,4,11,6,0,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step312927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312928⟩, True.intro⟩, step312929⟩, True.intro⟩, True.intro⟩, step312930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312931 : Forces 13 101 13 [1,4,0,6,11,8,0,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step312932 : Forces 13 101 13 [1,4,12,6,11,8,0,3,10,0,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step312933 : Forces 13 101 13 [1,4,0,6,11,8,12,3,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step312934 : Forces 13 101 13 [1,4,0,6,11,8,0,3,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step219752 : Forces 13 101 12 [1,4,0,6,11,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step312931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312933⟩, True.intro⟩, True.intro⟩, step312934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312935 : Forces 13 101 13 [1,4,0,6,0,8,11,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step312936 : Forces 13 101 13 [1,4,12,6,0,8,11,3,10,0,7,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step312937 : Forces 13 101 13 [1,4,0,6,12,8,11,3,10,0,7,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step312938 : Forces 13 101 13 [1,4,0,6,0,8,11,3,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step219753 : Forces 13 101 12 [1,4,0,6,0,8,11,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step312935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312936⟩, True.intro⟩, step312937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312939 : Forces 13 101 13 [1,4,0,6,0,8,0,3,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step312940 : Forces 13 101 13 [1,4,12,6,0,8,0,3,10,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step312941 : Forces 13 101 13 [1,4,0,6,12,8,0,3,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step312942 : Forces 13 101 13 [1,4,0,6,0,8,12,3,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step219754 : Forces 13 101 12 [1,4,0,6,0,8,0,3,10,11,7,2] [] Required := by
  refine splitGap ?_ step312939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312940⟩, True.intro⟩, step312941⟩, True.intro⟩, step312942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141848 : Forces 13 101 11 [1,4,0,6,0,8,0,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step219750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219751⟩, True.intro⟩, step219752⟩, True.intro⟩, step219753⟩, True.intro⟩, True.intro⟩, step219754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219755 : Forces 13 101 12 [1,4,0,6,0,8,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219756 : Forces 13 101 12 [1,4,11,6,0,8,0,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step219757 : Forces 13 101 12 [1,4,0,6,11,8,0,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step219758 : Forces 13 101 12 [1,4,0,6,0,8,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step312943 : Forces 13 101 13 [1,4,0,6,0,8,0,3,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step312944 : Forces 13 101 13 [1,4,12,6,0,8,0,3,11,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step383653 : Forces 13 101 14 [1,4,0,6,12,8,0,3,11,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step383654 : Forces 13 101 14 [1,4,13,6,12,8,0,3,11,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step383655 : Forces 13 101 14 [1,4,0,6,12,8,13,3,11,10,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step312945 : Forces 13 101 13 [1,4,0,6,12,8,0,3,11,10,7,2] [] Required := by
  refine splitGap ?_ step383653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383654⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312946 : Forces 13 101 13 [1,4,0,6,0,8,12,3,11,10,7,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step219759 : Forces 13 101 12 [1,4,0,6,0,8,0,3,11,10,7,2] [] Required := by
  refine splitGap ?_ step312943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312944⟩, True.intro⟩, step312945⟩, True.intro⟩, step312946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141849 : Forces 13 101 11 [1,4,0,6,0,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step219755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219756⟩, True.intro⟩, step219757⟩, True.intro⟩, step219758⟩, True.intro⟩, step219759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81229 : Forces 13 101 10 [1,4,0,6,0,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step141844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141845⟩, True.intro⟩, step141846⟩, True.intro⟩, step141847⟩, True.intro⟩, step141848⟩, step141849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38767 : Forces 13 101 9 [1,4,0,6,0,8,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81229
  decide +kernel

theorem step141850 : Forces 13 101 11 [1,4,0,6,0,0,8,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step141851 : Forces 13 101 11 [1,4,10,6,0,0,8,3,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x65525281293913452902946)] ?_
  decide +kernel

theorem step312947 : Forces 13 101 13 [1,4,0,6,10,0,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312948 : Forces 13 101 13 [1,4,12,6,10,0,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step383656 : Forces 13 101 14 [1,4,0,6,10,12,8,3,0,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step383657 : Forces 13 101 14 [1,4,13,6,10,12,8,3,0,0,7,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step383658 : Forces 13 101 14 [1,4,0,6,10,12,8,3,13,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step383659 : Forces 13 101 14 [1,4,0,6,10,12,8,3,0,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step312949 : Forces 13 101 13 [1,4,0,6,10,12,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step383656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383658⟩, step383659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383660 : Forces 13 101 14 [1,4,0,6,10,0,8,3,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383661 : Forces 13 101 14 [1,4,13,6,10,0,8,3,12,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step383662 : Forces 13 101 14 [1,4,0,6,10,13,8,3,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step383663 : Forces 13 101 14 [1,4,0,6,10,0,8,3,12,13,7,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step312950 : Forces 13 101 13 [1,4,0,6,10,0,8,3,12,0,7,2] [] Required := by
  refine splitGap ?_ step383660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383661⟩, True.intro⟩, True.intro⟩, step383662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383664 : Forces 13 101 14 [1,4,0,6,10,0,8,3,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383665 : Forces 13 101 14 [1,4,13,6,10,0,8,3,0,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step383666 : Forces 13 101 14 [1,4,0,6,10,13,8,3,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step383667 : Forces 13 101 14 [1,4,0,6,10,0,8,3,13,12,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step312951 : Forces 13 101 13 [1,4,0,6,10,0,8,3,0,12,7,2] [] Required := by
  refine splitGap ?_ step383664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383665⟩, True.intro⟩, True.intro⟩, step383666⟩, True.intro⟩, True.intro⟩, step383667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219760 : Forces 13 101 12 [1,4,0,6,10,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step312947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312948⟩, True.intro⟩, True.intro⟩, step312949⟩, True.intro⟩, True.intro⟩, step312950⟩, step312951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141852 : Forces 13 101 11 [1,4,0,6,10,0,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219760
  decide +kernel

theorem step312952 : Forces 13 101 13 [1,4,0,6,0,10,8,3,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step312953 : Forces 13 101 13 [1,4,12,6,0,10,8,3,0,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step312954 : Forces 13 101 13 [1,4,0,6,12,10,8,3,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step383668 : Forces 13 101 14 [1,4,0,6,0,10,8,3,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383669 : Forces 13 101 14 [1,4,13,6,0,10,8,3,12,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step383670 : Forces 13 101 14 [1,4,0,6,13,10,8,3,12,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step421809 : Forces 13 101 15 [1,4,0,6,0,10,8,3,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step421810 : Forces 13 101 15 [1,4,14,6,0,10,8,3,12,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step421811 : Forces 13 101 15 [1,4,0,6,14,10,8,3,12,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step383671 : Forces 13 101 14 [1,4,0,6,0,10,8,3,12,13,7,2] [] Required := by
  refine splitGap ?_ step421809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421810⟩, True.intro⟩, step421811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312955 : Forces 13 101 13 [1,4,0,6,0,10,8,3,12,0,7,2] [] Required := by
  refine splitGap ?_ step383668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383669⟩, True.intro⟩, step383670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312956 : Forces 13 101 13 [1,4,0,6,0,10,8,3,0,12,7,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step219761 : Forces 13 101 12 [1,4,0,6,0,10,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step312952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312953⟩, True.intro⟩, step312954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312955⟩, step312956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141853 : Forces 13 101 11 [1,4,0,6,0,10,8,3,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219761
  decide +kernel

theorem step312957 : Forces 13 101 13 [1,4,0,6,0,0,8,3,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step312958 : Forces 13 101 13 [1,4,12,6,0,0,8,3,10,0,7,2] [] Required := by
  refine priced 3 [(1,p 0xc5288962948)] ?_
  decide +kernel

theorem step421812 : Forces 13 101 15 [1,4,0,6,12,0,8,3,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step421813 : Forces 13 101 15 [1,4,14,6,12,0,8,3,10,0,7,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step440063 : Forces 13 101 16 [1,4,0,6,12,14,8,3,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440064 : Forces 13 101 16 [1,4,15,6,12,14,8,3,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step440065 : Forces 13 101 16 [1,4,0,6,12,14,8,3,10,15,7,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step421814 : Forces 13 101 15 [1,4,0,6,12,14,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step440063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421815 : Forces 13 101 15 [1,4,0,6,12,0,8,3,10,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step383672 : Forces 13 101 14 [1,4,0,6,12,0,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step421812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421813⟩, True.intro⟩, True.intro⟩, step421814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312959 : Forces 13 101 13 [1,4,0,6,12,0,8,3,10,0,7,2] [] Required := by
  refine advance 7 9 ?_ step383672
  decide +kernel

theorem step421816 : Forces 13 101 15 [1,4,0,6,0,12,8,3,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421817 : Forces 13 101 15 [1,4,14,6,0,12,8,3,10,0,7,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step421818 : Forces 13 101 15 [1,4,0,6,14,12,8,3,10,0,7,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step421819 : Forces 13 101 15 [1,4,0,6,0,12,8,3,10,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step383673 : Forces 13 101 14 [1,4,0,6,0,12,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step421816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421817⟩, True.intro⟩, step421818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312960 : Forces 13 101 13 [1,4,0,6,0,12,8,3,10,0,7,2] [] Required := by
  refine advance 7 9 ?_ step383673
  decide +kernel

theorem step312961 : Forces 13 101 13 [1,4,0,6,0,0,8,3,10,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step219762 : Forces 13 101 12 [1,4,0,6,0,0,8,3,10,0,7,2] [] Required := by
  refine splitGap ?_ step312957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312958⟩, True.intro⟩, step312959⟩, step312960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141854 : Forces 13 101 11 [1,4,0,6,0,0,8,3,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step219762
  decide +kernel

theorem step312962 : Forces 13 101 13 [1,4,0,6,0,0,8,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step312963 : Forces 13 101 13 [1,4,12,6,0,0,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step383674 : Forces 13 101 14 [1,4,0,6,12,0,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383675 : Forces 13 101 14 [1,4,13,6,12,0,8,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step421820 : Forces 13 101 15 [1,4,0,6,12,13,8,3,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421821 : Forces 13 101 15 [1,4,14,6,12,13,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421822 : Forces 13 101 15 [1,4,0,6,12,13,8,3,14,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step383676 : Forces 13 101 14 [1,4,0,6,12,13,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step421820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383677 : Forces 13 101 14 [1,4,0,6,12,0,8,3,13,10,7,2] [] Required := by
  refine priced 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step312964 : Forces 13 101 13 [1,4,0,6,12,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step383674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383675⟩, True.intro⟩, True.intro⟩, step383676⟩, True.intro⟩, True.intro⟩, step383677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383678 : Forces 13 101 14 [1,4,0,6,0,12,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383679 : Forces 13 101 14 [1,4,13,6,0,12,8,3,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step383680 : Forces 13 101 14 [1,4,0,6,13,12,8,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step383681 : Forces 13 101 14 [1,4,0,6,0,12,8,3,13,10,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step312965 : Forces 13 101 13 [1,4,0,6,0,12,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step383678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383679⟩, True.intro⟩, step383680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312966 : Forces 13 101 13 [1,4,0,6,0,0,8,3,12,10,7,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step219763 : Forces 13 101 12 [1,4,0,6,0,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step312962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312963⟩, True.intro⟩, step312964⟩, step312965⟩, True.intro⟩, True.intro⟩, step312966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141855 : Forces 13 101 11 [1,4,0,6,0,0,8,3,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step219763
  decide +kernel

theorem step81230 : Forces 13 101 10 [1,4,0,6,0,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step141850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141851⟩, True.intro⟩, step141852⟩, step141853⟩, True.intro⟩, True.intro⟩, step141854⟩, step141855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38768 : Forces 13 101 9 [1,4,0,6,0,0,8,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81230
  decide +kernel

theorem step141856 : Forces 13 101 11 [1,4,0,6,0,0,0,3,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step141857 : Forces 13 101 11 [1,4,10,6,0,0,0,3,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x89a294a)] ?_
  decide +kernel

theorem step312967 : Forces 13 101 13 [1,4,0,6,10,0,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step312968 : Forces 13 101 13 [1,4,12,6,10,0,0,3,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step383682 : Forces 13 101 14 [1,4,0,6,10,12,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step383683 : Forces 13 101 14 [1,4,13,6,10,12,0,3,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step383684 : Forces 13 101 14 [1,4,0,6,10,12,13,3,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step383685 : Forces 13 101 14 [1,4,0,6,10,12,0,3,8,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step312969 : Forces 13 101 13 [1,4,0,6,10,12,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383684⟩, True.intro⟩, True.intro⟩, step383685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383686 : Forces 13 101 14 [1,4,0,6,10,0,12,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383687 : Forces 13 101 14 [1,4,13,6,10,0,12,3,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step383688 : Forces 13 101 14 [1,4,0,6,10,13,12,3,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step383689 : Forces 13 101 14 [1,4,0,6,10,0,12,3,8,13,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step312970 : Forces 13 101 13 [1,4,0,6,10,0,12,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383687⟩, True.intro⟩, True.intro⟩, step383688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312971 : Forces 13 101 13 [1,4,0,6,10,0,0,3,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x154c831431882c518828c2)] ?_
  decide +kernel

theorem step219764 : Forces 13 101 12 [1,4,0,6,10,0,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step312967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312968⟩, True.intro⟩, True.intro⟩, step312969⟩, step312970⟩, True.intro⟩, True.intro⟩, step312971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141858 : Forces 13 101 11 [1,4,0,6,10,0,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step219764
  decide +kernel

theorem step312972 : Forces 13 101 13 [1,4,0,6,0,10,0,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step383690 : Forces 13 101 14 [1,4,12,6,0,10,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step383691 : Forces 13 101 14 [1,4,12,6,13,10,0,3,8,0,7,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step383692 : Forces 13 101 14 [1,4,12,6,0,10,13,3,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step383693 : Forces 13 101 14 [1,4,12,6,0,10,0,3,8,13,7,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step312973 : Forces 13 101 13 [1,4,12,6,0,10,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383691⟩, True.intro⟩, step383692⟩, True.intro⟩, True.intro⟩, step383693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383694 : Forces 13 101 14 [1,4,0,6,12,10,0,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step383695 : Forces 13 101 14 [1,4,13,6,12,10,0,3,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step421823 : Forces 13 101 15 [1,4,0,6,12,10,13,3,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step421824 : Forces 13 101 15 [1,4,14,6,12,10,13,3,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step421825 : Forces 13 101 15 [1,4,0,6,12,10,13,3,8,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step383696 : Forces 13 101 14 [1,4,0,6,12,10,13,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step421823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383697 : Forces 13 101 14 [1,4,0,6,12,10,0,3,8,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step312974 : Forces 13 101 13 [1,4,0,6,12,10,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383696⟩, True.intro⟩, True.intro⟩, step383697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383698 : Forces 13 101 14 [1,4,0,6,0,10,12,3,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383699 : Forces 13 101 14 [1,4,13,6,0,10,12,3,8,0,7,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step383700 : Forces 13 101 14 [1,4,0,6,13,10,12,3,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step383701 : Forces 13 101 14 [1,4,0,6,0,10,12,3,8,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step312975 : Forces 13 101 13 [1,4,0,6,0,10,12,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step383698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383699⟩, True.intro⟩, step383700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312976 : Forces 13 101 13 [1,4,0,6,0,10,0,3,8,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step219765 : Forces 13 101 12 [1,4,0,6,0,10,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step312972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312973⟩, True.intro⟩, step312974⟩, True.intro⟩, step312975⟩, True.intro⟩, True.intro⟩, step312976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141859 : Forces 13 101 11 [1,4,0,6,0,10,0,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step219765
  decide +kernel

theorem step312977 : Forces 13 101 13 [1,4,0,6,0,0,10,3,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step312978 : Forces 13 101 13 [1,4,12,6,0,0,10,3,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step312979 : Forces 13 101 13 [1,4,0,6,12,0,10,3,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step421826 : Forces 13 101 15 [1,4,0,6,0,12,10,3,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step421827 : Forces 13 101 15 [1,4,14,6,0,12,10,3,8,0,7,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step440066 : Forces 13 101 16 [1,4,0,6,14,12,10,3,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440067 : Forces 13 101 16 [1,4,15,6,14,12,10,3,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step440068 : Forces 13 101 16 [1,4,0,6,14,12,10,3,8,15,7,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step421828 : Forces 13 101 15 [1,4,0,6,14,12,10,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step440066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421829 : Forces 13 101 15 [1,4,0,6,0,12,10,3,8,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step383702 : Forces 13 101 14 [1,4,0,6,0,12,10,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step421826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421827⟩, True.intro⟩, step421828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312980 : Forces 13 101 13 [1,4,0,6,0,12,10,3,8,0,7,2] [] Required := by
  refine advance 6 8 ?_ step383702
  decide +kernel

theorem step312981 : Forces 13 101 13 [1,4,0,6,0,0,10,3,8,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step219766 : Forces 13 101 12 [1,4,0,6,0,0,10,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step312977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312978⟩, True.intro⟩, step312979⟩, step312980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141860 : Forces 13 101 11 [1,4,0,6,0,0,10,3,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step219766
  decide +kernel

theorem step141861 : Forces 13 101 11 [1,4,0,6,0,0,0,3,8,10,7,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step81231 : Forces 13 101 10 [1,4,0,6,0,0,0,3,8,0,7,2] [] Required := by
  refine splitGap ?_ step141856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141857⟩, True.intro⟩, step141858⟩, step141859⟩, step141860⟩, True.intro⟩, True.intro⟩, step141861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38769 : Forces 13 101 9 [1,4,0,6,0,0,0,3,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step81231
  decide +kernel

theorem step141862 : Forces 13 101 11 [1,4,0,6,0,0,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step141863 : Forces 13 101 11 [1,4,10,6,0,0,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step219767 : Forces 13 101 12 [1,4,0,6,10,0,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step219768 : Forces 13 101 12 [1,4,11,6,10,0,0,3,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step312982 : Forces 13 101 13 [1,4,0,6,10,11,0,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step312983 : Forces 13 101 13 [1,4,12,6,10,11,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step312984 : Forces 13 101 13 [1,4,0,6,10,11,12,3,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step312985 : Forces 13 101 13 [1,4,0,6,10,11,0,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step219769 : Forces 13 101 12 [1,4,0,6,10,11,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step312982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312984⟩, True.intro⟩, step312985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312986 : Forces 13 101 13 [1,4,0,6,10,0,11,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312987 : Forces 13 101 13 [1,4,12,6,10,0,11,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step383703 : Forces 13 101 14 [1,4,0,6,10,12,11,3,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step383704 : Forces 13 101 14 [1,4,13,6,10,12,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step383705 : Forces 13 101 14 [1,4,0,6,10,12,11,3,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step312988 : Forces 13 101 13 [1,4,0,6,10,12,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step383703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312989 : Forces 13 101 13 [1,4,0,6,10,0,11,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step219770 : Forces 13 101 12 [1,4,0,6,10,0,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step312986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312987⟩, True.intro⟩, True.intro⟩, step312988⟩, True.intro⟩, True.intro⟩, step312989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219771 : Forces 13 101 12 [1,4,0,6,10,0,0,3,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step141864 : Forces 13 101 11 [1,4,0,6,10,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step219767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219768⟩, True.intro⟩, True.intro⟩, step219769⟩, step219770⟩, True.intro⟩, step219771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219772 : Forces 13 101 12 [1,4,0,6,0,10,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219773 : Forces 13 101 12 [1,4,11,6,0,10,0,3,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step219774 : Forces 13 101 12 [1,4,0,6,11,10,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step312990 : Forces 13 101 13 [1,4,0,6,0,10,11,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step312991 : Forces 13 101 13 [1,4,12,6,0,10,11,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step383706 : Forces 13 101 14 [1,4,0,6,12,10,11,3,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step383707 : Forces 13 101 14 [1,4,13,6,12,10,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step383708 : Forces 13 101 14 [1,4,0,6,12,10,11,3,13,8,7,2] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step312992 : Forces 13 101 13 [1,4,0,6,12,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step383706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312993 : Forces 13 101 13 [1,4,0,6,0,10,11,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step219775 : Forces 13 101 12 [1,4,0,6,0,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step312990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312991⟩, True.intro⟩, step312992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219776 : Forces 13 101 12 [1,4,0,6,0,10,0,3,11,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step141865 : Forces 13 101 11 [1,4,0,6,0,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step219772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219773⟩, True.intro⟩, step219774⟩, True.intro⟩, step219775⟩, True.intro⟩, step219776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219777 : Forces 13 101 12 [1,4,0,6,0,0,10,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step219778 : Forces 13 101 12 [1,4,11,6,0,0,10,3,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step219779 : Forces 13 101 12 [1,4,0,6,11,0,10,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step312994 : Forces 13 101 13 [1,4,0,6,0,11,10,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step312995 : Forces 13 101 13 [1,4,12,6,0,11,10,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step421830 : Forces 13 101 15 [1,4,0,6,12,11,10,3,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421831 : Forces 13 101 15 [1,4,14,6,12,11,10,3,0,8,7,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step421832 : Forces 13 101 15 [1,4,0,6,12,11,10,3,14,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step383709 : Forces 13 101 14 [1,4,0,6,12,11,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step421830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312996 : Forces 13 101 13 [1,4,0,6,12,11,10,3,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step383709
  decide +kernel

theorem step312997 : Forces 13 101 13 [1,4,0,6,0,11,10,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step219780 : Forces 13 101 12 [1,4,0,6,0,11,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step312994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312995⟩, True.intro⟩, step312996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219781 : Forces 13 101 12 [1,4,0,6,0,0,10,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step141866 : Forces 13 101 11 [1,4,0,6,0,0,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step219777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219778⟩, True.intro⟩, step219779⟩, step219780⟩, True.intro⟩, True.intro⟩, step219781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141867 : Forces 13 101 11 [1,4,0,6,0,0,0,3,10,8,7,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step81232 : Forces 13 101 10 [1,4,0,6,0,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step141862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141863⟩, True.intro⟩, step141864⟩, step141865⟩, step141866⟩, True.intro⟩, step141867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38770 : Forces 13 101 9 [1,4,0,6,0,0,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step81232
  decide +kernel

theorem step17417 : Forces 13 101 8 [1,4,0,6,0,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step38764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38765⟩, True.intro⟩, step38766⟩, step38767⟩, step38768⟩, True.intro⟩, step38769⟩, step38770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17418 : Forces 13 101 8 [1,4,0,0,6,0,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
