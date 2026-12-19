import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28655 : Forces 13 101 9 [1,4,0,0,0,0,6,0,2,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step61192 : Forces 13 101 10 [1,4,8,0,0,0,6,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step61193 : Forces 13 101 10 [1,4,8,9,0,0,6,0,2,0,7,3] [] Required := by
  refine priced 10001 [(909,p 0x1931492a4a0e4cf18a40a51852882942),(455,p 0x3262924c941c79a2948),(454,p 0x2a52924c941c79a2948)] ?_
  decide +kernel

theorem step181670 : Forces 13 101 12 [1,4,8,0,9,0,6,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181671 : Forces 13 101 12 [1,4,8,11,9,0,6,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step408746 : Forces 13 101 15 [1,4,8,0,9,11,6,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408747 : Forces 13 101 15 [1,4,8,14,9,11,6,0,2,0,7,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step408748 : Forces 13 101 15 [1,4,8,0,9,11,6,14,2,0,7,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step408749 : Forces 13 101 15 [1,4,8,0,9,11,6,0,2,14,7,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step358593 : Forces 13 101 14 [1,4,8,0,9,11,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408748⟩, True.intro⟩, step408749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269506 : Forces 13 101 13 [1,4,8,0,9,11,6,0,2,0,7,3] [] Required := by
  refine advance 0 3 ?_ step358593
  decide +kernel

theorem step181672 : Forces 13 101 12 [1,4,8,0,9,11,6,0,2,0,7,3] [] Required := by
  refine advance 1 3 ?_ step269506
  decide +kernel

theorem step181673 : Forces 13 101 12 [1,4,8,0,9,0,6,11,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181674 : Forces 13 101 12 [1,4,8,0,9,0,6,0,2,11,7,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113868 : Forces 13 101 11 [1,4,8,0,9,0,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181671⟩, True.intro⟩, step181672⟩, True.intro⟩, step181673⟩, True.intro⟩, step181674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61194 : Forces 13 101 10 [1,4,8,0,9,0,6,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113868
  decide +kernel

theorem step181675 : Forces 13 101 12 [1,4,8,0,0,9,6,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step181676 : Forces 13 101 12 [1,4,8,11,0,9,6,0,2,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step408750 : Forces 13 101 15 [1,4,8,0,11,9,6,0,2,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408751 : Forces 13 101 15 [1,4,8,14,11,9,6,0,2,0,7,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step408752 : Forces 13 101 15 [1,4,8,0,11,9,6,14,2,0,7,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step408753 : Forces 13 101 15 [1,4,8,0,11,9,6,0,2,14,7,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step358594 : Forces 13 101 14 [1,4,8,0,11,9,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step408750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408752⟩, True.intro⟩, step408753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269507 : Forces 13 101 13 [1,4,8,0,11,9,6,0,2,0,7,3] [] Required := by
  refine advance 0 3 ?_ step358594
  decide +kernel

theorem step181677 : Forces 13 101 12 [1,4,8,0,11,9,6,0,2,0,7,3] [] Required := by
  refine advance 1 3 ?_ step269507
  decide +kernel

theorem step181678 : Forces 13 101 12 [1,4,8,0,0,9,6,11,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step181679 : Forces 13 101 12 [1,4,8,0,0,9,6,0,2,11,7,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step113869 : Forces 13 101 11 [1,4,8,0,0,9,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181676⟩, step181677⟩, True.intro⟩, True.intro⟩, step181678⟩, True.intro⟩, step181679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61195 : Forces 13 101 10 [1,4,8,0,0,9,6,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113869
  decide +kernel

theorem step61196 : Forces 13 101 10 [1,4,8,0,0,0,6,9,2,0,7,3] [] Required := by
  refine priced 10001 [(455,p 0x19314918a40c51c9a668a41852082902),(454,p 0x19314918a40a51c99e68a41842082102),(2727,p 0x6962108)] ?_
  decide +kernel

theorem step61197 : Forces 13 101 10 [1,4,8,0,0,0,6,0,2,9,7,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c89e58a41842082102),(1,p 0x132507227962906)] ?_
  decide +kernel

theorem step28656 : Forces 13 101 9 [1,4,8,0,0,0,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61193⟩, step61194⟩, step61195⟩, True.intro⟩, step61196⟩, True.intro⟩, step61197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61198 : Forces 13 101 10 [1,4,0,8,0,0,6,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step61199 : Forces 13 101 10 [1,4,9,8,0,0,6,0,2,0,7,3] [] Required := by
  refine priced 10001 [(909,p 0x1931492a4a0e4cf18a40a51852882942),(455,p 0x3262924c941c79a2948),(454,p 0x2a52924c941c79a2948)] ?_
  decide +kernel

theorem step181680 : Forces 13 101 12 [1,4,0,8,9,0,6,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181681 : Forces 13 101 12 [1,4,11,8,9,0,6,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step181682 : Forces 13 101 12 [1,4,0,8,9,11,6,0,2,0,7,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step181683 : Forces 13 101 12 [1,4,0,8,9,0,6,11,2,0,7,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step181684 : Forces 13 101 12 [1,4,0,8,9,0,6,0,2,11,7,3] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step113870 : Forces 13 101 11 [1,4,0,8,9,0,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181681⟩, True.intro⟩, True.intro⟩, step181682⟩, True.intro⟩, step181683⟩, True.intro⟩, step181684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61200 : Forces 13 101 10 [1,4,0,8,9,0,6,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113870
  decide +kernel

theorem step61201 : Forces 13 101 10 [1,4,0,8,0,9,6,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step61202 : Forces 13 101 10 [1,4,0,8,0,0,6,9,2,0,7,3] [] Required := by
  refine priced 9999 [(690,p 0x19314918a40a51c9a639482c518828c2),(344,p 0xc98a48a52099e31482c418820c2),(345,p 0x1529491e294a24318818c2)] ?_
  decide +kernel

theorem step61203 : Forces 13 101 10 [1,4,0,8,0,0,6,0,2,9,7,3] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step28657 : Forces 13 101 9 [1,4,0,8,0,0,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61199⟩, True.intro⟩, step61200⟩, step61201⟩, True.intro⟩, step61202⟩, True.intro⟩, step61203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61204 : Forces 13 101 10 [1,4,0,0,8,0,6,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step181685 : Forces 13 101 12 [1,4,9,0,8,0,6,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step181686 : Forces 13 101 12 [1,4,9,11,8,0,6,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step269508 : Forces 13 101 13 [1,4,9,0,8,11,6,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269509 : Forces 13 101 13 [1,4,9,12,8,11,6,0,2,0,7,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step269510 : Forces 13 101 13 [1,4,9,0,8,11,6,12,2,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step269511 : Forces 13 101 13 [1,4,9,0,8,11,6,0,2,12,7,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step181687 : Forces 13 101 12 [1,4,9,0,8,11,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269510⟩, True.intro⟩, step269511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181688 : Forces 13 101 12 [1,4,9,0,8,0,6,11,2,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181689 : Forces 13 101 12 [1,4,9,0,8,0,6,0,2,11,7,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step113871 : Forces 13 101 11 [1,4,9,0,8,0,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181686⟩, True.intro⟩, step181687⟩, True.intro⟩, step181688⟩, True.intro⟩, step181689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61205 : Forces 13 101 10 [1,4,9,0,8,0,6,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113871
  decide +kernel

theorem step181690 : Forces 13 101 12 [1,4,0,9,8,0,6,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step181691 : Forces 13 101 12 [1,4,11,9,8,0,6,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step181692 : Forces 13 101 12 [1,4,0,9,8,11,6,0,2,0,7,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step181693 : Forces 13 101 12 [1,4,0,9,8,0,6,11,2,0,7,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step269512 : Forces 13 101 13 [1,4,0,9,8,0,6,0,2,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step269513 : Forces 13 101 13 [1,4,12,9,8,0,6,0,2,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step269514 : Forces 13 101 13 [1,4,0,9,8,12,6,0,2,11,7,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step269515 : Forces 13 101 13 [1,4,0,9,8,0,6,12,2,11,7,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step181694 : Forces 13 101 12 [1,4,0,9,8,0,6,0,2,11,7,3] [] Required := by
  refine splitGap ?_ step269512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269513⟩, True.intro⟩, True.intro⟩, step269514⟩, True.intro⟩, step269515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113872 : Forces 13 101 11 [1,4,0,9,8,0,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181691⟩, True.intro⟩, True.intro⟩, step181692⟩, True.intro⟩, step181693⟩, True.intro⟩, step181694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61206 : Forces 13 101 10 [1,4,0,9,8,0,6,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113872
  decide +kernel

theorem step181695 : Forces 13 101 12 [1,4,0,0,8,9,6,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181696 : Forces 13 101 12 [1,4,11,0,8,9,6,0,2,0,7,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step269516 : Forces 13 101 13 [1,4,0,11,8,9,6,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269517 : Forces 13 101 13 [1,4,12,11,8,9,6,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269518 : Forces 13 101 13 [1,4,0,11,8,9,6,12,2,0,7,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step269519 : Forces 13 101 13 [1,4,0,11,8,9,6,0,2,12,7,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step181697 : Forces 13 101 12 [1,4,0,11,8,9,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269518⟩, True.intro⟩, step269519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181698 : Forces 13 101 12 [1,4,0,0,8,9,6,11,2,0,7,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step181699 : Forces 13 101 12 [1,4,0,0,8,9,6,0,2,11,7,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step113873 : Forces 13 101 11 [1,4,0,0,8,9,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181696⟩, step181697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181698⟩, True.intro⟩, step181699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61207 : Forces 13 101 10 [1,4,0,0,8,9,6,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113873
  decide +kernel

theorem step61208 : Forces 13 101 10 [1,4,0,0,8,0,6,9,2,0,7,3] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40b51c992628f34518828c2),(334,p 0x19314918a40a51c992628d34518828c2),(333,p 0xc98a48c520990628d2c518828c2),(333,p 0x631818c6)] ?_
  decide +kernel

theorem step61209 : Forces 13 101 10 [1,4,0,0,8,0,6,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step28658 : Forces 13 101 9 [1,4,0,0,8,0,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61205⟩, step61206⟩, True.intro⟩, step61207⟩, True.intro⟩, step61208⟩, True.intro⟩, step61209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61210 : Forces 13 101 10 [1,4,0,0,0,8,6,0,2,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step61211 : Forces 13 101 10 [1,4,9,0,0,8,6,0,2,0,7,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step61212 : Forces 13 101 10 [1,4,0,9,0,8,6,0,2,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step181700 : Forces 13 101 12 [1,4,0,0,9,8,6,0,2,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step269520 : Forces 13 101 13 [1,4,11,0,9,8,6,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269521 : Forces 13 101 13 [1,4,11,12,9,8,6,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269522 : Forces 13 101 13 [1,4,11,0,9,8,6,12,2,0,7,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step269523 : Forces 13 101 13 [1,4,11,0,9,8,6,0,2,12,7,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step181701 : Forces 13 101 12 [1,4,11,0,9,8,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269522⟩, True.intro⟩, step269523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269524 : Forces 13 101 13 [1,4,0,11,9,8,6,0,2,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269525 : Forces 13 101 13 [1,4,12,11,9,8,6,0,2,0,7,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step269526 : Forces 13 101 13 [1,4,0,11,9,8,6,12,2,0,7,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step269527 : Forces 13 101 13 [1,4,0,11,9,8,6,0,2,12,7,3] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step181702 : Forces 13 101 12 [1,4,0,11,9,8,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step269524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269526⟩, True.intro⟩, step269527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181703 : Forces 13 101 12 [1,4,0,0,9,8,6,11,2,0,7,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step181704 : Forces 13 101 12 [1,4,0,0,9,8,6,0,2,11,7,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step113874 : Forces 13 101 11 [1,4,0,0,9,8,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step181700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181701⟩, step181702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181703⟩, True.intro⟩, step181704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61213 : Forces 13 101 10 [1,4,0,0,9,8,6,0,2,0,7,3] [] Required := by
  refine advance 10 12 ?_ step113874
  decide +kernel

theorem step61214 : Forces 13 101 10 [1,4,0,0,0,8,6,9,2,0,7,3] [] Required := by
  refine priced 9999 [(177,p 0x19314918a40c51c5a8c4d33c618830c2),(354,p 0x64c52452904cd24418820c2),(796,p 0x3262923cd24418820c2),(266,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step61215 : Forces 13 101 10 [1,4,0,0,0,8,6,0,2,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step28659 : Forces 13 101 9 [1,4,0,0,0,8,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step61210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61211⟩, step61212⟩, step61213⟩, True.intro⟩, True.intro⟩, step61214⟩, True.intro⟩, step61215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28660 : Forces 13 101 9 [1,4,0,0,0,0,6,8,2,0,7,3] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step28661 : Forces 13 101 9 [1,4,0,0,0,0,6,0,2,8,7,3] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step13104 : Forces 13 101 8 [1,4,0,0,0,0,6,0,2,0,7,3] [] Required := by
  refine splitGap ?_ step28655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28656⟩, step28657⟩, step28658⟩, step28659⟩, True.intro⟩, step28660⟩, True.intro⟩, step28661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6106 : Forces 13 101 7 [1,4,0,0,0,0,0,6,2,0,0,3] [] Required := by
  refine priced 10001 [(676,p 0x1964c52462905534cd34518828c2),(405,p 0x1964c5245a904d33cd2c418820c2),(90,p 0x62d64cf2c91c318818c2),(45,p 0x62d63cd2c91c318818c2)] ?_
  decide +kernel

theorem step6107 : Forces 13 101 7 [1,4,0,0,0,0,0,0,2,6,0,3] [] Required := by
  refine priced 9999 [(61,p 0x19316a18b49965754f34618830c2),(122,p 0x19316a18b4995d54cf34618830c2),(61,p 0x19316a18b4995d54cf34518828c2),(1036,p 0x19316a18b4954cf3cd24418820c2),(244,p 0x19316a18b4954cf3cb24318818c2),(244,p 0x79a294a)] ?_
  decide +kernel

theorem step13105 : Forces 13 101 8 [1,4,0,0,0,0,0,0,2,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step28662 : Forces 13 101 9 [1,4,7,0,0,0,0,0,2,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step28663 : Forces 13 101 9 [1,4,7,8,0,0,0,0,2,0,6,3] [] Required := by
  refine priced 10001 [(154,p 0x3262926534cf18a40a51852882942),(769,p 0x3262925534cf18a40a51852882942),(308,p 0x64c5249a689e3148),(154,p 0x64c5249a689a3148),(230,p 0x54a5249a67962948)] ?_
  decide +kernel

theorem step113875 : Forces 13 101 11 [1,4,7,0,8,0,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step113876 : Forces 13 101 11 [1,4,7,10,8,0,0,0,2,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step113877 : Forces 13 101 11 [1,4,7,0,8,10,0,0,2,0,6,3] [] Required := by
  refine priced 10000 [(909,p 0x1931492a990730739468a41852082902),(1818,p 0x2a52924c739c2108),(909,p 0x2239ce),(1819,p 0x39ce)] ?_
  decide +kernel

theorem step113878 : Forces 13 101 11 [1,4,7,0,8,0,10,0,2,0,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e3c731458a41842082102),(1428,p 0x1284063182108),(2857,p 0x318c)] ?_
  decide +kernel

theorem step113879 : Forces 13 101 11 [1,4,7,0,8,0,0,10,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step113880 : Forces 13 101 11 [1,4,7,0,8,0,0,0,2,10,6,3] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step61216 : Forces 13 101 10 [1,4,7,0,8,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113876⟩, True.intro⟩, step113877⟩, step113878⟩, step113879⟩, True.intro⟩, step113880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28664 : Forces 13 101 9 [1,4,7,0,8,0,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61216
  decide +kernel

theorem step113881 : Forces 13 101 11 [1,4,7,0,0,8,0,0,2,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step113882 : Forces 13 101 11 [1,4,7,10,0,8,0,0,2,0,6,3] [] Required := by
  refine priced 10000 [(1000,p 0x1931492e992730f18a40c51852882942),(333,p 0x3262924d31ce61a2948),(334,p 0x2639ce)] ?_
  decide +kernel

theorem step358595 : Forces 13 101 14 [1,4,7,0,10,8,0,0,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step358596 : Forces 13 101 14 [1,4,7,13,10,8,0,0,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step408754 : Forces 13 101 15 [1,4,7,0,10,8,13,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408755 : Forces 13 101 15 [1,4,7,14,10,8,13,0,2,0,6,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step434129 : Forces 13 101 16 [1,4,7,0,10,8,13,14,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434130 : Forces 13 101 16 [1,4,7,15,10,8,13,14,2,0,6,3] [] Required := by
  refine collision 0 4 6 8 27 ?_
  decide +kernel

theorem step434131 : Forces 13 101 16 [1,4,7,0,10,8,13,14,2,15,6,3] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step408756 : Forces 13 101 15 [1,4,7,0,10,8,13,14,2,0,6,3] [] Required := by
  refine splitGap ?_ step434129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408757 : Forces 13 101 15 [1,4,7,0,10,8,13,0,2,14,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step358597 : Forces 13 101 14 [1,4,7,0,10,8,13,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408756⟩, True.intro⟩, step408757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358598 : Forces 13 101 14 [1,4,7,0,10,8,0,13,2,0,6,3] [] Required := by
  refine priced 2 [(1,p 0xa94a48739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step358599 : Forces 13 101 14 [1,4,7,0,10,8,0,0,2,13,6,3] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce6162106)] ?_
  decide +kernel

theorem step269528 : Forces 13 101 13 [1,4,7,0,10,8,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step358595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358596⟩, True.intro⟩, True.intro⟩, step358597⟩, step358598⟩, True.intro⟩, step358599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181705 : Forces 13 101 12 [1,4,7,0,10,8,0,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step269528
  decide +kernel

theorem step113883 : Forces 13 101 11 [1,4,7,0,10,8,0,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step181705
  decide +kernel

theorem step358600 : Forces 13 101 14 [1,4,7,0,0,8,10,0,2,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step358601 : Forces 13 101 14 [1,4,7,13,0,8,10,0,2,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071a2948),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step408758 : Forces 13 101 15 [1,4,7,0,13,8,10,0,2,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step408759 : Forces 13 101 15 [1,4,7,14,13,8,10,0,2,0,6,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step434132 : Forces 13 101 16 [1,4,7,0,13,8,10,14,2,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434133 : Forces 13 101 16 [1,4,7,15,13,8,10,14,2,0,6,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step434134 : Forces 13 101 16 [1,4,7,0,13,8,10,14,2,15,6,3] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step408760 : Forces 13 101 15 [1,4,7,0,13,8,10,14,2,0,6,3] [] Required := by
  refine splitGap ?_ step434132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408761 : Forces 13 101 15 [1,4,7,0,13,8,10,0,2,14,6,3] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step358602 : Forces 13 101 14 [1,4,7,0,13,8,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step408758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408760⟩, True.intro⟩, step408761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358603 : Forces 13 101 14 [1,4,7,0,0,8,10,13,2,0,6,3] [] Required := by
  refine priced 2 [(1,p 0x152949162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step358604 : Forces 13 101 14 [1,4,7,0,0,8,10,0,2,13,6,3] [] Required := by
  refine priced 4 [(1,p 0x1325071a48841842082102)] ?_
  decide +kernel

theorem step269529 : Forces 13 101 13 [1,4,7,0,0,8,10,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step358600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358601⟩, step358602⟩, True.intro⟩, True.intro⟩, step358603⟩, True.intro⟩, step358604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181706 : Forces 13 101 12 [1,4,7,0,0,8,10,0,2,0,6,3] [] Required := by
  refine advance 0 3 ?_ step269529
  decide +kernel

theorem step113884 : Forces 13 101 11 [1,4,7,0,0,8,10,0,2,0,6,3] [] Required := by
  refine advance 1 3 ?_ step181706
  decide +kernel

theorem step113885 : Forces 13 101 11 [1,4,7,0,0,8,0,10,2,0,6,3] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step113886 : Forces 13 101 11 [1,4,7,0,0,8,0,0,2,10,6,3] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step61217 : Forces 13 101 10 [1,4,7,0,0,8,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step113881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113882⟩, step113883⟩, True.intro⟩, step113884⟩, step113885⟩, True.intro⟩, step113886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28665 : Forces 13 101 9 [1,4,7,0,0,8,0,0,2,0,6,3] [] Required := by
  refine advance 10 12 ?_ step61217
  decide +kernel

theorem step28666 : Forces 13 101 9 [1,4,7,0,0,0,8,0,2,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x94206962108),(1667,p 0x1a294a)] ?_
  decide +kernel

theorem step28667 : Forces 13 101 9 [1,4,7,0,0,0,0,8,2,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d482699e68a41842082102),(1,p 0x1e6962108)] ?_
  decide +kernel

theorem step28668 : Forces 13 101 9 [1,4,7,0,0,0,0,0,2,8,6,3] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x94206962108),(1667,p 0x1a294a)] ?_
  decide +kernel

theorem step13106 : Forces 13 101 8 [1,4,7,0,0,0,0,0,2,0,6,3] [] Required := by
  refine splitGap ?_ step28662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28663⟩, step28664⟩, step28665⟩, step28666⟩, step28667⟩, True.intro⟩, step28668⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
